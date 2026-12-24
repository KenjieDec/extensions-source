package eu.kanade.tachiyomi.multisrc.kemono.rar

import com.github.junrar.Archive
import com.github.junrar.io.SeekableReadOnlyByteChannel
import com.github.junrar.volume.Volume
import com.github.junrar.volume.VolumeManager
import eu.kanade.tachiyomi.multisrc.kemono.NO_STORE_CACHE_CONTROL
import eu.kanade.tachiyomi.multisrc.kemono.crc32Int
import eu.kanade.tachiyomi.multisrc.kemono.crc32UInt
import eu.kanade.tachiyomi.multisrc.kemono.readExactStream
import keiyoushi.zip.range
import okhttp3.Call
import okhttp3.Headers
import okhttp3.OkHttpClient
import okhttp3.Request
import okhttp3.Response
import okio.Buffer
import okio.BufferedSource
import java.io.EOFException
import java.io.IOException
import java.io.InputStream
import java.io.OutputStream
import java.util.zip.CRC32

private const val MAX_IMAGE_BYTES = 100L * 1024L * 1024L

private val RAR5_SIG = byteArrayOf(0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x01, 0x00)
private val RAR4_SIG = byteArrayOf(0x52, 0x61, 0x72, 0x21, 0x1A, 0x07, 0x00)
private val SYNTHETIC_RAR4_MAIN_HEADER = buildRar4Block(type = 0x73, flags = 0x0000, size = 13)
private val SYNTHETIC_RAR4_END_HEADER = buildRar4Block(type = 0x7B, flags = 0x4000, size = 7)

private const val RAR5_HDR_MAIN = 1L
private const val RAR5_HDR_FILE = 2L
private const val RAR5_HDR_SERVICE = 3L
private const val RAR5_HDR_ENCRYPTION = 4L
private const val RAR5_HDR_END = 5L

private const val RAR5_HFL_EXTRA = 0x0001L
private const val RAR5_HFL_DATA = 0x0002L
private const val RAR5_HFL_SPLIT_MASK = 0x0018L

private const val RAR5_AFL_SOLID = 0x0004L
private const val RAR5_FFL_DIR = 0x0001L
private const val RAR5_FFL_MTIME = 0x0002L
private const val RAR5_FFL_CRC32 = 0x0004L

private const val RAR5_EXTRA_LOCATOR = 0x01L
private const val RAR5_EXTRA_ENCRYPTION = 0x01L
private const val RAR5_EXTRA_REDIR = 0x05L
private const val RAR5_LOCATOR_QO = 0x0001L

enum class RarFormat {
    RAR5,
    RAR4,
    RAR20,
    RAR15,
}

data class RarEntry(
    val format: RarFormat,
    val filename: String,
    val headerPos: Long,
    val payloadPos: Long,
    val packedSize: Long,
    val unpackSize: Long,
    val unpackVersion: Int,
    val method: Int,
    val dictSize: Int,
    val dataCrc32: Int?,
    val isDir: Boolean,
    val isRedir: Boolean = false,
) {
    val endPosInclusive: Long get() = payloadPos + packedSize - 1L
}

data class RarIndex(
    val format: RarFormat,
    val entries: List<RarEntry>,
)

class CancelSignal(
    private val isExternalCancelled: () -> Boolean = { false },
) {
    @Volatile
    private var cancelled = false

    @Volatile
    private var activeCall: Call? = null

    val isCancelled: Boolean
        get() = cancelled || isExternalCancelled()

    fun attach(call: Call) {
        activeCall = call
        if (isCancelled) call.cancel()
    }

    fun detach(call: Call) {
        if (activeCall === call) activeCall = null
    }

    fun cancel() {
        cancelled = true
        activeCall?.cancel()
    }

    fun checkCanceled() {
        if (isCancelled) throw IOException("Canceled")
    }
}

private inline fun <T> OkHttpClient.executeRange(
    url: String,
    headers: Headers,
    range: LongRange,
    cancelSignal: CancelSignal?,
    block: (Response) -> T,
): T {
    cancelSignal?.checkCanceled()
    val req = Request.Builder()
        .url(url)
        .headers(headers)
        .range(range)
        .header("Accept-Encoding", "identity")
        .cacheControl(NO_STORE_CACHE_CONTROL)
        .get()
        .build()

    val call = newCall(req)
    cancelSignal?.attach(call)
    return try {
        call.execute().use { resp ->
            if (resp.header("Content-Type").orEmpty().contains("text/html", ignoreCase = true)) {
                throw IOException("Server returned HTML instead of binary archive")
            }
            block(resp)
        }
    } finally {
        cancelSignal?.detach(call)
    }
}

class OkHttpRangeSeeker(
    val url: String,
    private val client: OkHttpClient,
    private val headers: Headers = Headers.headersOf(),
    val size: Long,
    var readAheadBytes: Int = 2 * 1024,
    private val cancelSignal: CancelSignal? = null,
    initialBuf: ByteArray = ByteArray(0),
    initialETag: String? = null,
    initialLastModified: String? = null,
) : InputStream() {

    @Volatile
    var eTag: String? = initialETag
        private set

    @Volatile
    var lastModified: String? = initialLastModified
        private set

    var pos = 0L
        private set

    private val singleByte = ByteArray(1)

    private class CachedWindow(val start: Long, val data: ByteArray)

    private val pageCache = object : LinkedHashMap<Long, CachedWindow>(8, 0.75f, true) {
        override fun removeEldestEntry(eldest: MutableMap.MutableEntry<Long, CachedWindow>): Boolean = size > 8
    }

    init {
        if (initialBuf.isNotEmpty()) pageCache[0L] = CachedWindow(0L, initialBuf)
    }

    companion object {
        private const val INITIAL_PROBE_BYTES = 4 * 1024
        private const val SMALL_ARCHIVE_THRESHOLD = 256 * 1024L

        private class RangeNotSatisfiableException : IOException()

        private class ProbeResult(
            val resolvedUrl: String,
            val size: Long,
            val initialBytes: ByteArray,
            val eTag: String?,
            val lastModified: String?,
        )

        fun create(
            url: String,
            client: OkHttpClient,
            headers: Headers = Headers.headersOf(),
            readAheadBytes: Int = 2 * 1024,
            cancelSignal: CancelSignal? = null,
        ): OkHttpRangeSeeker {
            fun executeProbe(range: LongRange): ProbeResult = client.executeRange(url, headers, range, cancelSignal) { resp ->
                val resolvedUrl = resp.request.url.toString()
                val eTag = resp.header("ETag")?.trim()?.takeIf { it.isNotEmpty() }
                val lastModified = resp.header("Last-Modified")?.trim()?.takeIf { it.isNotEmpty() }
                when (resp.code) {
                    206 -> {
                        val size = resp.header("Content-Range").orEmpty()
                            .substringAfterLast('/', "")
                            .toLongOrNull() ?: -1L
                        if (size <= 0L) throw IOException("Could not determine remote RAR size from $resolvedUrl")
                        ProbeResult(resolvedUrl, size, resp.body.bytes(), eTag, lastModified)
                    }
                    200 -> {
                        val cl = resp.header("Content-Length")?.toLongOrNull() ?: -1L
                        if (cl in 1L..SMALL_ARCHIVE_THRESHOLD) {
                            val bytes = resp.body.bytes()
                            ProbeResult(resolvedUrl, bytes.size.toLong(), bytes, eTag, lastModified)
                        } else {
                            throw IOException("Server does not support HTTP byte-range requests")
                        }
                    }
                    416 -> throw RangeNotSatisfiableException()
                    else -> throw IOException("Range probe failed: HTTP ${resp.code}")
                }
            }

            val probe = try {
                executeProbe(0L..<INITIAL_PROBE_BYTES)
            } catch (_: RangeNotSatisfiableException) {
                executeProbe(0L..0L)
            }

            val effectiveReadAhead = if (probe.size in 1L..SMALL_ARCHIVE_THRESHOLD) {
                probe.size.toInt()
            } else {
                readAheadBytes
            }

            return OkHttpRangeSeeker(
                url = probe.resolvedUrl,
                client = client,
                headers = headers,
                size = probe.size,
                readAheadBytes = effectiveReadAhead,
                cancelSignal = cancelSignal,
                initialBuf = probe.initialBytes,
                initialETag = probe.eTag,
                initialLastModified = probe.lastModified,
            )
        }
    }

    fun fetchRange(start: Long, end: Long): ByteArray {
        val s = maxOf(0L, start)
        val e = minOf(size - 1L, end)
        if (s > e) throw EOFException("Requested range out of bounds: $s..$e (size=$size)")
        val expectedLen = e - s + 1L
        require(expectedLen <= Int.MAX_VALUE.toLong()) { "Range exceeds 2 GB ($expectedLen bytes)" }

        pageCache.values.firstOrNull { s >= it.start && e < it.start + it.data.size }?.let { hit ->
            pageCache[hit.start]
            val innerStart = (s - hit.start).toInt()
            return hit.data.copyOfRange(innerStart, innerStart + expectedLen.toInt())
        }

        return client.executeRange(url, headers, s..e, cancelSignal) { resp ->
            if (resp.code == 200 && (s > 0L || expectedLen < size)) {
                throw IOException("Server ignored Range header (HTTP 200 instead of 206)")
            }
            if (resp.code != 206 && resp.code != 200) throw IOException("Unexpected HTTP ${resp.code}")
            if (eTag == null) eTag = resp.header("ETag")?.trim()?.takeIf { it.isNotEmpty() }
            if (lastModified == null) lastModified = resp.header("Last-Modified")?.trim()?.takeIf { it.isNotEmpty() }
            resp.body.bytes()
        }
    }

    fun readAt(offset: Long, dest: ByteArray, destOff: Int, len: Int, maxEnd: Long = size - 1L): Int {
        if (len == 0) return 0
        cancelSignal?.checkCanceled()
        val effectiveEnd = minOf(size - 1L, maxEnd)
        if (offset > effectiveEnd) return 0

        pageCache.values.firstOrNull { offset in it.start until (it.start + it.data.size) }?.let { hit ->
            pageCache[hit.start]
            val innerOff = (offset - hit.start).toInt()
            val maxAvail = minOf(
                hit.data.size - innerOff,
                (effectiveEnd - offset + 1L).coerceAtMost(Int.MAX_VALUE.toLong()).toInt(),
            )
            if (maxAvail > 0) {
                val toCopy = minOf(len, maxAvail)
                System.arraycopy(hit.data, innerOff, dest, destOff, toCopy)
                return toCopy
            }
        }

        val fetchEnd = minOf(effectiveEnd, offset + maxOf(len.toLong(), readAheadBytes.toLong()) - 1L)
        val data = fetchRange(offset, fetchEnd)
        if (data.isEmpty()) return 0

        pageCache[offset] = CachedWindow(offset, data)
        val toCopy = minOf(len, data.size)
        System.arraycopy(data, 0, dest, destOff, toCopy)
        return toCopy
    }

    fun seek(offset: Long) {
        require(offset >= 0L) { "Negative seek position: $offset" }
        pos = offset
    }

    override fun read(): Int = if (read(singleByte, 0, 1) <= 0) -1 else singleByte[0].toInt() and 0xFF

    override fun read(b: ByteArray, off: Int, len: Int): Int {
        if (len == 0) return 0
        if (pos >= size) return -1
        val n = readAt(pos, b, off, len)
        if (n <= 0) return -1
        pos += n
        return n
    }

    override fun close() = Unit
}

private fun buildRar4Block(type: Int, flags: Int, size: Int): ByteArray = ByteArray(size).also { block ->
    block[2] = type.toByte()
    block[3] = (flags and 0xFF).toByte()
    block[4] = ((flags ushr 8) and 0xFF).toByte()
    block[5] = (size and 0xFF).toByte()
    block[6] = ((size ushr 8) and 0xFF).toByte()
    val crc = crc32Int(block, 2, size - 2)
    block[0] = (crc and 0xFF).toByte()
    block[1] = ((crc ushr 8) and 0xFF).toByte()
}

private abstract class BaseReadOnlyChannel : SeekableReadOnlyByteChannel {
    private val singleByte = ByteArray(1)

    override fun read(): Int = if (read(singleByte, 0, 1) <= 0) -1 else singleByte[0].toInt() and 0xFF

    override fun readFully(buffer: ByteArray, count: Int): Int {
        var total = 0
        while (total < count) {
            val n = read(buffer, total, count - total)
            if (n <= 0) break
            total += n
        }
        return total
    }

    override fun close() = Unit
}

private class SingleVolumeManager(
    private val volumeChannel: SeekableReadOnlyByteChannel,
    private val volumeLength: Long,
) : VolumeManager {
    override fun nextVolume(archive: Archive, lastVolume: Volume?): Volume? = if (lastVolume != null) {
        null
    } else {
        object : Volume {
            override fun getChannel(): SeekableReadOnlyByteChannel = volumeChannel
            override fun getLength(): Long = volumeLength
            override fun getArchive(): Archive = archive
        }
    }
}

private class SeekerByteChannel(private val seeker: OkHttpRangeSeeker) : BaseReadOnlyChannel() {
    override fun getPosition(): Long = seeker.pos
    override fun setPosition(pos: Long) = seeker.seek(pos)
    override fun read(buffer: ByteArray, off: Int, count: Int): Int = seeker.read(buffer, off, count)
}

private class SyntheticRar4EntryChannel(
    fileHeaderBytes: ByteArray,
    private val payloadInput: InputStream,
    private val packedSize: Long,
    private val cancelSignal: CancelSignal?,
) : BaseReadOnlyChannel() {
    private val prefix = RAR4_SIG + SYNTHETIC_RAR4_MAIN_HEADER + fileHeaderBytes
    private val payloadStart = prefix.size.toLong()
    private val endStart = payloadStart + packedSize
    val totalLength = endStart + SYNTHETIC_RAR4_END_HEADER.size

    private var pos = 0L
    private var payloadOffset = 0L

    override fun getPosition(): Long = pos

    override fun setPosition(pos: Long) {
        require(pos >= 0L) { "Negative seek position: $pos" }
        this.pos = pos
    }

    override fun read(buffer: ByteArray, off: Int, count: Int): Int {
        if (count == 0) return 0
        if (pos >= totalLength) return -1
        cancelSignal?.checkCanceled()

        val n = when {
            pos < payloadStart -> copySlice(prefix, pos.toInt(), buffer, off, count)
            pos < endStart -> readPayload(buffer, off, count)
            else -> copySlice(SYNTHETIC_RAR4_END_HEADER, (pos - endStart).toInt(), buffer, off, count)
        }
        if (n > 0) pos += n
        return n
    }

    private fun copySlice(src: ByteArray, srcOff: Int, dst: ByteArray, dstOff: Int, count: Int): Int {
        val toCopy = minOf(count, src.size - srcOff)
        System.arraycopy(src, srcOff, dst, dstOff, toCopy)
        return toCopy
    }

    private fun readPayload(dst: ByteArray, dstOff: Int, count: Int): Int {
        val targetOffset = pos - payloadStart
        if (targetOffset < payloadOffset) {
            throw IOException("Unexpected backward seek in RAR4 payload ($targetOffset < $payloadOffset)")
        }
        while (payloadOffset < targetOffset) {
            cancelSignal?.checkCanceled()
            val skipped = payloadInput.skip(targetOffset - payloadOffset)
            if (skipped > 0L) {
                payloadOffset += skipped
            } else {
                if (payloadInput.read() < 0) throw EOFException("Unexpected EOF skipping RAR4 payload")
                payloadOffset++
            }
        }
        val toRead = minOf(count.toLong(), packedSize - payloadOffset).toInt()
        if (toRead <= 0) return -1
        val n = payloadInput.read(dst, dstOff, toRead)
        if (n > 0) payloadOffset += n
        return n
    }
}

private inline fun decodeRar5Vint(nextByte: () -> Int): Pair<Long, Int>? {
    var value = 0L
    for (i in 0 until 10) {
        val b = nextByte()
        if (b < 0) return null
        value = value or ((b and 0x7F).toLong() shl (7 * i))
        if ((b and 0x80) == 0) return value to (i + 1)
    }
    return null
}

private fun InputStream.readRar5Vint(): Pair<Long, Int> = decodeRar5Vint { read() } ?: throw EOFException("Unexpected EOF or overflow in RAR5 vint")

private fun Buffer.readRar5Vint(): Long? = decodeRar5Vint { if (exhausted()) -1 else readByte().toInt() and 0xFF }?.first

private fun Buffer.readRar5VintOrThrow(field: String): Long = readRar5Vint() ?: throw EOFException("Truncated RAR5 $field")

private fun ByteArray.readRar5Vint(start: Int, limit: Int = size): Pair<Long, Int>? {
    var idx = start
    return decodeRar5Vint { if (idx < limit) this[idx++].toInt() and 0xFF else -1 }
}

private fun ByteArray.readIntLe(off: Int): Int = (this[off].toInt() and 0xFF) or
    ((this[off + 1].toInt() and 0xFF) shl 8) or
    ((this[off + 2].toInt() and 0xFF) shl 16) or
    ((this[off + 3].toInt() and 0xFF) shl 24)

private inline fun forEachExtraRecord(buf: Buffer, onRecord: (type: Long, body: Buffer) -> Unit) {
    while (!buf.exhausted()) {
        val recSize = buf.readRar5Vint() ?: break
        if (recSize <= 0L || recSize > buf.size) break
        val recBuf = Buffer().apply { write(buf, recSize) }
        val recType = recBuf.readRar5Vint() ?: continue
        onRecord(recType, recBuf)
    }
}

private class CachedRar5Header(val fullHeaderLen: Long, val headerBody: ByteArray)

private fun readRar5HeaderAt(seeker: OkHttpRangeSeeker, pos: Long, maxHeaderSize: Long): CachedRar5Header? {
    seeker.seek(pos)
    seeker.readExactStream(4) // Header CRC32
    val (headerSize, vintLen) = seeker.readRar5Vint()
    if (headerSize !in 1L..maxHeaderSize) return null
    return CachedRar5Header(4L + vintLen + headerSize, seeker.readExactStream(headerSize.toInt()))
}

private fun parseRar5QuickOpenOffset(mainHeaderBody: ByteArray, extraSize: Long, mainHeaderPos: Long): Long? {
    if (extraSize <= 0L || extraSize > mainHeaderBody.size.toLong()) return null
    val extraBuf = Buffer().write(mainHeaderBody, mainHeaderBody.size - extraSize.toInt(), extraSize.toInt())
    forEachExtraRecord(extraBuf) { recType, recBuf ->
        if (recType == RAR5_EXTRA_LOCATOR) {
            val locFlags = recBuf.readRar5Vint() ?: return@forEachExtraRecord
            if ((locFlags and RAR5_LOCATOR_QO) != 0L) {
                val qoOffset = recBuf.readRar5Vint() ?: return@forEachExtraRecord
                if (qoOffset > 0L) return mainHeaderPos + qoOffset
            }
        }
    }
    return null
}

private fun tryLoadRar5QuickOpen(seeker: OkHttpRangeSeeker, qoHeaderPos: Long): Map<Long, CachedRar5Header> {
    val prevReadAhead = seeker.readAheadBytes
    return try {
        val tailRemaining = seeker.size - qoHeaderPos
        if (tailRemaining > 0L) {
            seeker.readAheadBytes = minOf(tailRemaining, 256L * 1024L).toInt().coerceAtLeast(prevReadAhead)
        }

        val qoHeader = readRar5HeaderAt(seeker, qoHeaderPos, 2L * 1024L * 1024L) ?: return emptyMap()
        val qoHdrBody = qoHeader.headerBody
        val qoFullHdrLen = qoHeader.fullHeaderLen

        val hr = Buffer().write(qoHdrBody)
        val headerType = hr.readRar5Vint() ?: return emptyMap()
        val headerFlags = hr.readRar5Vint() ?: return emptyMap()
        if (headerType != RAR5_HDR_SERVICE || (headerFlags and RAR5_HFL_DATA) == 0L) return emptyMap()

        if ((headerFlags and RAR5_HFL_EXTRA) != 0L) hr.readRar5Vint() ?: return emptyMap()
        val dataSize = hr.readRar5Vint() ?: return emptyMap()
        if (dataSize !in 1L..16L * 1024L * 1024L || qoHeaderPos + qoFullHdrLen + dataSize > seeker.size) {
            return emptyMap()
        }

        val fileFlags = hr.readRar5Vint() ?: return emptyMap()
        hr.readRar5Vint() ?: return emptyMap() // unpackedSize
        hr.readRar5Vint() ?: return emptyMap() // fileAttr
        if ((fileFlags and RAR5_FFL_MTIME) != 0L) {
            if (hr.size < 4L) return emptyMap()
            hr.skip(4L)
        }
        if ((fileFlags and RAR5_FFL_CRC32) != 0L) {
            if (hr.size < 4L) return emptyMap()
            hr.skip(4L)
        }
        val compInfoRaw = hr.readRar5Vint() ?: return emptyMap()
        if (Rar5CompressionInfo.parse(compInfoRaw).method != 0) return emptyMap()
        hr.readRar5Vint() ?: return emptyMap() // hostOs
        val nameLen = hr.readRar5Vint() ?: return emptyMap()
        if (nameLen != 2L || hr.size < 2L || hr.readUtf8(2L) != "QO") return emptyMap()

        val qoData = seeker.readExactStream(dataSize.toInt())
        val cache = HashMap<Long, CachedRar5Header>()
        cache[qoHeaderPos] = qoHeader

        var qPos = 0
        while (qPos < qoData.size) {
            if (qPos + 5 > qoData.size) return emptyMap()
            val expectedCrc = qoData.readIntLe(qPos).toLong() and 0xFFFFFFFFL
            val crcStart = qPos + 4
            val (structSize, structSizeLen) = qoData.readRar5Vint(crcStart) ?: return emptyMap()
            val bodyStart = crcStart + structSizeLen
            val structEndLong = bodyStart.toLong() + structSize
            if (structSize <= 0L || structEndLong > qoData.size.toLong()) return emptyMap()
            val structEnd = structEndLong.toInt()

            if (crc32UInt(qoData, crcStart, structEnd - crcStart).toLong() != expectedCrc) return emptyMap()

            var p = bodyStart
            p += (qoData.readRar5Vint(p, structEnd) ?: return emptyMap()).second // flags
            val (relOffset, offLen) = qoData.readRar5Vint(p, structEnd) ?: return emptyMap()
            p += offLen
            val (itemDataSize, dsLen) = qoData.readRar5Vint(p, structEnd) ?: return emptyMap()
            p += dsLen

            val blockArchivePos = qoHeaderPos - relOffset
            if (itemDataSize < 0L || p.toLong() + itemDataSize != structEnd.toLong() ||
                blockArchivePos !in 8L..<qoHeaderPos
            ) {
                return emptyMap()
            }

            var hOff = 0
            val itemLen = itemDataSize.toInt()
            while (hOff < itemLen) {
                if (hOff + 5 > itemLen) return emptyMap()
                val hStart = p + hOff
                val (hSize, hVintLen) = qoData.readRar5Vint(hStart + 4, structEnd) ?: return emptyMap()
                val fullLen = 4L + hVintLen + hSize
                if (hSize !in 1L..16L * 1024L * 1024L || hOff.toLong() + fullLen > itemLen.toLong()) {
                    return emptyMap()
                }
                cache[blockArchivePos + hOff] = CachedRar5Header(
                    fullHeaderLen = fullLen,
                    headerBody = qoData.copyOfRange(hStart + 4 + hVintLen, hStart + fullLen.toInt()),
                )
                hOff += fullLen.toInt()
            }

            qPos = structEnd
        }

        cache
    } catch (_: Exception) {
        emptyMap()
    } finally {
        seeker.readAheadBytes = prevReadAhead
    }
}

fun indexRemoteRar(seeker: OkHttpRangeSeeker): RarIndex {
    seeker.seek(0L)
    val sig = seeker.readExactStream(8)
    return when {
        sig.contentEquals(RAR5_SIG) -> indexRemoteRar5(seeker)
        sig.copyOfRange(0, 7).contentEquals(RAR4_SIG) -> indexRemoteRar4(seeker)
        else -> throw IllegalArgumentException("Not a valid RAR4 or RAR5 archive")
    }
}

private fun indexRemoteRar5(seeker: OkHttpRangeSeeker): RarIndex {
    val entries = mutableListOf<RarEntry>()
    var pos = 8L
    var qoCache: Map<Long, CachedRar5Header> = emptyMap()
    var qoAttempted = false

    while (pos < seeker.size) {
        val header = qoCache[pos]
            ?: readRar5HeaderAt(seeker, pos, 16L * 1024L * 1024L)
            ?: throw IllegalArgumentException("Invalid RAR5 header size at pos=$pos")
        val headerBody = header.headerBody
        val fullHeaderLen = header.fullHeaderLen

        val hr = Buffer().write(headerBody)
        val headerType = hr.readRar5VintOrThrow("header type")
        val headerFlags = hr.readRar5VintOrThrow("header flags")
        val extraSize = if ((headerFlags and RAR5_HFL_EXTRA) != 0L) hr.readRar5VintOrThrow("extraSize") else 0L
        val dataSize = if ((headerFlags and RAR5_HFL_DATA) != 0L) hr.readRar5VintOrThrow("dataSize") else 0L
        val totalBlockLen = fullHeaderLen + dataSize

        when (headerType) {
            RAR5_HDR_MAIN -> {
                val archFlags = hr.readRar5VintOrThrow("archive flags")
                if ((archFlags and RAR5_AFL_SOLID) != 0L) {
                    throw UnsupportedOperationException("Solid RAR5 archives are not supported")
                }
                if (!qoAttempted && extraSize > 0L) {
                    qoAttempted = true
                    val qoPos = parseRar5QuickOpenOffset(headerBody, extraSize, pos)
                    if (qoPos != null && qoPos in (pos + 1L)..<seeker.size) {
                        qoCache = tryLoadRar5QuickOpen(seeker, qoPos)
                    }
                }
            }
            RAR5_HDR_ENCRYPTION -> {
                throw UnsupportedOperationException("Password-protected RAR5 archives are not supported")
            }
            RAR5_HDR_FILE -> {
                require((headerFlags and RAR5_HFL_SPLIT_MASK) == 0L) {
                    "Multi-volume split RAR5 entries are not supported"
                }
                val fileFlags = hr.readRar5VintOrThrow("file flags")
                val unpackedSize = hr.readRar5VintOrThrow("unpacked size")
                hr.readRar5Vint() // File attributes

                if ((fileFlags and RAR5_FFL_MTIME) != 0L) hr.skip(4L)
                val dataCrc32 = if ((fileFlags and RAR5_FFL_CRC32) != 0L) hr.readIntLe() else null

                val compInfo = Rar5CompressionInfo.parse(hr.readRar5VintOrThrow("compression info"))
                if (compInfo.isSolid) {
                    throw UnsupportedOperationException("Solid RAR5 archives are not supported")
                }
                hr.readRar5Vint() // Host OS
                val filename = hr.readUtf8(hr.readRar5VintOrThrow("filename length"))

                var isRedir = false
                if (extraSize > 0L) {
                    forEachExtraRecord(hr) { recType, _ ->
                        when (recType) {
                            RAR5_EXTRA_ENCRYPTION -> {
                                throw UnsupportedOperationException("Password-protected RAR5 archives are not supported")
                            }
                            RAR5_EXTRA_REDIR -> isRedir = true
                        }
                    }
                }

                val isDir = (fileFlags and RAR5_FFL_DIR) != 0L
                entries.add(
                    RarEntry(
                        format = RarFormat.RAR5,
                        filename = filename,
                        headerPos = pos,
                        payloadPos = pos + fullHeaderLen,
                        packedSize = dataSize,
                        unpackSize = unpackedSize,
                        unpackVersion = when (compInfo.version) {
                            0 -> 50
                            1 -> if (compInfo.extraDist) 70 else 50
                            else -> 0
                        },
                        method = compInfo.method,
                        dictSize = compInfo.dictSize,
                        dataCrc32 = dataCrc32,
                        isDir = isDir,
                        isRedir = isRedir,
                    ),
                )
            }
            RAR5_HDR_END -> break
        }

        pos += totalBlockLen
    }

    return RarIndex(format = RarFormat.RAR5, entries = entries)
}

private fun indexRemoteRar4(seeker: OkHttpRangeSeeker): RarIndex {
    seeker.seek(0L)
    Archive(SingleVolumeManager(SeekerByteChannel(seeker), seeker.size), null, null).use { archive ->
        if (archive.isEncrypted) {
            throw UnsupportedOperationException("Password-protected RAR4 archives are not supported")
        }
        if (archive.mainHeader?.isSolid == true) {
            throw UnsupportedOperationException("Solid RAR4 archives are not supported")
        }

        val entries = mutableListOf<RarEntry>()
        var maxUnpackVer = 0

        for (fh in archive.fileHeaders) {
            require(!fh.isSplitBefore && !fh.isSplitAfter) {
                "Multi-volume split RAR4 entries are not supported"
            }
            if (fh.isEncrypted) {
                throw UnsupportedOperationException("Password-protected RAR4 archives are not supported")
            }
            if (fh.isSolid) {
                throw UnsupportedOperationException("Solid RAR4 archives are not supported")
            }

            val unpackVer = fh.unpVersion.toInt() and 0xFF
            if (unpackVer > maxUnpackVer) maxUnpackVer = unpackVer
            val headerPos = fh.positionInFile
            val headerLen = (fh.getHeaderSize(false).toInt() and 0xFFFF).toLong()

            entries.add(
                RarEntry(
                    format = rar4FormatForVersion(unpackVer),
                    filename = fh.fileName,
                    headerPos = headerPos,
                    payloadPos = headerPos + headerLen,
                    packedSize = fh.fullPackSize,
                    unpackSize = fh.fullUnpackSize,
                    unpackVersion = unpackVer,
                    method = fh.unpMethod.toInt() and 0xFF,
                    dictSize = 0,
                    dataCrc32 = fh.fileCRC,
                    isDir = fh.isDirectory,
                ),
            )
        }

        val archiveFormat = if (maxUnpackVer == 0) RarFormat.RAR4 else rar4FormatForVersion(maxUnpackVer)
        return RarIndex(format = archiveFormat, entries = entries)
    }
}

private fun rar4FormatForVersion(unpackVer: Int): RarFormat = when {
    unpackVer < 20 -> RarFormat.RAR15
    unpackVer < 29 -> RarFormat.RAR20
    else -> RarFormat.RAR4
}

private class BoundedInputStream(
    private val input: InputStream,
    private var remaining: Long,
    private val cancelSignal: CancelSignal? = null,
) : InputStream() {
    override fun read(): Int {
        if (remaining <= 0L) return -1
        cancelSignal?.checkCanceled()
        return input.read().also { if (it >= 0) remaining-- }
    }

    override fun read(b: ByteArray, off: Int, len: Int): Int {
        if (len == 0) return 0
        if (remaining <= 0L) return -1
        cancelSignal?.checkCanceled()
        val n = input.read(b, off, minOf(len.toLong(), remaining).toInt())
        if (n > 0) remaining -= n
        return n
    }
}

private fun hashingOutputStream(out: OutputStream, crc: CRC32, cancelSignal: CancelSignal?): OutputStream = object : OutputStream() {
    override fun write(b: Int) {
        cancelSignal?.checkCanceled()
        crc.update(b)
        out.write(b)
    }

    override fun write(b: ByteArray, off: Int, len: Int) {
        if (len > 0) {
            cancelSignal?.checkCanceled()
            crc.update(b, off, len)
            out.write(b, off, len)
        }
    }

    override fun flush() = out.flush()
}

fun extractEntry(
    source: BufferedSource,
    streamStartPos: Long,
    entry: RarEntry,
    cancelSignal: CancelSignal? = null,
    maxDictionarySize: Long = 256L * 1024L * 1024L,
): Buffer {
    val resultBuffer = Buffer()
    cancelSignal?.checkCanceled()

    require(entry.unpackSize in 0L..MAX_IMAGE_BYTES) {
        "RAR entry at headerPos=${entry.headerPos} size (${entry.unpackSize} bytes) exceeds limit ($MAX_IMAGE_BYTES bytes)"
    }

    val crc = CRC32()
    val out = hashingOutputStream(resultBuffer.outputStream(), crc, cancelSignal)
    val normMethod = if (entry.format == RarFormat.RAR5) entry.method else entry.method - 0x30

    when {
        entry.packedSize == 0L && entry.unpackSize == 0L -> Unit

        normMethod == 0 -> {
            require(entry.packedSize == entry.unpackSize) {
                "Corrupt stored RAR entry: packedSize (${entry.packedSize}) != unpackSize (${entry.unpackSize})"
            }
            val gap = entry.payloadPos - streamStartPos
            require(gap >= 0L) { "Stream starts past entry payload ($streamStartPos > ${entry.payloadPos})" }
            if (gap > 0L) source.skip(gap)

            val buf = ByteArray(65_536)
            var remaining = entry.unpackSize
            while (remaining > 0L) {
                cancelSignal?.checkCanceled()
                val n = source.read(buf, 0, minOf(remaining, buf.size.toLong()).toInt())
                if (n <= 0) throw EOFException("Unexpected EOF in stored RAR entry (missing $remaining bytes)")
                out.write(buf, 0, n)
                remaining -= n
            }
        }

        entry.format == RarFormat.RAR5 -> {
            require(entry.unpackVersion == 50 || entry.unpackVersion == 70) {
                "Unsupported RAR5 compression version: ${entry.unpackVersion}"
            }
            val gap = entry.payloadPos - streamStartPos
            require(gap >= 0L) { "Stream starts past RAR5 payload ($streamStartPos > ${entry.payloadPos})" }
            if (gap > 0L) source.skip(gap)

            val boundedInput = BoundedInputStream(source.inputStream(), entry.packedSize, cancelSignal)
            Rar5Decoder(
                packedInput = boundedInput,
                dictSize = entry.dictSize,
                extraDist = entry.unpackVersion == 70,
                maxDictionarySize = maxDictionarySize,
                expectedUnpackedSize = entry.unpackSize,
            ).decode(
                unpackedSize = entry.unpackSize,
                method = entry.method,
                out = out,
            )
        }

        else -> {
            val gapToHeader = entry.headerPos - streamStartPos
            require(gapToHeader >= 0L) {
                "RAR4 stream must start at or before headerPos=${entry.headerPos} (got $streamStartPos)"
            }
            if (gapToHeader > 0L) source.skip(gapToHeader)

            val headerLen = (entry.payloadPos - entry.headerPos).toInt()
            require(headerLen in 7..16 * 1024 * 1024) { "Invalid RAR4 file header length: $headerLen" }
            val fileHeaderBytes = source.readByteArray(headerLen.toLong())
            val boundedPayload = BoundedInputStream(source.inputStream(), entry.packedSize, cancelSignal)

            val channel = SyntheticRar4EntryChannel(fileHeaderBytes, boundedPayload, entry.packedSize, cancelSignal)
            Archive(SingleVolumeManager(channel, channel.totalLength), null, null).use { archive ->
                val fh = archive.fileHeaders.firstOrNull()
                    ?: throw IOException("Failed to parse RAR4 file header at ${entry.headerPos}")
                archive.extractFile(fh, out)
            }
        }
    }

    out.flush()

    if (entry.dataCrc32 != null) {
        val actualCrc = crc.value.toInt()
        require(actualCrc == entry.dataCrc32) {
            "CRC32 checksum mismatch at headerPos=${entry.headerPos} " +
                "(expected=0x${Integer.toHexString(entry.dataCrc32)}, actual=0x${Integer.toHexString(actualCrc)})"
        }
    }

    return resultBuffer
}
