package eu.kanade.tachiyomi.multisrc.kemono.rar

import com.github.junrar.Archive
import com.github.junrar.io.SeekableReadOnlyByteChannel
import com.github.junrar.volume.Volume
import com.github.junrar.volume.VolumeManager
import eu.kanade.tachiyomi.multisrc.kemono.NO_STORE_CACHE_CONTROL
import eu.kanade.tachiyomi.multisrc.kemono.crc32UInt
import eu.kanade.tachiyomi.multisrc.kemono.isRenderableImageName
import eu.kanade.tachiyomi.multisrc.kemono.readExactStream
import eu.kanade.tachiyomi.multisrc.kemono.validateRangeResponse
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
private val SYNTHETIC_RAR4_MAIN_HEADER = byteArrayOf(
    0xCF.toByte(), 0x90.toByte(), 0x73, 0x00, 0x00, 0x0D, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
)
private val SYNTHETIC_RAR4_END_HEADER = byteArrayOf(
    0xC4.toByte(), 0x3D, 0x7B, 0x00, 0x40, 0x07, 0x00,
)

private const val RAR5_HDR_MAIN = 1L
private const val RAR5_HDR_FILE = 2L
private const val RAR5_HDR_SERVICE = 3L
private const val RAR5_HDR_ENCRYPTION = 4L
private const val RAR5_HDR_END = 5L

private const val RAR5_HFL_EXTRA = 0x0001L
private const val RAR5_HFL_DATA = 0x0002L
private const val RAR5_HFL_SPLIT_MASK = 0x0018L

private const val RAR5_FFL_DIR = 0x0001L
private const val RAR5_FFL_MTIME = 0x0002L
private const val RAR5_FFL_CRC32 = 0x0004L
private const val RAR5_FFL_UNPUNKNOWN = 0x0008L

private const val RAR5_EXTRA_LOCATOR = 0x01L
private const val RAR5_EXTRA_ENCRYPTION = 0x01L
private const val RAR5_EXTRA_REDIR = 0x05L
private const val RAR5_LOCATOR_QO = 0x0001L

data class RarEntry(
    val isRar5: Boolean,
    val filename: String,
    val headerPos: Long,
    val payloadPos: Long,
    val packedSize: Long,
    val unpackSize: Long,
    val unpackVersion: Int,
    val method: Int,
    val dictSize: Long,
    val dataCrc32: Int?,
    val isDir: Boolean,
    val isRedir: Boolean = false,
    val unpackedSizeUnknown: Boolean = false,
    val isSolid: Boolean = false,
) {
    val endPosInclusive: Long get() = payloadPos + packedSize - 1L
}

class RarHttpException(val code: Int, message: String) : IOException(message)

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
            if (resp.isSuccessful) {
                validateRangeResponse(resp, range.first)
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
) : InputStream() {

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
        private const val MAX_CACHEABLE_WINDOW_BYTES = 512 * 1024

        private class RangeNotSatisfiableException : IOException()

        private class ProbeResult(
            val resolvedUrl: String,
            val size: Long,
            val initialBytes: ByteArray,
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
                when (resp.code) {
                    206 -> {
                        val rangeInfo = validateRangeResponse(resp, range.first)
                        val size = rangeInfo?.totalLength ?: -1L
                        if (size <= 0L) throw IOException("Could not determine remote RAR size from $resolvedUrl")
                        val bytes = resp.body.bytes()
                        if (rangeInfo != null) {
                            val expectedBytes = rangeInfo.endInclusive - rangeInfo.start + 1L
                            if (bytes.size.toLong() != expectedBytes) {
                                throw IOException("Truncated range probe from $resolvedUrl (expected $expectedBytes bytes, got ${bytes.size})")
                            }
                        }
                        ProbeResult(resolvedUrl, size, bytes)
                    }
                    200 -> {
                        val cl = resp.header("Content-Length")?.toLongOrNull() ?: -1L
                        if (cl in 1L..SMALL_ARCHIVE_THRESHOLD) {
                            val bytes = resp.body.bytes()
                            ProbeResult(resolvedUrl, bytes.size.toLong(), bytes)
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
            val rangeInfo = validateRangeResponse(resp, s)
            if (resp.code == 200 && expectedLen < size) {
                throw IOException("Server ignored Range header (HTTP 200 instead of 206)")
            }
            if (resp.code != 206 && resp.code != 200) throw IOException("Unexpected HTTP ${resp.code}")
            val bytes = resp.body.bytes()
            if (rangeInfo != null && rangeInfo.endInclusive != e) {
                throw IOException("Content-Range end mismatch: expected $e, got ${rangeInfo.endInclusive}")
            }
            if (bytes.size.toLong() != expectedLen) {
                throw IOException("Short HTTP range read (expected $expectedLen bytes, got ${bytes.size})")
            }
            bytes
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

        if (data.size <= MAX_CACHEABLE_WINDOW_BYTES) {
            pageCache[offset] = CachedWindow(offset, data)
        }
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
        if (i == 9 && (b and 0xFE) != 0) return null
        value = value or ((b and 0x7F).toLong() shl (7 * i))
        if ((b and 0x80) == 0) return value to (i + 1)
    }
    return null
}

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
    if (pos < 0L || pos >= seeker.size) return null
    seeker.seek(pos)
    val expectedCrc = seeker.readExactStream(4).readIntLe(0).toUInt()
    val rawVint = ByteArray(10)
    var vintLen = 0
    var headerSize = 0L
    while (true) {
        if (vintLen >= 10) return null
        val b = seeker.read()
        if (b < 0) return null
        if (vintLen == 9 && (b and 0xFE) != 0) return null
        rawVint[vintLen] = b.toByte()
        headerSize = headerSize or ((b and 0x7F).toLong() shl (7 * vintLen))
        vintLen++
        if ((b and 0x80) == 0) break
    }
    val fullHeaderLen = 4L + vintLen
    if (headerSize !in 1L..maxHeaderSize || fullHeaderLen > seeker.size - pos || headerSize > seeker.size - pos - fullHeaderLen) {
        return null
    }
    val headerBody = seeker.readExactStream(headerSize.toInt())
    val crc = CRC32().apply {
        update(rawVint, 0, vintLen)
        update(headerBody)
    }
    if (crc.value.toUInt() != expectedCrc) return null
    return CachedRar5Header(fullHeaderLen + headerSize, headerBody)
}

private fun parseRar5QuickOpenOffset(mainHeaderBody: ByteArray, extraSize: Long, mainHeaderPos: Long): Long? {
    if (extraSize <= 0L || extraSize > mainHeaderBody.size.toLong()) return null
    val extraBuf = Buffer().write(mainHeaderBody, mainHeaderBody.size - extraSize.toInt(), extraSize.toInt())
    forEachExtraRecord(extraBuf) { recType, recBuf ->
        if (recType == RAR5_EXTRA_LOCATOR) {
            val locFlags = recBuf.readRar5Vint() ?: return@forEachExtraRecord
            if ((locFlags and RAR5_LOCATOR_QO) != 0L) {
                val qoOffset = recBuf.readRar5Vint() ?: return@forEachExtraRecord
                if (qoOffset > 0L && qoOffset <= Long.MAX_VALUE - mainHeaderPos) return mainHeaderPos + qoOffset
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
        if (dataSize !in 1L..16L * 1024L * 1024L ||
            qoFullHdrLen > seeker.size - qoHeaderPos ||
            dataSize > seeker.size - qoHeaderPos - qoFullHdrLen
        ) {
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
        if (((compInfoRaw ushr 7) and 0x07L) != 0L) return emptyMap()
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

            if (relOffset !in 1L..<qoHeaderPos) return emptyMap()
            val blockArchivePos = qoHeaderPos - relOffset
            if (itemDataSize < 0L || p.toLong() + itemDataSize != structEnd.toLong() ||
                blockArchivePos < 8L
            ) {
                return emptyMap()
            }

            var hOff = 0
            val itemLen = itemDataSize.toInt()
            while (hOff < itemLen) {
                if (hOff + 5 > itemLen) return emptyMap()
                val hStart = p + hOff
                val hExpectedCrc = qoData.readIntLe(hStart).toUInt()
                val hCrcStart = hStart + 4
                val (hSize, hVintLen) = qoData.readRar5Vint(hCrcStart, structEnd) ?: return emptyMap()
                val fullLen = 4L + hVintLen + hSize
                if (hSize !in 1L..16L * 1024L * 1024L || hOff.toLong() + fullLen > itemLen.toLong()) {
                    return emptyMap()
                }
                val hCrcLen = hVintLen + hSize.toInt()
                if (crc32UInt(qoData, hCrcStart, hCrcLen) != hExpectedCrc) return emptyMap()
                cache[blockArchivePos + hOff] = CachedRar5Header(
                    fullHeaderLen = fullLen,
                    headerBody = qoData.copyOfRange(hCrcStart + hVintLen, hStart + fullLen.toInt()),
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

fun indexRemoteRar(seeker: OkHttpRangeSeeker): List<RarEntry> {
    seeker.seek(0L)
    val sig = seeker.readExactStream(8)
    return when {
        sig.contentEquals(RAR5_SIG) -> indexRemoteRar5(seeker)
        sig.copyOfRange(0, 7).contentEquals(RAR4_SIG) -> indexRemoteRar4(seeker)
        else -> throw IllegalArgumentException("Not a valid RAR4 or RAR5 archive")
    }
}

private fun indexRemoteRar5(seeker: OkHttpRangeSeeker): List<RarEntry> {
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
        require(extraSize in 0L..headerBody.size.toLong()) { "Invalid RAR5 extra area size: $extraSize" }
        require(
            dataSize >= 0L &&
                fullHeaderLen <= seeker.size - pos &&
                dataSize <= seeker.size - pos - fullHeaderLen,
        ) { "Truncated or overflowing RAR5 block at pos=$pos (headerLen=$fullHeaderLen, dataSize=$dataSize, size=${seeker.size})" }
        val totalBlockLen = fullHeaderLen + dataSize

        when (headerType) {
            RAR5_HDR_MAIN -> {
                hr.readRar5VintOrThrow("archive flags")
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
                val unpackedSizeUnknown = (fileFlags and RAR5_FFL_UNPUNKNOWN) != 0L
                val unpackedSize = hr.readRar5VintOrThrow("unpacked size")
                require(unpackedSizeUnknown || unpackedSize >= 0L) {
                    "Invalid RAR5 unpacked size at pos=$pos: $unpackedSize"
                }
                hr.readRar5Vint() // File attributes

                if ((fileFlags and RAR5_FFL_MTIME) != 0L) hr.skip(4L)
                val dataCrc32 = if ((fileFlags and RAR5_FFL_CRC32) != 0L) hr.readIntLe() else null

                val compInfo = Rar5CompressionInfo.parse(hr.readRar5VintOrThrow("compression info"))
                hr.readRar5Vint() // Host OS
                val nameLen = hr.readRar5VintOrThrow("filename length")
                require(nameLen in 0L..hr.size) { "Invalid RAR5 filename length at pos=$pos: $nameLen" }
                val filename = hr.readUtf8(nameLen)

                var isRedir = false
                if (extraSize > 0L) {
                    val extraBuf = Buffer().write(headerBody, headerBody.size - extraSize.toInt(), extraSize.toInt())
                    forEachExtraRecord(extraBuf) { recType, _ ->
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
                        isRar5 = true,
                        filename = filename,
                        headerPos = pos,
                        payloadPos = pos + fullHeaderLen,
                        packedSize = dataSize,
                        unpackSize = if (unpackedSizeUnknown) 0L else unpackedSize,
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
                        unpackedSizeUnknown = unpackedSizeUnknown,
                        isSolid = compInfo.isSolid,
                    ),
                )
            }
            RAR5_HDR_END -> break
        }

        pos += totalBlockLen
    }

    return entries
}

private fun indexRemoteRar4(seeker: OkHttpRangeSeeker): List<RarEntry> {
    seeker.seek(0L)
    Archive(SingleVolumeManager(SeekerByteChannel(seeker), seeker.size), null, null).use { archive ->
        if (archive.isEncrypted) {
            throw UnsupportedOperationException("Password-protected RAR4 archives are not supported")
        }
        val archiveSolid = archive.mainHeader?.isSolid == true

        val entries = mutableListOf<RarEntry>()
        var seenCompressed = false

        for (fh in archive.fileHeaders) {
            require(!fh.isSplitBefore && !fh.isSplitAfter) {
                "Multi-volume split RAR4 entries are not supported"
            }
            if (fh.isEncrypted) {
                throw UnsupportedOperationException("Password-protected RAR4 archives are not supported")
            }

            val headerPos = fh.positionInFile
            val headerLen = (fh.getHeaderSize(false).toInt() and 0xFFFF).toLong()
            val method = fh.unpMethod.toInt() and 0xFF
            val isDir = fh.isDirectory
            val isStored = method == 0x30
            val entrySolid = if (isDir || isStored) {
                false
            } else {
                val s = fh.isSolid || (archiveSolid && seenCompressed)
                seenCompressed = true
                s
            }

            entries.add(
                RarEntry(
                    isRar5 = false,
                    filename = fh.fileName,
                    headerPos = headerPos,
                    payloadPos = headerPos + headerLen,
                    packedSize = fh.fullPackSize,
                    unpackSize = fh.fullUnpackSize,
                    unpackVersion = fh.unpVersion.toInt() and 0xFF,
                    method = method,
                    dictSize = 0L,
                    dataCrc32 = fh.fileCRC,
                    isDir = isDir,
                    isSolid = entrySolid,
                ),
            )
        }

        return entries
    }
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

fun extractEntry(
    source: BufferedSource,
    streamStartPos: Long,
    entry: RarEntry,
    cancelSignal: CancelSignal? = null,
    maxDictionarySize: Long = 256L * 1024L * 1024L,
): Buffer {
    val resultBuffer = Buffer()
    cancelSignal?.checkCanceled()

    require(entry.packedSize >= 0L) {
        "Invalid RAR packedSize (${entry.packedSize}) at headerPos=${entry.headerPos}"
    }
    require(entry.unpackedSizeUnknown || entry.unpackSize in 0L..MAX_IMAGE_BYTES) {
        "RAR entry at headerPos=${entry.headerPos} size (${entry.unpackSize} bytes) exceeds limit ($MAX_IMAGE_BYTES bytes)"
    }
    val outputLimit = if (entry.unpackedSizeUnknown) MAX_IMAGE_BYTES else entry.unpackSize

    val crc = CRC32()
    val rawOut = resultBuffer.outputStream()
    val out = object : OutputStream() {
        private var written = 0L

        override fun write(b: Int) {
            cancelSignal?.checkCanceled()
            written++
            require(written <= outputLimit) {
                "RAR entry at headerPos=${entry.headerPos} exceeded output limit ($outputLimit bytes)"
            }
            crc.update(b)
            rawOut.write(b)
        }

        override fun write(b: ByteArray, off: Int, len: Int) {
            if (len > 0) {
                cancelSignal?.checkCanceled()
                require(len.toLong() <= outputLimit - written) {
                    "RAR entry at headerPos=${entry.headerPos} exceeded output limit ($outputLimit bytes)"
                }
                written += len
                crc.update(b, off, len)
                rawOut.write(b, off, len)
            }
        }

        override fun flush() = rawOut.flush()
    }
    val normMethod = if (entry.isRar5) entry.method else entry.method - 0x30

    when {
        entry.packedSize == 0L && !entry.unpackedSizeUnknown && entry.unpackSize == 0L -> Unit

        normMethod == 0 -> {
            val expectedBytes = if (entry.unpackedSizeUnknown) {
                require(entry.packedSize <= MAX_IMAGE_BYTES) {
                    "Stored RAR entry at headerPos=${entry.headerPos} exceeds limit ($MAX_IMAGE_BYTES bytes)"
                }
                entry.packedSize
            } else {
                require(entry.packedSize == entry.unpackSize) {
                    "Corrupt stored RAR entry: packedSize (${entry.packedSize}) != unpackSize (${entry.unpackSize})"
                }
                entry.unpackSize
            }
            val gap = entry.payloadPos - streamStartPos
            require(gap >= 0L) { "Stream starts past entry payload ($streamStartPos > ${entry.payloadPos})" }
            if (gap > 0L) source.skip(gap)

            val buf = ByteArray(65_536)
            var remaining = expectedBytes
            while (remaining > 0L) {
                cancelSignal?.checkCanceled()
                val n = source.read(buf, 0, minOf(remaining, buf.size.toLong()).toInt())
                if (n <= 0) throw EOFException("Unexpected EOF in stored RAR entry (missing $remaining bytes)")
                out.write(buf, 0, n)
                remaining -= n
            }
        }

        entry.isRar5 -> {
            require(entry.unpackVersion == 50 || entry.unpackVersion == 70) {
                "Unsupported RAR5 compression version: ${entry.unpackVersion}"
            }
            val gap = entry.payloadPos - streamStartPos
            require(gap >= 0L) { "Stream starts past RAR5 payload ($streamStartPos > ${entry.payloadPos})" }
            if (gap > 0L) source.skip(gap)

            val boundedInput = BoundedInputStream(source.inputStream(), entry.packedSize, cancelSignal)
            Rar5Decoder(
                initialInput = boundedInput,
                dictSize = entry.dictSize,
                extraDist = entry.unpackVersion == 70,
                maxDictionarySize = maxDictionarySize,
                expectedUnpackedSize = entry.unpackSize,
                maxUnpackedSize = MAX_IMAGE_BYTES,
                unpackedSizeUnknown = entry.unpackedSizeUnknown,
            ).decode(
                unpackedSize = entry.unpackSize,
                method = entry.method,
                out = out,
            )
        }

        else -> {
            require(normMethod in 1..5) { "Unsupported RAR4 compression method: $normMethod" }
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

class RarSolidPageCache(
    private val maxTotalBytes: Long = 48L * 1024L * 1024L,
    private val maxSingleEntryBytes: Long = 16L * 1024L * 1024L,
) {
    private val lock = Any()
    private val entries = LinkedHashMap<String, ByteArray>(32, 0.75f, true)
    private var totalBytes = 0L

    fun key(archiveKey: String, headerPos: Long): String = "$archiveKey#$headerPos"

    fun get(archiveKey: String, headerPos: Long): ByteArray? = synchronized(lock) {
        entries[key(archiveKey, headerPos)]
    }

    fun put(archiveKey: String, headerPos: Long, data: ByteArray) {
        if (data.size.toLong() > maxSingleEntryBytes || data.size.toLong() > maxTotalBytes) return
        synchronized(lock) {
            val k = key(archiveKey, headerPos)
            entries.remove(k)?.let { totalBytes -= it.size }
            entries[k] = data
            totalBytes += data.size
            val it = entries.entries.iterator()
            while (totalBytes > maxTotalBytes && it.hasNext()) {
                val eldest = it.next()
                totalBytes -= eldest.value.size
                it.remove()
            }
        }
    }

    fun removeArchive(archiveKey: String) = synchronized(lock) {
        val prefix = "$archiveKey#"
        val it = entries.entries.iterator()
        while (it.hasNext()) {
            val e = it.next()
            if (e.key.startsWith(prefix)) {
                totalBytes -= e.value.size
                it.remove()
            }
        }
    }
}

private class CrcBoundedOutputStream(
    private val target: OutputStream?,
    private val outputLimit: Long,
    private val headerPos: Long,
    private val cancelSignal: CancelSignal?,
) : OutputStream() {
    val crc = CRC32()
    private var written = 0L

    override fun write(b: Int) {
        cancelSignal?.checkCanceled()
        written++
        require(written <= outputLimit) {
            "RAR entry at headerPos=$headerPos exceeded output limit ($outputLimit bytes)"
        }
        crc.update(b)
        target?.write(b)
    }

    override fun write(b: ByteArray, off: Int, len: Int) {
        if (len <= 0) return
        cancelSignal?.checkCanceled()
        require(len.toLong() <= outputLimit - written) {
            "RAR entry at headerPos=$headerPos exceeded output limit ($outputLimit bytes)"
        }
        written += len
        crc.update(b, off, len)
        target?.write(b, off, len)
    }

    override fun flush() {
        target?.flush()
    }
}

private fun verifyEntryCrc(entry: RarEntry, crc: CRC32) {
    val expected = entry.dataCrc32 ?: return
    val actual = crc.value.toInt()
    require(actual == expected) {
        "CRC32 checksum mismatch at headerPos=${entry.headerPos} " +
            "(expected=0x${Integer.toHexString(expected)}, actual=0x${Integer.toHexString(actual)})"
    }
}

class RarSolidSession(
    private val archiveKey: String,
    val resolvedUrl: String,
    private val allEntries: List<RarEntry>,
    private val client: OkHttpClient,
    private val headersProvider: () -> Headers,
    private val pageCache: RarSolidPageCache,
    private val maxDictionarySize: Long = 256L * 1024L * 1024L,
) {
    companion object {
        private const val MAX_STANDALONE_PROBE_BYTES = 16L * 1024L * 1024L
        private const val MAX_GAP_COALESCE_BYTES = 64L * 1024L
        private const val MAX_CACHEABLE_PAGE_BYTES = 16L * 1024L * 1024L
        private const val RAR4_SOLID_READ_AHEAD = 256 * 1024
    }

    private class Rar5SolidCursor(
        val groupStartIdx: Int,
        val extraDist: Boolean,
        val decoder: Rar5Decoder,
        var nextEntryIdx: Int,
    )

    private val cursorLock = Any()
    private val indexByHeaderPos = allEntries.withIndex().associate { (i, e) -> e.headerPos to i }
    private var rar5Cursor: Rar5SolidCursor? = null

    fun extractSolidEntry(entry: RarEntry, cancelSignal: CancelSignal): ByteArray {
        pageCache.get(archiveKey, entry.headerPos)?.let { return it }
        val targetIdx = indexByHeaderPos[entry.headerPos]
            ?: throw IOException("RAR entry not found at headerPos=${entry.headerPos}")

        if (entry.isRar5) {
            return extractSolidRar5(targetIdx, entry, cancelSignal)
        }
        return extractSolidRar4(entry, cancelSignal)
    }

    private fun extractSolidRar5(targetIdx: Int, target: RarEntry, cancelSignal: CancelSignal): ByteArray {
        // Tier 1: Wire-efficient standalone jump probe — fetch ONLY target's compressed payload.
        // If it carries its own Huffman tables (tablePresent=1) and has zero cross-file LZ refs,
        // it decodes cleanly to a CRC32-verified page with 0 bytes downloaded from prior entries.
        var prefetchedTarget: ByteArray? = null
        if (target.packedSize in 1L..MAX_STANDALONE_PROBE_BYTES) {
            val payload = fetchExactRange(target.payloadPos, target.endPosInclusive, cancelSignal)
            if (hasRar5BlockHeaderWithTables(payload)) {
                tryStandaloneRar5Decode(payload, target, cancelSignal)?.let { decoded ->
                    pageCache.put(archiveKey, target.headerPos, decoded)
                    return decoded
                }
            }
            prefetchedTarget = payload
        }

        // Tier 2: Resume active solid-group cursor, or start from nearest !isSolid reset entry.
        synchronized(cursorLock) {
            pageCache.get(archiveKey, target.headerPos)?.let { return it }

            val groupStartIdx = findRar5GroupStart(targetIdx)
            val extraDist = target.unpackVersion == 70
            val cursor = rar5Cursor?.takeIf {
                it.groupStartIdx == groupStartIdx &&
                    it.nextEntryIdx <= targetIdx &&
                    it.extraDist == extraDist
            } ?: createRar5Cursor(groupStartIdx, targetIdx, extraDist).also { rar5Cursor = it }

            val needed = (cursor.nextEntryIdx..targetIdx)
                .filter { i ->
                    val e = allEntries[i]
                    e.isRar5 && e.method > 0 && !e.isDir && !e.isRedir
                }

            val spans = buildCoalescedSpans(needed, if (prefetchedTarget != null) target.headerPos else null)
            try {
                for (span in spans) {
                    val lastIdx = span.last()
                    val firstEntry = allEntries[span.first()]
                    val lastEntry = allEntries[lastIdx]
                    val spanStart = firstEntry.payloadPos
                    val spanEnd = lastEntry.endPosInclusive

                    client.executeRange(resolvedUrl, headersProvider(), spanStart..spanEnd, cancelSignal) { resp ->
                        if (!resp.isSuccessful) throw RarHttpException(resp.code, "Unexpected HTTP ${resp.code} reading solid RAR5 stream")
                        val src = resp.body.source()
                        var streamPos = spanStart
                        for (idx in span) {
                            val e = allEntries[idx]
                            val gap = e.payloadPos - streamPos
                            require(gap >= 0L) { "Solid RAR5 stream position drifted ($streamPos > ${e.payloadPos})" }
                            if (gap > 0L) src.skip(gap)
                            val bounded = BoundedInputStream(src.inputStream(), e.packedSize, cancelSignal)
                            val decoded = decodeSolidCursorEntry(cursor, e, bounded, isTarget = e.headerPos == target.headerPos, cancelSignal)
                            streamPos = e.payloadPos + e.packedSize
                            cursor.nextEntryIdx = idx + 1
                            if (e.headerPos == target.headerPos && decoded != null) {
                                return@executeRange decoded
                            }
                        }
                        null
                    }?.let { return it }
                }

                if (prefetchedTarget != null && cursor.nextEntryIdx == targetIdx) {
                    val bounded = java.io.ByteArrayInputStream(prefetchedTarget)
                    val decoded = decodeSolidCursorEntry(cursor, target, bounded, isTarget = true, cancelSignal)
                    cursor.nextEntryIdx = targetIdx + 1
                    if (decoded != null) return decoded
                }

                pageCache.get(archiveKey, target.headerPos)?.let { return it }
                throw IOException("Solid RAR5 cursor completed without producing target at headerPos=${target.headerPos}")
            } catch (e: Exception) {
                rar5Cursor = null
                throw e
            }
        }
    }

    private fun tryStandaloneRar5Decode(payload: ByteArray, entry: RarEntry, cancelSignal: CancelSignal): ByteArray? {
        if (entry.unpackVersion != 50 && entry.unpackVersion != 70) return null
        if (!entry.unpackedSizeUnknown && entry.unpackSize !in 0L..MAX_IMAGE_BYTES) return null
        return try {
            val outBuf = java.io.ByteArrayOutputStream(entry.unpackSize.coerceIn(0L, 4L * 1024L * 1024L).toInt())
            val outputLimit = if (entry.unpackedSizeUnknown) MAX_IMAGE_BYTES else entry.unpackSize
            val sink = CrcBoundedOutputStream(outBuf, outputLimit, entry.headerPos, cancelSignal)
            Rar5Decoder(
                initialInput = java.io.ByteArrayInputStream(payload),
                dictSize = entry.dictSize,
                extraDist = entry.unpackVersion == 70,
                maxDictionarySize = maxDictionarySize,
                expectedUnpackedSize = entry.unpackSize,
                maxUnpackedSize = MAX_IMAGE_BYTES,
                unpackedSizeUnknown = entry.unpackedSizeUnknown,
                strictStandalone = true,
            ).decode(entry.unpackSize, entry.method, sink)
            sink.flush()
            verifyEntryCrc(entry, sink.crc)
            outBuf.toByteArray()
        } catch (_: CrossFileDependencyException) {
            null
        } catch (_: Exception) {
            if (cancelSignal.isCancelled) throw IOException("Canceled")
            null
        }
    }

    private fun decodeSolidCursorEntry(
        cursor: Rar5SolidCursor,
        entry: RarEntry,
        input: InputStream,
        isTarget: Boolean,
        cancelSignal: CancelSignal,
    ): ByteArray? {
        val shouldCache = isTarget || (
            isRenderableImageName(entry.filename) &&
                !entry.unpackedSizeUnknown &&
                entry.unpackSize in 0L..MAX_CACHEABLE_PAGE_BYTES
            )
        val outBuf = if (shouldCache) {
            java.io.ByteArrayOutputStream(entry.unpackSize.coerceIn(0L, 4L * 1024L * 1024L).toInt())
        } else {
            null
        }
        val outputLimit = if (entry.unpackedSizeUnknown) MAX_IMAGE_BYTES else entry.unpackSize
        val sink = CrcBoundedOutputStream(outBuf, outputLimit, entry.headerPos, cancelSignal)
        val entryIsSolidContinuation = cursor.nextEntryIdx > cursor.groupStartIdx
        cursor.decoder.decodeFile(
            packedInput = input,
            unpackedSize = entry.unpackSize,
            method = entry.method,
            isSolid = entryIsSolidContinuation,
            out = sink,
            unpackedSizeUnknown = entry.unpackedSizeUnknown,
            maxUnpackedSize = MAX_IMAGE_BYTES,
        )
        sink.flush()
        verifyEntryCrc(entry, sink.crc)
        val bytes = outBuf?.toByteArray()
        if (bytes != null) {
            pageCache.put(archiveKey, entry.headerPos, bytes)
        }
        return bytes
    }

    private fun findRar5GroupStart(targetIdx: Int): Int {
        var i = targetIdx
        while (i > 0) {
            val e = allEntries[i]
            if (e.isRar5 && e.method > 0 && !e.isSolid) return i
            i--
        }
        return 0
    }

    private fun createRar5Cursor(groupStartIdx: Int, targetIdx: Int, extraDist: Boolean): Rar5SolidCursor {
        var maxDict = allEntries[groupStartIdx].dictSize.coerceAtLeast(0x10000L)
        var groupUnpack = 0L
        var anyUnknown = false
        for (i in groupStartIdx..allEntries.lastIndex) {
            val e = allEntries[i]
            if (i > groupStartIdx && e.isRar5 && e.method > 0 && !e.isSolid) break
            if (!e.isRar5 || e.method <= 0 || e.isDir || e.isRedir) continue
            maxDict = maxOf(maxDict, e.dictSize)
            if (e.unpackedSizeUnknown) {
                anyUnknown = true
            } else if (groupUnpack <= Long.MAX_VALUE - e.unpackSize) {
                groupUnpack += e.unpackSize
            }
        }
        // Keep the window bounded by maxDictionarySize so archives larger than maxDictionarySize
        // still decode cleanly whenever actual match distances fit inside the window.
        val windowBound = if (anyUnknown) maxDictionarySize else minOf(maxOf(allEntries[targetIdx].unpackSize, groupUnpack), maxDictionarySize)
        val decoder = Rar5Decoder(
            dictSize = maxDict,
            extraDist = extraDist,
            maxDictionarySize = maxDictionarySize,
            expectedUnpackedSize = windowBound,
        )
        return Rar5SolidCursor(
            groupStartIdx = groupStartIdx,
            extraDist = extraDist,
            decoder = decoder,
            nextEntryIdx = groupStartIdx,
        )
    }

    private fun buildCoalescedSpans(indices: List<Int>, skipHeaderPos: Long?): List<List<Int>> {
        val filtered = if (skipHeaderPos != null) indices.filter { allEntries[it].headerPos != skipHeaderPos } else indices
        if (filtered.isEmpty()) return emptyList()
        val spans = ArrayList<List<Int>>()
        var current = ArrayList<Int>().apply { add(filtered[0]) }
        for (k in 1 until filtered.size) {
            val prev = allEntries[filtered[k - 1]]
            val next = allEntries[filtered[k]]
            val gap = next.payloadPos - (prev.payloadPos + prev.packedSize)
            if (gap in 0L..MAX_GAP_COALESCE_BYTES) {
                current.add(filtered[k])
            } else {
                spans.add(current)
                current = ArrayList<Int>().apply { add(filtered[k]) }
            }
        }
        spans.add(current)
        return spans
    }

    private fun fetchExactRange(start: Long, endInclusive: Long, cancelSignal: CancelSignal): ByteArray {
        val expectedLen = endInclusive - start + 1L
        require(expectedLen in 1L..Int.MAX_VALUE.toLong()) { "Invalid range length: $expectedLen" }
        return client.executeRange(resolvedUrl, headersProvider(), start..endInclusive, cancelSignal) { resp ->
            if (!resp.isSuccessful) throw RarHttpException(resp.code, "Unexpected HTTP ${resp.code} fetching RAR5 payload")
            val bytes = resp.body.bytes()
            if (bytes.size.toLong() != expectedLen) {
                throw IOException("Short RAR5 payload read (expected $expectedLen bytes, got ${bytes.size})")
            }
            bytes
        }
    }

    private fun extractSolidRar4(target: RarEntry, cancelSignal: CancelSignal): ByteArray = synchronized(cursorLock) {
        pageCache.get(archiveKey, target.headerPos)?.let { return it }
        val seeker = OkHttpRangeSeeker.create(
            url = resolvedUrl,
            client = client,
            headers = headersProvider(),
            readAheadBytes = RAR4_SOLID_READ_AHEAD,
            cancelSignal = cancelSignal,
        )
        seeker.use { s ->
            Archive(SingleVolumeManager(SeekerByteChannel(s), s.size), null, null).use { archive ->
                for (fh in archive.fileHeaders) {
                    if (fh.isDirectory) continue
                    val hp = fh.positionInFile
                    val isTarget = hp == target.headerPos
                    val unpackSize = fh.fullUnpackSize
                    val shouldCache = isTarget || (
                        isRenderableImageName(fh.fileName) &&
                            unpackSize in 0L..MAX_CACHEABLE_PAGE_BYTES
                        )
                    val outBuf = if (shouldCache) {
                        java.io.ByteArrayOutputStream(unpackSize.coerceIn(0L, 4L * 1024L * 1024L).toInt())
                    } else {
                        null
                    }
                    val sink = CrcBoundedOutputStream(outBuf, MAX_IMAGE_BYTES.coerceAtMost(maxOf(unpackSize, 0L)), hp, cancelSignal)
                    archive.extractFile(fh, sink)
                    sink.flush()
                    if (sink.crc.value.toInt() != fh.fileCRC) {
                        throw IOException("CRC32 checksum mismatch in solid RAR4 at headerPos=$hp")
                    }
                    val bytes = outBuf?.toByteArray()
                    if (bytes != null) {
                        pageCache.put(archiveKey, hp, bytes)
                    }
                    if (isTarget) return bytes ?: ByteArray(0)
                }
            }
        }
        throw IOException("Solid RAR4 entry not found at headerPos=${target.headerPos}")
    }
}
