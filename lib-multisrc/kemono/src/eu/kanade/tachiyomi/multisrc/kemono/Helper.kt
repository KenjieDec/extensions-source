package eu.kanade.tachiyomi.multisrc.kemono

import okhttp3.CacheControl
import okhttp3.Response
import java.io.DataInputStream
import java.io.IOException
import java.io.InputStream
import java.util.Locale
import java.util.zip.CRC32

internal val NO_STORE_CACHE_CONTROL: CacheControl = CacheControl.Builder().noStore().build()

private val RENDERABLE_IMAGE_EXTENSIONS = setOf("png", "jpg", "jpeg", "webp", "gif", "avif", "bmp")

internal fun crc32UInt(data: ByteArray, offset: Int = 0, len: Int = data.size - offset): UInt {
    require(offset >= 0 && len >= 0 && offset + len <= data.size) {
        "Invalid CRC32 slice offset=$offset len=$len size=${data.size}"
    }
    return CRC32().apply { update(data, offset, len) }.value.toUInt()
}

internal fun InputStream.readExactStream(expectedSize: Int): ByteArray {
    if (expectedSize == 0) return ByteArray(0)
    return ByteArray(expectedSize).also { DataInputStream(this).readFully(it) }
}

internal fun isRenderableImageName(name: String): Boolean {
    if (name.isEmpty()) return false
    val norm = name.replace('\\', '/')
    if (norm.endsWith('/')) return false
    val segs = norm.split('/')
    if (segs.any { it.equals("__MACOSX", ignoreCase = true) }) return false
    val base = segs.last()
    val dot = base.lastIndexOf('.')
    return base.isNotEmpty() &&
        !base.startsWith("._") &&
        dot in 1 until base.lastIndex &&
        base.substring(dot + 1).lowercase(Locale.ROOT) in RENDERABLE_IMAGE_EXTENSIONS
}

internal fun naturalComparator(ignoreCase: Boolean = true): Comparator<String> = Comparator { a, b -> compareNatural(a, b, ignoreCase) }

private fun compareNatural(a: String, b: String, ignoreCase: Boolean): Int {
    var i = 0
    var j = 0
    while (i < a.length && j < b.length) {
        val ca = a[i]
        val cb = b[j]
        if (ca in '0'..'9' && cb in '0'..'9') {
            val sA = i
            val sB = j
            while (i < a.length && a[i] in '0'..'9') i++
            while (j < b.length && b[j] in '0'..'9') j++
            var gA = sA
            var gB = sB
            while (gA < i && a[gA] == '0') gA++
            while (gB < j && b[gB] == '0') gB++
            val sLen = i - gA
            sLen.compareTo(j - gB).takeIf { it != 0 }?.let { return it }
            for (k in 0 until sLen) {
                if (a[gA + k] != b[gB + k]) return a[gA + k].compareTo(b[gB + k])
            }
            (i - sA).compareTo(j - sB).takeIf { it != 0 }?.let { return it }
        } else {
            val c = (if (ignoreCase) ca.lowercaseChar() else ca).compareTo(if (ignoreCase) cb.lowercaseChar() else cb)
            if (c != 0) return c
            i++
            j++
        }
    }
    return (a.length - i).compareTo(b.length - j)
}

internal data class ContentRangeInfo(val start: Long, val endInclusive: Long, val totalLength: Long?)

internal fun parseContentRangeHeader(header: String?): ContentRangeInfo? {
    if (header.isNullOrBlank()) return null
    val trimmed = header.trim()
    if (!trimmed.startsWith("bytes ", ignoreCase = true)) return null
    val spec = trimmed.substring(6).trim()
    val slash = spec.indexOf('/')
    if (slash <= 0) return null
    val rangePart = spec.substring(0, slash).trim()
    val totalPart = spec.substring(slash + 1).trim()
    val dash = rangePart.indexOf('-')
    if (dash <= 0) return null
    val start = rangePart.substring(0, dash).toLongOrNull() ?: return null
    val end = rangePart.substring(dash + 1).toLongOrNull() ?: return null
    if (start < 0L || end < start) return null
    val total = if (totalPart == "*") null else totalPart.toLongOrNull()?.takeIf { it > end } ?: return null
    return ContentRangeInfo(start, end, total)
}

internal fun validateRangeResponse(resp: Response, expectedStart: Long, allowHtml: Boolean = false): ContentRangeInfo? {
    if (!allowHtml && resp.header("Content-Type").orEmpty().contains("text/html", ignoreCase = true)) {
        throw IOException("Server returned HTML instead of binary archive")
    }
    if (resp.code == 200 && expectedStart > 0L) {
        throw IOException("Server ignored Range header (HTTP 200 instead of 206)")
    }
    if (resp.code == 206) {
        val rawRange = resp.header("Content-Range")
        if (rawRange != null) {
            val parsed = parseContentRangeHeader(rawRange)
                ?: throw IOException("Invalid Content-Range header: $rawRange")
            if (parsed.start != expectedStart) {
                throw IOException("Content-Range mismatch: expected start=$expectedStart, got ${parsed.start}")
            }
            return parsed
        }
    }
    return null
}
