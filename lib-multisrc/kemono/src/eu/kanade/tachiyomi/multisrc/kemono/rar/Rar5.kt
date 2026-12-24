package eu.kanade.tachiyomi.multisrc.kemono.rar

import java.io.EOFException
import java.io.InputStream
import java.io.OutputStream

data class Rar5CompressionInfo(
    val version: Int,
    val isSolid: Boolean,
    val method: Int,
    val dictSize: Int,
    val extraDist: Boolean,
) {
    companion object {
        private const val FCI_RAR5_COMPAT = 0x00100000L

        fun parse(compInfo: Long): Rar5CompressionInfo {
            val version = (compInfo and 0x3FL).toInt()
            val isSolid = (compInfo and 0x40L) != 0L
            val method = ((compInfo ushr 7) and 0x07L).toInt()
            val dictBits = ((compInfo ushr 10) and (if (version == 0) 0x0FL else 0x1FL)).toInt()
            val dictFrac = if (version == 1) ((compInfo ushr 15) and 0x1FL).toInt() else 0

            val baseDict = 0x20000L shl dictBits
            val totalDict = baseDict + (baseDict / 32L) * dictFrac.toLong()

            return Rar5CompressionInfo(
                version = version,
                isSolid = isSolid,
                method = method,
                dictSize = totalDict.coerceAtMost(Int.MAX_VALUE.toLong()).toInt(),
                extraDist = version == 1 && (compInfo and FCI_RAR5_COMPAT) == 0L,
            )
        }
    }
}

internal class Rar5Decoder(
    packedInput: InputStream,
    dictSize: Int,
    extraDist: Boolean = false,
    maxDictionarySize: Long = 256L * 1024L * 1024L,
    expectedUnpackedSize: Long,
) {
    companion object {
        private const val NC = 306
        private const val DCB = 64
        private const val DCX = 80
        private const val LDC = 16
        private const val RC = 44
        private const val HUFFMAN_BC = 20

        private const val SYM_FILTER = 256
        private const val SYM_REPEAT_LAST = 257
        private const val SYM_RECENT_DIST_START = 258
        private const val SYM_RECENT_DIST_END = 261
        private const val SYM_LENGTH_START = 262

        private const val FLUSH_THRESHOLD_BYTES = 32_768L
    }

    private val window = RarDecodeWindow(dictSize, maxDictionarySize, expectedUnpackedSize)
    private val bitReader = RarBitReader(packedInput)

    private val distCodes = if (extraDist) DCX else DCB
    private val totalCodes = NC + distCodes + LDC + RC
    private val codeLengths = IntArray(totalCodes)

    private val bitLengthTable = RarHuffmanDecoder()
    private val mainTable = RarHuffmanDecoder()
    private val distTable = RarHuffmanDecoder()
    private val lowDistTable = RarHuffmanDecoder()
    private val repDistTable = RarHuffmanDecoder()
    private var tablesInitialized = false

    private val oldDist = IntArray(4)
    private var lastLength = 0
    private var totalWritten = 0L

    fun decode(unpackedSize: Long, method: Int, out: OutputStream): Long {
        require(method in 1..5) { "Unsupported RAR5 compression method: $method" }
        if (unpackedSize == 0L) return 0L

        while (!decodeNextBlock(unpackedSize, out)) {
            // Decode until the last block flag is set.
        }

        require(totalWritten == unpackedSize) {
            "RAR5 unpacked size mismatch: expected $unpackedSize bytes, decoded $totalWritten bytes"
        }
        return totalWritten
    }

    private fun decodeNextBlock(expectedUnpackedSize: Long, out: OutputStream): Boolean {
        bitReader.alignByte()

        val blockFlags = bitReader.readBits(8)
        val byteCount = ((blockFlags ushr 3) and 0x03) + 1
        require(byteCount != 4) { "Invalid RAR5 block header byteCount: $byteCount" }

        val blockBitSize = (blockFlags and 0x07) + 1
        val isLastBlock = (blockFlags and 0x40) != 0
        val tablePresent = (blockFlags and 0x80) != 0
        val expectedChecksum = bitReader.readBits(8)

        var blockSize = 0L
        var calcChecksum = 0x5A xor blockFlags
        for (i in 0 until byteCount) {
            val b = bitReader.readBits(8)
            blockSize = blockSize or (b.toLong() shl (8 * i))
            calcChecksum = calcChecksum xor b
        }

        require((calcChecksum and 0xFF) == expectedChecksum) {
            "RAR5 block header checksum mismatch (expected=0x${expectedChecksum.toString(16)}, " +
                "actual=0x${(calcChecksum and 0xFF).toString(16)})"
        }
        require(blockSize >= 1L) { "Invalid RAR5 block size: $blockSize" }

        val blockEndBit = bitReader.totalBitsRead + (blockSize - 1L) * 8L + blockBitSize

        if (tablePresent) readHuffmanTables()
        require(tablesInitialized) { "RAR5 compressed block missing initial Huffman tables" }

        while (bitReader.totalBitsRead < blockEndBit) {
            val sym = mainTable.readSym(bitReader)
            when {
                sym < 256 -> window.writeByte(sym)

                sym == SYM_FILTER -> {
                    throw UnsupportedOperationException("RAR5 post-processing filters are not supported")
                }

                sym == SYM_REPEAT_LAST -> {
                    if (lastLength > 0) window.copyBytes(oldDist[0], lastLength)
                }

                sym in SYM_RECENT_DIST_START..SYM_RECENT_DIST_END -> {
                    val distIdx = sym - SYM_RECENT_DIST_START
                    val distance = oldDist[distIdx]
                    for (i in distIdx downTo 1) oldDist[i] = oldDist[i - 1]
                    oldDist[0] = distance

                    lastLength = slotToLength(repDistTable.readSym(bitReader))
                    window.copyBytes(distance, lastLength)
                }

                sym in SYM_LENGTH_START until NC -> {
                    var length = slotToLength(sym - SYM_LENGTH_START)
                    val distance64 = decodeDistance(distTable.readSym(bitReader))
                    require(distance64 <= window.declaredDictSize.toLong()) {
                        "RAR5 match distance $distance64 exceeds dictionary (${window.declaredDictSize})"
                    }
                    val distance = distance64.toInt()

                    if (distance > 0x100) length++
                    if (distance > 0x2000) length++
                    if (distance > 0x40000) length++

                    oldDist[3] = oldDist[2]
                    oldDist[2] = oldDist[1]
                    oldDist[1] = oldDist[0]
                    oldDist[0] = distance
                    lastLength = length

                    window.copyBytes(distance, length)
                }

                else -> throw IllegalStateException("Unexpected RAR5 main Huffman symbol: $sym")
            }

            if (window.availableToFlush() >= FLUSH_THRESHOLD_BYTES) {
                totalWritten += window.flushTo(out)
            }
            require(window.writePos <= expectedUnpackedSize) {
                "RAR5 stream exceeded expected unpacked size (${window.writePos} > $expectedUnpackedSize)"
            }
        }

        require(bitReader.totalBitsRead <= blockEndBit) {
            "RAR5 block overran declared size by ${bitReader.totalBitsRead - blockEndBit} bits"
        }

        totalWritten += window.flushTo(out)
        return isLastBlock
    }

    private fun readHuffmanTables() {
        val bitLengths = IntArray(HUFFMAN_BC)
        var i = 0
        while (i < HUFFMAN_BC) {
            val len = bitReader.readBits(4)
            if (len == 15) {
                val zeroCount = bitReader.readBits(4)
                if (zeroCount == 0) {
                    bitLengths[i++] = 15
                } else {
                    val end = minOf(HUFFMAN_BC, i + zeroCount + 2)
                    while (i < end) bitLengths[i++] = 0
                }
            } else {
                bitLengths[i++] = len
            }
        }
        bitLengthTable.init(bitLengths)

        var idx = 0
        while (idx < totalCodes) {
            val sym = bitLengthTable.readSym(bitReader)
            when (sym) {
                in 0..15 -> codeLengths[idx++] = sym
                16, 17, 18, 19 -> {
                    val isPrev = sym <= 17
                    if (isPrev) require(idx > 0) { "Huffman repeat-previous code ($sym) at index 0" }
                    val repeat = if ((sym and 1) == 0) bitReader.readBits(3) + 3 else bitReader.readBits(7) + 11
                    val value = if (isPrev) codeLengths[idx - 1] else 0
                    val end = minOf(totalCodes, idx + repeat)
                    while (idx < end) codeLengths[idx++] = value
                }
                else -> throw IllegalStateException("Invalid Huffman bit-length symbol: $sym")
            }
        }

        mainTable.init(codeLengths, 0, NC)
        distTable.init(codeLengths, NC, distCodes)
        lowDistTable.init(codeLengths, NC + distCodes, LDC)
        repDistTable.init(codeLengths, NC + distCodes + LDC, RC)
        tablesInitialized = true
    }

    private fun slotToLength(slot: Int): Int {
        if (slot < 8) return slot + 2
        val lBits = slot / 4 - 1
        val base = (4 or (slot and 3)) shl lBits
        return base + bitReader.readBits(lBits) + 2
    }

    private fun decodeDistance(distSlot: Int): Long {
        if (distSlot < 4) return distSlot + 1L
        val dBits = distSlot / 2 - 1
        val base = (2L or (distSlot and 1).toLong()) shl dBits
        if (dBits < 4) return base + bitReader.readBits(dBits) + 1L

        var high = 0L
        if (dBits > 4) {
            var left = dBits - 4
            while (left > 0) {
                val chunk = minOf(left, 16)
                high = (high shl chunk) or bitReader.readBits(chunk).toLong()
                left -= chunk
            }
            high = high shl 4
        }
        return base + high + lowDistTable.readSym(bitReader) + 1L
    }
}

private class RarBitReader(
    private val input: InputStream,
    bufferSize: Int = 8192,
) {
    private val byteBuf = ByteArray(bufferSize)
    private var bytePos = 0
    private var byteLimit = 0

    private var bitBuf = 0L
    private var bitsLeft = 0
    private var eofReached = false

    var totalBitsRead = 0L
        private set

    private fun fillBits(minBits: Int) {
        while (bitsLeft < minBits) {
            if (bytePos >= byteLimit) {
                if (eofReached) break
                bytePos = 0
                byteLimit = input.read(byteBuf, 0, byteBuf.size)
                if (byteLimit <= 0) {
                    byteLimit = 0
                    eofReached = true
                    break
                }
            }
            bitBuf = (bitBuf shl 8) or (byteBuf[bytePos++].toInt() and 0xFF).toLong()
            bitsLeft += 8
        }
    }

    fun readBits(n: Int): Int {
        if (n == 0) return 0
        require(n in 1..32) { "Bit count out of range: $n" }
        fillBits(n)
        if (bitsLeft < n) throw EOFException("Unexpected EOF while reading $n bits (only $bitsLeft available)")
        val mask = if (n == 32) 0xFFFFFFFFL else (1L shl n) - 1L
        val value = ((bitBuf ushr (bitsLeft - n)) and mask).toInt()
        consumeBits(n)
        return value
    }

    fun peek16Padded(n: Int = 15): Int {
        fillBits(n)
        val avail = minOf(bitsLeft, n)
        if (avail == 0) return 0
        val raw = ((bitBuf ushr (bitsLeft - avail)) and ((1L shl avail) - 1L)).toInt()
        return (avail shl 16) or (raw shl (16 - avail))
    }

    fun consumeBits(n: Int) {
        if (n == 0) return
        require(n in 1..bitsLeft) { "Cannot consume $n bits (only $bitsLeft buffered)" }
        bitsLeft -= n
        bitBuf = if (bitsLeft == 0) 0L else bitBuf and ((1L shl bitsLeft) - 1L)
        totalBitsRead += n
    }

    fun alignByte() {
        val rem = bitsLeft and 7
        if (rem > 0) consumeBits(rem)
    }
}

private class RarHuffmanDecoder {
    companion object {
        private const val MAX_CODE_LENGTH = 15
        private const val MAX_QUICK_BITS = 10
        private const val MAX_QUICK_SIZE = 1 shl MAX_QUICK_BITS
    }

    private val limit = IntArray(MAX_CODE_LENGTH + 1)
    private val pos = IntArray(MAX_CODE_LENGTH + 1)
    private val counts = IntArray(MAX_CODE_LENGTH + 1)
    private val writeOffsets = IntArray(MAX_CODE_LENGTH + 1)
    private val quickLen = IntArray(MAX_QUICK_SIZE)
    private val quickSym = IntArray(MAX_QUICK_SIZE)
    private var symbol = IntArray(0)
    private var minLen = 0
    private var quickBits = 0

    fun init(lengths: IntArray, offset: Int = 0, count: Int = lengths.size - offset) {
        limit.fill(0)
        pos.fill(0)
        counts.fill(0)
        quickLen.fill(0)
        quickSym.fill(0)

        var totalSymbols = 0
        for (i in 0 until count) {
            val len = lengths[offset + i]
            require(len in 0..MAX_CODE_LENGTH) { "Invalid Huffman code length: $len" }
            if (len > 0) {
                counts[len]++
                totalSymbols++
            }
        }

        if (totalSymbols == 0) {
            minLen = 0
            quickBits = 0
            return
        }

        if (symbol.size < totalSymbols) symbol = IntArray(totalSymbols)
        minLen = (1..MAX_CODE_LENGTH).first { counts[it] > 0 }
        quickBits = minOf((MAX_CODE_LENGTH downTo 1).first { counts[it] > 0 }, MAX_QUICK_BITS)

        var code = 0
        var symOffset = 0
        for (len in 1..MAX_CODE_LENGTH) {
            code = code shl 1
            pos[len] = symOffset
            val c = counts[len]
            if (c > 0) {
                require(code + c <= (1 shl len)) { "Over-subscribed canonical Huffman tree at length $len" }
                code += c
                symOffset += c
            }
            limit[len] = code shl (16 - len)
        }

        System.arraycopy(pos, 0, writeOffsets, 0, MAX_CODE_LENGTH + 1)
        for (sym in 0 until count) {
            val len = lengths[offset + sym]
            if (len > 0) symbol[writeOffsets[len]++] = sym
        }

        for (len in minLen..quickBits) {
            val startIdx = pos[len]
            val baseCode = if (len == 1) 0 else (limit[len - 1] ushr (16 - len))
            val shift = quickBits - len
            for (i in startIdx until startIdx + counts[len]) {
                val c = baseCode + (i - startIdx)
                val sym = symbol[i]
                for (q in (c shl shift) until ((c + 1) shl shift)) {
                    quickLen[q] = len
                    quickSym[q] = sym
                }
            }
        }
    }

    fun readSym(br: RarBitReader): Int {
        require(minLen > 0) { "Attempted to decode symbol from an empty Huffman table" }

        val packed = br.peek16Padded(MAX_CODE_LENGTH)
        val availBits = packed ushr 16
        val v = packed and 0xFFFF
        if (availBits == 0) throw EOFException("Unexpected EOF while decoding Huffman symbol")

        if (quickBits > 0 && v < limit[quickBits]) {
            val qIdx = v ushr (16 - quickBits)
            val len = quickLen[qIdx]
            if (len > availBits) throw EOFException("Unexpected EOF mid-Huffman code")
            br.consumeBits(len)
            return quickSym[qIdx]
        }

        for (bits in maxOf(minLen, quickBits + 1)..MAX_CODE_LENGTH) {
            if (v < limit[bits]) {
                if (bits > availBits) throw EOFException("Unexpected EOF mid-Huffman code")
                val idx = pos[bits] + ((v - limit[bits - 1]) ushr (16 - bits))
                br.consumeBits(bits)
                return symbol[idx]
            }
        }

        throw IllegalStateException("Invalid Huffman bitstream code (v=0x${v.toString(16)})")
    }
}

private class RarDecodeWindow(
    requestedDictSize: Int,
    maxDictionarySize: Long = 256L * 1024L * 1024L,
    expectedUnpackedSize: Long,
) {
    val size: Int
    val declaredDictSize: Int
    private val mask: Int
    private val buf: ByteArray

    var writePos = 0L
        private set
    private var readPos = 0L

    init {
        require(requestedDictSize > 0) { "Dictionary size must be positive: $requestedDictSize" }
        var declaredPow2 = 0x10000L
        while (declaredPow2 < requestedDictSize.toLong()) declaredPow2 = declaredPow2 shl 1
        require(declaredPow2 <= maxDictionarySize && declaredPow2 <= Int.MAX_VALUE.toLong()) {
            "Requested RAR dictionary size ($declaredPow2 bytes) exceeds maxDictionarySize ($maxDictionarySize bytes)"
        }
        declaredDictSize = declaredPow2.toInt()

        require(expectedUnpackedSize >= 0L) { "Unpacked size must be non-negative: $expectedUnpackedSize" }
        var allocPow2 = 0x10000L
        while (allocPow2 < expectedUnpackedSize && allocPow2 < declaredPow2) {
            allocPow2 = allocPow2 shl 1
        }
        size = minOf(declaredPow2, allocPow2).toInt()
        mask = size - 1
        buf = ByteArray(size)
    }

    fun availableToFlush(): Long = writePos - readPos

    fun writeByte(b: Int) {
        buf[(writePos and mask.toLong()).toInt()] = b.toByte()
        writePos++
    }

    fun copyBytes(distance: Int, length: Int) {
        require(distance in 1..declaredDictSize) {
            "Invalid LZ match distance: $distance (dictionary=$declaredDictSize)"
        }
        require(distance.toLong() <= writePos) {
            "Invalid non-solid RAR5 match distance $distance before start of stream (writePos=$writePos)"
        }
        if (length <= 0) return

        var srcPos = writePos - distance.toLong()
        if (distance >= length) {
            var rem = length
            while (rem > 0) {
                val srcIdx = (srcPos and mask.toLong()).toInt()
                val dstIdx = (writePos and mask.toLong()).toInt()
                val chunk = minOf(rem, minOf(size - srcIdx, size - dstIdx))
                System.arraycopy(buf, srcIdx, buf, dstIdx, chunk)
                srcPos += chunk
                writePos += chunk
                rem -= chunk
            }
        } else {
            repeat(length) {
                buf[(writePos and mask.toLong()).toInt()] = buf[(srcPos and mask.toLong()).toInt()]
                srcPos++
                writePos++
            }
        }
    }

    fun flushTo(out: OutputStream): Long {
        if (readPos >= writePos) return 0L
        var cur = readPos
        var rem = (writePos - readPos).toInt()
        val flushed = rem.toLong()
        while (rem > 0) {
            val idx = (cur and mask.toLong()).toInt()
            val chunk = minOf(rem, size - idx)
            out.write(buf, idx, chunk)
            cur += chunk
            rem -= chunk
        }
        readPos = cur
        return flushed
    }
}
