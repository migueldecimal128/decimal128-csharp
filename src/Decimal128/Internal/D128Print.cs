// decimal128 to-string formatting. `d128_format` is the boundary entry. Its style codes
// are the canonical package-boundary values, consistent with the Int-only Core
// boundary: FORMAT_AUTO, the GDAS to-scientific form (plain when the exponent is <= 0
// and the adjusted exponent is >= -6, scientific otherwise); FORMAT_EXPONENTIAL;
// FORMAT_ENGINEERING; FORMAT_COEFFICIENT_QEXP, the raw coefficient and qExp; and
// FORMAT_INTEL_LIBBID, the text of Intel libbid's bid128_to_string.
//
// `d128_formatInto` is the caller-buffer entry: the same text as ASCII bytes, written
// into a span of at least 64 bytes.
//
// In C#: `d128_format` renders directly into a heap-allocated string.

using System;
using System.Buffers.Binary;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.CalcBitLenDigitLen;
using static Decimal128.Internal.D128Constants;
using static Decimal128.Internal.IntegerParsePrint;
using static Decimal128.Internal.QuadTab;

namespace Decimal128.Internal;

internal static class D128Print
{
    // Format-style selector codes for d128_format.
    public const int FORMAT_AUTO = 0;             // GDAS auto: plain within [-6,0], scientific otherwise
    public const int FORMAT_EXPONENTIAL = 1;      // always exponential
    public const int FORMAT_ENGINEERING = 2;      // scientific, exponent a multiple of 3
    public const int FORMAT_COEFFICIENT_QEXP = 3; // raw coefficient × 10^qExp
    public const int FORMAT_INTEL_LIBBID = 4;     // bid128_to_string's text: +123E-2, +Inf, +NaN, +SNaN

    // Renders `x` as text in `formatStyle`, one of the `FORMAT_*` styles. A coefficient
    // below 10^8 at qExp -6 to 0 in the auto and engineering styles takes the short path,
    // an integer from 10^8 to below 10^16 in those styles the two-lane path; everything
    // else is d128ToString.
    //
    // In C#: an integer below 16 is first looked up in smallIntegerStrings, which needs
    // no allocation. The short path allocates its string, so the caller has a frame on
    // every path anyway, and the paths past it are left to the JIT to inline: putting the
    // short path or d128ToString out of line made telco or the other paths slower.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static string d128_format(d128 x, int formatStyle)
    {
        // No finite test: a non-finite value has NON_FINITE_BIAS in its coefficient's high
        // bits (and a qExp above the finite range), so both fast-path tests reject it.
        if ((formatStyle == FORMAT_AUTO) || (formatStyle == FORMAT_ENGINEERING))
        {
            U128 c = d128.d128_u128(x);
            int qExp = d128.d128_qExp(x);
            if ((c.dw1 == 0) && ((ulong)c.dw0 < SHORT_COEFF) &&
                ((uint)(qExp - minPlainExponent) <= (uint)-minPlainExponent))
            {
                uint s = (d128.d128_signFlag(x)) ? 1u : 0u;
                if (((ulong)c.dw0 | (uint)qExp) < (ulong)smallIntegerMaxx) // qExp 0, c < 16
                {
                    return smallIntegerStrings[(int)((s << smallIntegerMaxxPow2) | (uint)c.dw0) & smallIntegerBCE];
                }
                return toShortString(s, (uint)-qExp, (ulong)c.dw0);
            }
            if ((c.dw1 == 0) && (qExp == 0) && ((ulong)c.dw0 < TWO_LANE_COEFF))
            {
                uint s = (d128.d128_signFlag(x)) ? 1u : 0u;
                return toTwoLaneIntegerString(s, (ulong)c.dw0);
            }
        }
        return d128ToString(x, formatStyle);
    }

    // Writes the text of `x` in `formatStyle` (one of the `FORMAT_*` styles) as ASCII
    // bytes at dst[0 ..] and returns how many it wrote: the same text as d128_format.
    // dst needs 64 bytes of room; bytes past the returned length, inside those 64, may
    // be overwritten with scratch. No terminator is written.
    //
    // A coefficient below 10^8 at qExp -6 to 0 in the auto and engineering styles takes
    // the short path, an integer from 10^8 to below 10^16 in those styles the two-lane
    // path; everything else is formatIntoPastShortPath.
    public static int d128_formatInto(d128 x, int formatStyle, Span<byte> dst)
    {
        verify("d128_formatInto: dst needs 64 bytes", (dst.Length >= FORMAT_INTO_ROOM));
        // No finite test: a non-finite value has NON_FINITE_BIAS in its coefficient's high
        // bits (and a qExp above the finite range), so both fast-path tests reject it.
        if ((formatStyle == FORMAT_AUTO) || (formatStyle == FORMAT_ENGINEERING))
        {
            U128 c = d128.d128_u128(x);
            int qExp = d128.d128_qExp(x);
            if ((c.dw1 == 0) && ((ulong)c.dw0 < SHORT_COEFF) &&
                ((uint)(qExp - minPlainExponent) <= (uint)-minPlainExponent))
            {
                uint s = (d128.d128_signFlag(x)) ? 1u : 0u;
                return toShortBytes(s, (uint)-qExp, (ulong)c.dw0, ref MemoryMarshal.GetReference(dst));
            }
            if ((c.dw1 == 0) && (qExp == 0) && ((ulong)c.dw0 < TWO_LANE_COEFF))
            {
                uint s = (d128.d128_signFlag(x)) ? 1u : 0u;
                return toTwoLaneIntegerBytes(s, (ulong)c.dw0, ref MemoryMarshal.GetReference(dst));
            }
        }
        return formatIntoPastShortPath(x, formatStyle, dst);
    }

    // d128_formatInto's paths past the short one, out of line: the short path sets up no
    // frame for them.
    //
    // Plain output (an integer, or digits with a decimal point and no exponent) of a
    // finite value whose coefficient fits in 64 bits takes the 64-bit lane fast path,
    // integers below 16 included. Everything else (NaN/Inf, coefficients of 2^64 and
    // above, exponential, engineering-with-exponent and coefficient-qExp output, plain
    // output whose adjusted exponent is below -6) renders through d128ToBytes.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static int formatIntoPastShortPath(d128 x, int formatStyle, Span<byte> dst)
    {
        if (((formatStyle == FORMAT_AUTO) || (formatStyle == FORMAT_ENGINEERING)) && d128.d128_isFIN(x))
        {
            U128 c = d128.d128_u128(x);
            if (c.dw1 == 0)
            {
                bool sign = d128.d128_signFlag(x);
                int qExp = d128.d128_qExp(x);
                if (qExp == 0)
                {
                    return integerInto64(sign, (ulong)c.dw0, dst);
                }
                int n = digitLen_int_128(c.dw0, 0);
                int eExp = qExp + ((n == 0) ? 0 : n - 1);
                if ((qExp < 0) && (eExp >= minPlainExponent))
                {
                    return decimalPointInto64(sign, (ulong)c.dw0, n, -qExp, dst);
                }
            }
        }
        return d128ToBytes(x, formatStyle, ref MemoryMarshal.GetReference(dst));
    }

    // The room d128_formatInto needs in its destination.
    public const int FORMAT_INTO_ROOM = 64;

    // ---- 64-bit coefficient fast path (d128_formatInto) ----
    //
    // The coefficient becomes up to three 8-digit lanes held in registers: l0 (top, at
    // most 4 digits), l1, l2 (low 8 digits), read as a 24-character, zero-padded digit
    // string. A lane is one ulong whose bytes are ASCII digits, first digit in the low
    // byte. Any 8-character window of the digit string is a funnel shift across two
    // lanes, so nothing is read back from memory. Each window is written with one 8-byte
    // little-endian store; windows are written left to right, so a later one overwrites
    // the bytes an earlier one wrote beyond its own, and the last may write scratch past
    // the text (always inside the 64 bytes of room: the text is at most 28 bytes, and a
    // store starts before its end).

    private const ulong LANE_ZERO_POINT_ZEROS = 0x3030303030302E30UL; // "0.000000"
    private const long M_U64_DIV_1E4_LANE = 0x346DC5D63886594BL;
    private const long M_U64_DIV_1E8_LANE = unchecked((long)0xABCC77118461CEFDUL);
    private const ulong LANE_1E8 = 100000000UL;

    // v < 1e8 -> its 8 decimal digits as one lane: v / 1e4 by multiply-high, then one
    // QUAD_TAB entry for each half.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong render8Lane(ulong v)
    {
        ulong hi = (ulong)umulHi_64_64x64((long)v, M_U64_DIV_1E4_LANE) >> 11;
        return (ulong)quadTab(hi) | ((ulong)quadTab(v - hi * 10000) << 32);
    }

    // Builds only the lanes `u` needs: one below 1e8, two below 1e16, else three.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void u64ToLanes(ulong u, out ulong l0, out ulong l1, out ulong l2)
    {
        if (u < LANE_1E8)
        {
            l0 = 0;
            l1 = 0;
            l2 = render8Lane(u);
        }
        else if (u < LANE_1E8 * LANE_1E8)
        {
            ulong q1 = (ulong)umulHi_64_64x64((long)u, M_U64_DIV_1E8_LANE) >> 26;
            l0 = 0;
            l1 = render8Lane(q1);
            l2 = render8Lane(u - q1 * LANE_1E8);
        }
        else
        {
            ulong q1 = (ulong)umulHi_64_64x64((long)u, M_U64_DIV_1E8_LANE) >> 26;
            ulong q2 = (ulong)umulHi_64_64x64((long)q1, M_U64_DIV_1E8_LANE) >> 26;
            l0 = render8Lane(q2);
            l1 = render8Lane(q1 - q2 * LANE_1E8);
            l2 = render8Lane(u - q1 * LANE_1E8);
        }
    }

    // The 8 characters starting at position p (0..23) of the 24-character digit string.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong laneWindow(ulong l0, ulong l1, ulong l2, int p)
    {
        int k = p >> 3;
        int r = (p & 7) << 3;
        ulong a = (k == 0) ? l0 : ((k == 1) ? l1 : l2);
        ulong b = (k == 0) ? l1 : ((k == 1) ? l2 : 0);
        return (a >> r) | ((b << (56 - r)) << 8);
    }

    // Writes the 8 bytes of w (first character in the low byte) at dst[i .. i + 7].
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void storeLane(Span<byte> dst, int i, ulong w)
    {
        BinaryPrimitives.WriteUInt64LittleEndian(dst.Slice(i, 8), w);
    }

    // Writes the 8 bytes of w, low byte first, at p[0 .. 7], in one store on any host byte
    // order: storeLane without the span.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void storeEightBytes(ref byte p, ulong w)
    {
        if (!BitConverter.IsLittleEndian)
        {
            w = BinaryPrimitives.ReverseEndianness(w);
        }
        Unsafe.WriteUnaligned(ref p, w);
    }

    // Writes the 8 bytes of w, low byte first, as 8 UTF-16 characters at p[0 .. 7]: two
    // storeFourChars.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void storeEightChars(ref char p, ulong w)
    {
        storeFourChars(ref p, (uint)w);
        storeFourChars(ref Unsafe.Add(ref p, 4), (uint)(w >> 32));
    }

    // Integer output of coefficient u, with a leading minus when sign is set.
    private static int integerInto64(bool sign, ulong u, Span<byte> dst)
    {
        int s = (sign) ? 1 : 0;
        int n = digitLen_int_128((long)u, 0);
        if (n == 0)
        {
            n = 1;
        }
        u64ToLanes(u, out ulong l0, out ulong l1, out ulong l2);
        dst[0] = ascii_minus;
        int p = 24 - n;
        int j = 0;
        while (j < n)
        {
            storeLane(dst, s + j, laneWindow(l0, l1, l2, p + j));
            j += 8;
        }
        return s + n;
    }

    // Decimal-point output of an n-digit coefficient u (n 0..20) with f digits after the
    // point (f - n <= 5; f <= 6 when n is 0).
    private static int decimalPointInto64(bool sign, ulong u, int n, int f, Span<byte> dst)
    {
        int s = (sign) ? 1 : 0;
        u64ToLanes(u, out ulong l0, out ulong l1, out ulong l2);
        dst[0] = ascii_minus;
        int p = 24 - n;
        if (n > f)
        {
            int ip = n - f;
            int j = 0;
            while (j < ip)
            {
                storeLane(dst, s + j, laneWindow(l0, l1, l2, p + j));
                j += 8;
            }
            dst[s + ip] = ascii_dot;
            int at = s + ip + 1;
            j = 0;
            while (j < f)
            {
                storeLane(dst, at + j, laneWindow(l0, l1, l2, p + ip + j));
                j += 8;
            }
            return s + n + 1;
        }
        // "0." then f - n zeros, then the n digits: one prefix word, digits stored over its tail.
        storeLane(dst, s, LANE_ZERO_POINT_ZEROS);
        int at0 = s + 2 + (f - n);
        int k = 0;
        while (k < n)
        {
            storeLane(dst, at0 + k, laneWindow(l0, l1, l2, p + k));
            k += 8;
        }
        return s + 2 + f;
    }

    // ---- Short path: coefficient below 10^8, qExp from -6 to 0 ----
    //
    // Every style it is taken for writes these values in plain notation: the digits, with
    // a point inside them or after "0." and zeros. No branch depends on the value.
    // render8Lane gives all eight digits as ASCII digits, zeros on the left, the last in
    // the top byte. Two overlapping 8-byte stores write the result. The first, at o + s,
    // is the shown digits, contiguous: the lane shifted down past the digits not shown.
    // The second, at the point's place, is the point followed by the f digits after it
    // (the lane's top f bytes), and writes those digits again one byte to the right. With
    // f = 0 the point lands just past the result. The sign, at o[0], only moves where the
    // stores land. The bytes past the result are scratch inside the 64 bytes of room (the
    // furthest is o[16]). The masks on the shift counts change no value.
    //
    // This replaced exact-length stores (three single bytes and three 4-byte words of
    // head and tail, with scratch for results shorter than four): 4.2 -> 2.7 ns on the
    // short rows into bytes, 8.8 -> 7.8 ns as strings (M3 Pro).
    //
    // In C#: d128_formatInto stores into its destination. d128_format's string has no
    // room past its text, so it stores the same words, widened to UTF-16, into a local and
    // copies the text into the string.

    private const ulong SHORT_COEFF = 100000000UL; // 10^8

    // Plain output of c < 10^8 with f = -qExp (0..6) digits after the point, after a sign
    // of length s (0 or 1): the digits and point words, the point's place after the sign,
    // and the length without the sign.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint shortWords(uint f, ulong c, out ulong digits, out ulong point, out uint before)
    {
        ulong w = render8Lane(c);
        ulong c1 = c | 1;
        uint t = (uint)(64 - clz_int_64((long)c1)) * 1233 >> 12;
        uint n = t + ((c1 >= (ulong)PrimitiveTables.pow10_128_dw0((int)t)) ? 1u : 0u); // digits, 1 for zero
        // Digits shown: the significant ones, and zeros up to the units place when the
        // point is to the left of them (0.05, 0.00).
        uint shown = (n > f + 1) ? n : f + 1;
        uint dot = (f + 7) >> 3; // points in the output: 1 if f is not zero

        // Digits: the shown ones, contiguous, from the bottom byte. Point: the point, then
        // the f digits after it (the lane's top f bytes), stored over the digits from the
        // point's place on. With f = 0 the point lands just past the result.
        digits = w >> (int)((8 * (8 - shown)) & 63);
        point = ((w >> (int)((8 * (8 - f)) & 63)) << 8) | (ulong)ascii_dot;
        before = shown - f;
        return shown + dot;
    }

    // The short path into d128_formatInto's destination `o` (64 bytes of room): returns
    // the length.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int toShortBytes(uint s, uint f, ulong c, ref byte o)
    {
        uint total = shortWords(f, c, out ulong digits, out ulong point, out uint before);
        o = ascii_minus; // overwritten by the first digit unless the sign is set
        storeEightBytes(ref Unsafe.Add(ref o, (nint)s), digits);
        storeEightBytes(ref Unsafe.Add(ref o, (nint)(s + before)), point);
        return (int)(s + total);
    }

    // The short path as a string: its stores, widened to UTF-16, into a local, then the
    // text copied into the string.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static string toShortString(uint s, uint f, ulong c)
    {
        uint total = shortWords(f, c, out ulong digits, out ulong point, out uint before);
        Unsafe.SkipInit(out StringScratch text);
        ref char o = ref text.c;
        o = (char)ascii_minus; // overwritten by the first digit unless the sign is set
        storeEightChars(ref Unsafe.Add(ref o, (nint)s), digits);
        storeEightChars(ref Unsafe.Add(ref o, (nint)(s + before)), point);
        return new string(MemoryMarshal.CreateReadOnlySpan(ref o, (int)(s + total)));
    }

    // ---- Two-lane integer path: coefficient from 10^8 to below 10^16, qExp 0 ----
    //
    // Every style the entries take it for writes these integers in plain notation. The
    // coefficient splits into hi = c / 10^8 (1 to 8 digits, by multiply-high) and lo, its
    // last eight digits; render8Lane gives each as one lane of eight ASCII digits. The hi
    // lane, shifted down past its leading zeros, is stored at o + s; the lo lane, always
    // eight digits, is stored right after hi's digits, over the zero bytes the first store
    // left past them. Two 8-byte stores; no branch depends on the value. The bytes written
    // stay inside the 64 bytes of room: the last is at most o[16].
    //
    // In C#: d128_formatInto stores into its destination. d128_format's string has no
    // room past its text, so it stores the same lanes, widened to UTF-16, into a local and
    // copies the text into the string.

    private const ulong TWO_LANE_COEFF = LANE_1E8 * LANE_1E8; // 10^16

    // The lanes of 10^8 <= c < 10^16: hi's lane shifted down past its leading zeros, and
    // lo's; returns hi's digit count, 1 to 8.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static uint twoLanes(ulong c, out ulong hiLane, out ulong loLane)
    {
        ulong hi = (ulong)umulHi_64_64x64((long)c, M_U64_DIV_1E8_LANE) >> 26;
        ulong lo = c - hi * LANE_1E8;
        uint t = (uint)(64 - clz_int_64((long)hi)) * 1233 >> 12;
        uint nh = t + ((hi >= (ulong)PrimitiveTables.pow10_128_dw0((int)t)) ? 1u : 0u); // hi's digits
        hiLane = render8Lane(hi) >> (int)((8 * (8 - nh)) & 63);
        loLane = render8Lane(lo);
        return nh;
    }

    // Integer output of 10^8 <= c < 10^16 after a sign of length s (0 or 1), into
    // d128_formatInto's destination `o` (64 bytes of room): returns the length.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int toTwoLaneIntegerBytes(uint s, ulong c, ref byte o)
    {
        uint nh = twoLanes(c, out ulong hiLane, out ulong loLane);
        o = ascii_minus; // overwritten by the first digit unless the sign is set
        storeEightBytes(ref Unsafe.Add(ref o, (nint)s), hiLane);
        storeEightBytes(ref Unsafe.Add(ref o, (nint)(s + nh)), loLane);
        return (int)(s + nh + 8);
    }

    // The two-lane path as a string: its stores, widened to UTF-16, into a local, then the
    // text copied into the string.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static string toTwoLaneIntegerString(uint s, ulong c)
    {
        uint nh = twoLanes(c, out ulong hiLane, out ulong loLane);
        Unsafe.SkipInit(out StringScratch text);
        ref char o = ref text.c;
        o = (char)ascii_minus; // overwritten by the first digit unless the sign is set
        storeEightChars(ref Unsafe.Add(ref o, (nint)s), hiLane);
        storeEightChars(ref Unsafe.Add(ref o, (nint)(s + nh)), loLane);
        return new string(MemoryMarshal.CreateReadOnlySpan(ref o, (int)(s + nh + 8)));
    }

    // d128_format's text before it is copied into the string: the stores reach index 16
    // at most.
    [InlineArray(24)]
    private struct StringScratch
    {
        public char c;
    }

    // ---- The paths past the short one, into bytes (d128_formatInto) ----
    //
    // Each writer renders ASCII bytes at ascii[0 ..] (64 bytes of room) and returns the
    // length.
    //
    // In C#: the string writers below compute the length first and render UTF-16
    // characters into the string; these render into d128_formatInto's destination,
    // without a string.

    // Renders x in formatStyle at ascii[0 ..]; returns the length.
    private static int d128ToBytes(d128 x, int formatStyle, ref byte ascii)
    {
        // A minus sign is always written at index 0; routines overwrite it for
        // non-negative values.
        ascii = ascii_minus;
        if (d128.d128_isFIN(x))
        {
            return toFiniteBytes(d128.d128_signFlag(x), d128.d128_qExp(x), d128.d128_u128(x), formatStyle, ref ascii);
        }
        if (formatStyle == FORMAT_INTEL_LIBBID)
        {
            return toIntelLibbidNonFiniteBytes(x, ref ascii);
        }
        return toNonFiniteBytes(x, ref ascii);
    }

    // Copies the characters of the literal s into ascii; returns its length.
    private static int copyLiteral(ref byte ascii, string s)
    {
        int n = 0;
        while (n < s.Length)
        {
            Unsafe.Add(ref ascii, n) = (byte)s[n];
            n += 1;
        }
        return n;
    }

    private static int toNonFiniteBytes(d128 x, ref byte ascii)
    {
        int signBit = d128.d128_signBit(x);
        if (d128.d128_isINF(x))
        {
            return copyLiteral(ref ascii, specialValueStrings[signBit]);
        }
        int snanBit = !d128.d128_isNotSNAN(x) ? 1 : 0;
        int nanIndex = 2 + (snanBit << 1);
        string nanStr = specialValueStrings[nanIndex + signBit];
        U128 nanPayload = d128.d128_nanPayload(x);
        if (isZero_bool_128(nanPayload.dw0, nanPayload.dw1))
        {
            return copyLiteral(ref ascii, nanStr);
        }

        int nanPrefLen = (snanBit == 1) ? 4 : 3;
        int prefLen = signBit + nanPrefLen;
        int digitLen = digitLen_int_128(nanPayload.dw0, nanPayload.dw1);
        int totalLen = prefLen + digitLen;

        if (signBit == 1)
        {
            ascii = ascii_minus;
        }
        int i = signBit;
        if (snanBit == 1)
        {
            Unsafe.Add(ref ascii, i) = ascii_s;
            i += 1;
        }
        Unsafe.Add(ref ascii, i) = ascii_N;
        i += 1;
        Unsafe.Add(ref ascii, i) = ascii_a;
        i += 1;
        Unsafe.Add(ref ascii, i) = ascii_N;
        i += 1;
        u128ToASCII(digitLen, nanPayload, ref ascii, i);
        return totalLen;
    }

    private static int toFiniteBytes(bool sign, int qExp, U128 u128, int formatStyle, ref byte ascii)
    {
        int digitLen = digitLen_int_128(u128.dw0, u128.dw1);
        int eExp = qExp + ((digitLen == 0) ? 0 : digitLen - 1);
        if (formatStyle == FORMAT_COEFFICIENT_QEXP)
        {
            return toCoefficientQExpBytes(sign, qExp, u128, digitLen, ref ascii);
        }
        if (formatStyle == FORMAT_INTEL_LIBBID)
        {
            return toIntelLibbidBytes(sign, qExp, u128, digitLen, ref ascii);
        }
        if (formatStyle != FORMAT_EXPONENTIAL)
        {
            if (qExp == 0)
            {
                return toIntegerBytes(sign, u128, ref ascii);
            }
            if (qExp < 0 && eExp >= minPlainExponent)
            {
                return toDecimalPointBytes(sign, qExp, u128, digitLen, ref ascii);
            }
            if (formatStyle == FORMAT_ENGINEERING)
            {
                return toEngineeringBytes(sign, eExp, u128, digitLen, ref ascii);
            }
        }
        return toExponentialBytes(sign, eExp, u128, digitLen, ref ascii);
    }

    private static int toIntegerBytes(bool sign, U128 u128, ref byte ascii)
    {
        long signBit = ((sign) ? 1L : 0L);
        if (cmp_int_128x128(u128.dw0, u128.dw1, smallIntegerMaxx, 0) < 0)
        {
            long raw = (signBit << smallIntegerMaxxPow2) + u128.dw0;
            int i = (int)(raw & smallIntegerBCE);
            return copyLiteral(ref ascii, smallIntegerStrings[i]);
        }
        int digitLen = digitLen_int_128(u128.dw0, u128.dw1);
        int signLen = (int)signBit;
        if (sign)
        {
            ascii = ascii_minus;
        }
        u128ToASCII(digitLen, u128, ref ascii, signLen);
        return signLen + digitLen;
    }

    private static int toDecimalPointBytes(bool sign, int qExp, U128 u128, int digitLen, ref byte ascii)
    {
        int digitsRightOfDecimal = -qExp;
        int leadingZeroCount = Math.Max(1 + digitsRightOfDecimal - digitLen, 0);
        int signLen = sign ? 1 : 0;
        int totalLen = signLen + leadingZeroCount + 1 + digitLen;
        if (sign)
        {
            ascii = ascii_minus;
        }

        if (leadingZeroCount > 0)
        {
            Unsafe.Add(ref ascii, signLen) = ascii_0;
            Unsafe.Add(ref ascii, signLen + 1) = ascii_dot;
            int idx = signLen + 2;
            while (idx < signLen + leadingZeroCount + 1)
            {
                Unsafe.Add(ref ascii, idx) = ascii_0;
                idx += 1;
            }
            u128ToASCII(digitLen, u128, ref ascii, signLen + leadingZeroCount + 1);
            return totalLen;
        }

        u128ToASCII(digitLen, u128, ref ascii, signLen);
        int iDot = totalLen - digitsRightOfDecimal - 1;
        int i = totalLen - 1;
        while (i > iDot)
        {
            Unsafe.Add(ref ascii, i) = Unsafe.Add(ref ascii, i - 1);
            i -= 1;
        }
        Unsafe.Add(ref ascii, iDot) = ascii_dot;
        return totalLen;
    }

    // Writes the n digits (1 to 4) of an exponent magnitude e < 10^4 to p[0 .. n - 1]: one
    // QUAD_TAB entry, its leading zeros shifted out, in one 4-byte store. The store's last
    // 4 - n bytes land past the digits; every caller writes the exponent last, at the end
    // of the text, inside the 64 bytes of room, so they are never read.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void putExponentDigitBytes(ref byte p, int e, int n)
    {
        verify("", e >= 0 && e < 10000 && n >= 1 && n <= 4);
        storeFourBytes(ref p, quadTab((ulong)e) >> (8 * (4 - n)));
    }

    private static int toExponentialBytes(bool sign, int eExp, U128 u128, int digitLen, ref byte ascii)
    {
        int eExpMask = eExp >> 31;
        int eExpAbs = (eExp ^ eExpMask) - eExpMask;
        int signLen = sign ? 1 : 0;
        int decimalPointLen = (digitLen > 1) ? 1 : 0;
        int printedDigitLen = Math.Max(digitLen, 1);
        byte expSignByte = (eExp < 0) ? ascii_minus : ascii_plus;
        int expDigitLen = Math.Max(digitLen_int_32(eExpAbs), 1);
        int totalLen = signLen + decimalPointLen + printedDigitLen + 1 + 1 + expDigitLen;
        if (sign)
        {
            ascii = ascii_minus;
        }
        u128ToASCII(printedDigitLen, u128, ref ascii, signLen + decimalPointLen);
        if (decimalPointLen > 0)
        {
            Unsafe.Add(ref ascii, signLen) = Unsafe.Add(ref ascii, signLen + 1);
            Unsafe.Add(ref ascii, signLen + 1) = ascii_dot;
        }
        int iE = signLen + decimalPointLen + printedDigitLen;
        Unsafe.Add(ref ascii, iE) = ascii_E;
        Unsafe.Add(ref ascii, iE + 1) = expSignByte;
        putExponentDigitBytes(ref Unsafe.Add(ref ascii, totalLen - expDigitLen), eExpAbs, expDigitLen);
        return totalLen;
    }

    private static int toEngineeringBytes(bool sign, int eExp, U128 u128, int digitLen, ref byte ascii)
    {
        int signLen = sign ? 1 : 0;
        bool isZero = digitLen == 0;
        int zerExpAdjustment = 0;
        int fnzExpAdjustment = 0;
        if (isZero)
        {
            zerExpAdjustment = (3 - ((eExp % 3) + 3) % 3) % 3;
        }
        else
        {
            fnzExpAdjustment = ((eExp >= 0) ? eExp : ((eExp % 3) + 3)) % 3;
        }
        int adjustedExp = eExp + zerExpAdjustment - fnzExpAdjustment;
        int adjustedExpMask = adjustedExp >> 31;
        int adjustedExpAbs = (adjustedExp ^ adjustedExpMask) - adjustedExpMask;
        byte expSign = (adjustedExp < 0) ? ascii_minus : ascii_plus;
        int expDigitLen = Math.Max(digitLen_int_32(adjustedExpAbs), 1);

        int i;
        if (isZero)
        {
            i = signLen + 1 + ((zerExpAdjustment == 0) ? 0 : 1 + zerExpAdjustment);
        }
        else
        {
            int leftOfRadixPointCount = 1 + fnzExpAdjustment;
            int decimalPointLen = (digitLen > leftOfRadixPointCount) ? 1 : 0;
            int expAlignZeroCount = Math.Min(Math.Max(0, 1 + fnzExpAdjustment - digitLen), 2);
            i = signLen + decimalPointLen + digitLen + expAlignZeroCount;
        }

        int totalLen = i + ((adjustedExp == 0) ? 0 : 1 + 1 + expDigitLen);

        if (sign)
        {
            ascii = ascii_minus;
        }
        if (isZero)
        {
            Unsafe.Add(ref ascii, signLen) = ascii_0;
            if (zerExpAdjustment > 0)
            {
                Unsafe.Add(ref ascii, signLen + 1) = ascii_dot;
                Unsafe.Add(ref ascii, signLen + 2) = ascii_0;
                if (zerExpAdjustment > 1)
                {
                    Unsafe.Add(ref ascii, signLen + 3) = ascii_0;
                }
            }
        }
        else
        {
            int leftOfRadixPointCount = 1 + fnzExpAdjustment;
            int decimalPointLen = (digitLen > leftOfRadixPointCount) ? 1 : 0;
            int expAlignZeroCount = Math.Min(Math.Max(0, 1 + fnzExpAdjustment - digitLen), 2);

            u128ToASCII(digitLen, u128, ref ascii, signLen + decimalPointLen);

            if (expAlignZeroCount >= 1)
            {
                int startZeroIdx = signLen + decimalPointLen + digitLen;
                if (expAlignZeroCount > 1)
                {
                    Unsafe.Add(ref ascii, startZeroIdx) = ascii_0;
                    Unsafe.Add(ref ascii, startZeroIdx + 1) = ascii_0;
                }
                else
                {
                    Unsafe.Add(ref ascii, startZeroIdx) = ascii_0;
                }
            }
            else if (digitLen > leftOfRadixPointCount)
            {
                int j = 0;
                while (j < leftOfRadixPointCount)
                {
                    Unsafe.Add(ref ascii, signLen + j) = Unsafe.Add(ref ascii, signLen + j + 1);
                    j += 1;
                }
                Unsafe.Add(ref ascii, signLen + leftOfRadixPointCount) = ascii_dot;
            }
        }

        if (adjustedExp != 0)
        {
            Unsafe.Add(ref ascii, i) = ascii_E;
            Unsafe.Add(ref ascii, i + 1) = expSign;
            putExponentDigitBytes(ref Unsafe.Add(ref ascii, i + 2), adjustedExpAbs, expDigitLen);
        }
        return totalLen;
    }

    private static int toCoefficientQExpBytes(bool sign, int qExp, U128 u128, int digitLen, ref byte ascii)
    {
        int signLen = sign ? 1 : 0;
        int qExpAbs = (qExp < 0) ? -qExp : qExp;
        int printedDigitLen = Math.Max(digitLen, 1);
        byte expSignByte = (qExp < 0) ? ascii_minus : ascii_plus;
        int expDigitLen = Math.Max(digitLen_int_32(qExpAbs), 1);
        int totalLen = signLen + printedDigitLen + 1 + 1 + expDigitLen;
        if (sign)
        {
            ascii = ascii_minus;
        }
        int i = signLen;
        u128ToASCII(printedDigitLen, u128, ref ascii, signLen);
        i += printedDigitLen;
        Unsafe.Add(ref ascii, i) = ascii_E;
        i += 1;
        Unsafe.Add(ref ascii, i) = expSignByte;
        i += 1;
        putExponentDigitBytes(ref Unsafe.Add(ref ascii, i), qExpAbs, expDigitLen);
        i += expDigitLen;
        verify("", i == totalLen);
        return totalLen;
    }

    // FORMAT_INTEL_LIBBID, the text of Intel libbid's bid128_to_string: the coefficient and
    // qExp form with a sign always, + or -.
    private static int toIntelLibbidBytes(bool sign, int qExp, U128 u128, int digitLen, ref byte ascii)
    {
        ascii = (sign) ? ascii_minus : ascii_plus;
        return 1 + toCoefficientQExpBytes(false, qExp, u128, digitLen, ref Unsafe.Add(ref ascii, 1));
    }

    // FORMAT_INTEL_LIBBID's infinities and NaNs: +Inf, -Inf, +NaN, -NaN, +SNaN, -SNaN. A NaN's
    // payload is not shown, as bid128_to_string does not show it.
    private static int toIntelLibbidNonFiniteBytes(d128 x, ref byte ascii)
    {
        int signBit = d128.d128_signBit(x);
        int index = (d128.d128_isINF(x)) ? 0 : ((d128.d128_isNotSNAN(x)) ? 2 : 4);
        return copyLiteral(ref ascii, intelLibbidSpecialStrings[index + signBit]);
    }

    // ---- The paths past the short one, into strings ----

    public static string d128ToString(d128 x, int formatStyle)
    {
        if (d128.d128_isFIN(x))
        {
            return toFiniteString(d128.d128_signFlag(x), d128.d128_qExp(x), d128.d128_u128(x), formatStyle);
        }
        if (formatStyle == FORMAT_INTEL_LIBBID)
        {
            return toIntelLibbidNonFinite(x);
        }
        return toNonFiniteString(x);
    }

    // [Inf+, Inf-, NaN+, NaN-, sNaN+, sNaN-]
    private static readonly string[] specialValueStrings = new string[] {
        "Infinity", "-Infinity", "NaN", "-NaN", "sNaN", "-sNaN"
    };

    // FORMAT_INTEL_LIBBID's non-finite values: a sign always, and no payload.
    private static readonly string[] intelLibbidSpecialStrings = new string[] {
        "+Inf", "-Inf", "+NaN", "-NaN", "+SNaN", "-SNaN"
    };

    private static string toNonFiniteString(d128 x)
    {
        int signBit = d128.d128_signBit(x);
        if (d128.d128_isINF(x))
        {
            return specialValueStrings[signBit];
        }
        int snanBit = !d128.d128_isNotSNAN(x) ? 1 : 0;
        int nanIndex = 2 + (snanBit << 1);
        string nanStr = specialValueStrings[nanIndex + signBit];
        U128 nanPayload = d128.d128_nanPayload(x);
        if (isZero_bool_128(nanPayload.dw0, nanPayload.dw1))
        {
            return nanStr;
        }

        int nanPrefLen = (snanBit == 1) ? 4 : 3;
        int prefLen = signBit + nanPrefLen;
        int digitLen = digitLen_int_128(nanPayload.dw0, nanPayload.dw1);
        int totalLen = prefLen + digitLen;

        return string.Create(totalLen, (signBit, snanBit, digitLen, nanPayload), (ascii, state) =>
        {
            if (state.signBit == 1)
            {
                writeByte(ascii, 0, ascii_minus);
            }
            int i = state.signBit;
            if (state.snanBit == 1)
            {
                writeByte(ascii, i, ascii_s);
                i += 1;
            }
            writeByte(ascii, i, ascii_N);
            i += 1;
            writeByte(ascii, i, ascii_a);
            i += 1;
            writeByte(ascii, i, ascii_N);
            i += 1;
            u128ToASCII(state.digitLen, state.nanPayload, ref MemoryMarshal.GetReference(ascii), i);
        });
    }

    private static string toFiniteString(bool sign, int qExp, U128 u128, int formatStyle)
    {
        int digitLen = digitLen_int_128(u128.dw0, u128.dw1);
        int eExp = qExp + ((digitLen == 0) ? 0 : digitLen - 1);
        if (formatStyle == FORMAT_COEFFICIENT_QEXP)
        {
            return toCoefficientQExpString(sign, qExp, u128, digitLen);
        }
        if (formatStyle == FORMAT_INTEL_LIBBID)
        {
            return toIntelLibbidString(sign, qExp, u128, digitLen);
        }
        if (formatStyle != FORMAT_EXPONENTIAL)
        {
            if (qExp == 0)
            {
                return toIntegerString(sign, u128);
            }
            if (qExp < 0 && eExp >= minPlainExponent)
            {
                return toDecimalPointString(sign, qExp, u128, digitLen);
            }
            if (formatStyle == FORMAT_ENGINEERING)
            {
                return toEngineeringString(sign, eExp, u128, digitLen);
            }
        }
        return toExponentialString(sign, eExp, u128, digitLen);
    }

    private const int minPlainExponent = -6;

    private static readonly string[] smallIntegerStrings = new string[] {
        "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15",
        "-0", "-1", "-2", "-3", "-4", "-5", "-6", "-7", "-8", "-9", "-10", "-11", "-12", "-13", "-14", "-15"
    };

    private const int smallIntegerMaxxPow2 = 4;
    private const long smallIntegerMaxx = 1L << smallIntegerMaxxPow2;
    private const int smallIntegerBCE = (1 << (smallIntegerMaxxPow2 + 1)) - 1;

    private static string toIntegerString(bool sign, U128 u128)
    {
        long signBit = ((sign) ? 1L : 0L);
        if (cmp_int_128x128(u128.dw0, u128.dw1, smallIntegerMaxx, 0) < 0)
        {
            long raw = (signBit << smallIntegerMaxxPow2) + u128.dw0;
            int i = (int)(raw & smallIntegerBCE);
            return smallIntegerStrings[i];
        }
        int digitLen = digitLen_int_128(u128.dw0, u128.dw1);
        int signLen = (int)signBit;
        int totalLen = signLen + digitLen;

        return string.Create(totalLen, (sign, signLen, digitLen, u128), (ascii, state) =>
        {
            if (state.sign)
            {
                writeByte(ascii, 0, ascii_minus);
            }
            u128ToASCII(state.digitLen, state.u128, ref MemoryMarshal.GetReference(ascii), state.signLen);
        });
    }

    private static string toDecimalPointString(bool sign, int qExp, U128 u128, int digitLen)
    {
        int digitsRightOfDecimal = -qExp;
        int leadingZeroCount = Math.Max(1 + digitsRightOfDecimal - digitLen, 0);
        int signLen = sign ? 1 : 0;
        int totalLen = signLen + leadingZeroCount + 1 + digitLen;

        return string.Create(totalLen, (sign, signLen, leadingZeroCount, digitsRightOfDecimal, digitLen, u128), (ascii, state) =>
        {
            if (state.sign)
            {
                writeByte(ascii, 0, ascii_minus);
            }
            if (state.leadingZeroCount > 0)
            {
                writeByte(ascii, state.signLen, ascii_0);
                writeByte(ascii, state.signLen + 1, ascii_dot);
                int idx = state.signLen + 2;
                while (idx < state.signLen + state.leadingZeroCount + 1)
                {
                    writeByte(ascii, idx, ascii_0);
                    idx += 1;
                }
                u128ToASCII(state.digitLen, state.u128, ref MemoryMarshal.GetReference(ascii), state.signLen + state.leadingZeroCount + 1);
                return;
            }

            // leadingZeroCount == 0
            u128ToASCII(state.digitLen, state.u128, ref MemoryMarshal.GetReference(ascii), state.signLen);
            int iDot = ascii.Length - state.digitsRightOfDecimal - 1;
            int i = ascii.Length - 1;
            while (i > iDot)
            {
                writeByte(ascii, i, readByte(ascii, i - 1));
                i -= 1;
            }
            writeByte(ascii, iDot, ascii_dot);
        });
    }

    // Writes the digits of an exponent magnitude e < 10^4 at the end of ascii: one QUAD_TAB
    // entry in one 4-character store.
    //
    // In C#: a string has no room past its end, so the entry is stored whole, its leading
    // zeros included, in the last four characters, and is written first; the characters
    // written after it (the E, the exponent sign, the digits before them) replace those
    // zeros. Every string with an exponent has at least four characters (1E+1).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void putExponentDigits(Span<char> ascii, int e)
    {
        verify("", e >= 0 && e < 10000 && ascii.Length >= 4);
        storeFourChars(ref Unsafe.Add(ref MemoryMarshal.GetReference(ascii), ascii.Length - 4), quadTab((ulong)e));
    }

    private static string toExponentialString(bool sign, int eExp, U128 u128, int digitLen)
    {
        int eExpMask = eExp >> 31;
        int eExpAbs = (eExp ^ eExpMask) - eExpMask;
        int signLen = sign ? 1 : 0;
        int decimalPointLen = (digitLen > 1) ? 1 : 0;
        int printedDigitLen = Math.Max(digitLen, 1);
        byte expSignByte = (eExp < 0) ? ascii_minus : ascii_plus;
        int expDigitLen = Math.Max(digitLen_int_32(eExpAbs), 1);
        int totalLen = signLen + decimalPointLen + printedDigitLen + 1 + 1 + expDigitLen;

        return string.Create(totalLen, (sign, signLen, decimalPointLen, printedDigitLen, u128, expSignByte, eExpAbs), (ascii, state) =>
        {
            putExponentDigits(ascii, state.eExpAbs);
            if (state.sign)
            {
                writeByte(ascii, 0, ascii_minus);
            }
            u128ToASCII(state.printedDigitLen, state.u128, ref MemoryMarshal.GetReference(ascii), state.signLen + state.decimalPointLen);
            if (state.decimalPointLen > 0)
            {
                writeByte(ascii, state.signLen, readByte(ascii, state.signLen + 1));
                writeByte(ascii, state.signLen + 1, ascii_dot);
            }
            int iE = state.signLen + state.decimalPointLen + state.printedDigitLen;
            writeByte(ascii, iE, ascii_E);
            writeByte(ascii, iE + 1, state.expSignByte);
        });
    }

    private static string toEngineeringString(bool sign, int eExp, U128 u128, int digitLen)
    {
        int signLen = sign ? 1 : 0;
        bool isZero = digitLen == 0;
        int zerExpAdjustment = 0;
        int fnzExpAdjustment = 0;
        if (isZero)
        {
            zerExpAdjustment = (3 - ((eExp % 3) + 3) % 3) % 3;
        }
        else
        {
            if (eExp >= 0)
            {
                fnzExpAdjustment = eExp % 3;
            }
            else
            {
                fnzExpAdjustment = ((eExp % 3) + 3) % 3;
            }
        }
        int adjustedExp = eExp + zerExpAdjustment - fnzExpAdjustment;

        long adjustedExpMask = (long)adjustedExp >> 63;
        long adjustedExpAbs = ((long)adjustedExp ^ adjustedExpMask) - adjustedExpMask;
        byte expSign = (adjustedExp < 0) ? ascii_minus : ascii_plus;
        int expDigitLen = Math.Max(digitLen_int_32((int)adjustedExpAbs), 1);

        int i;
        if (isZero)
        {
            i = signLen + 1 + ((zerExpAdjustment == 0) ? 0 : 1 + zerExpAdjustment);
        }
        else
        {
            int expAlignZeroCount = Math.Min(Math.Max(0, 1 + fnzExpAdjustment - digitLen), 2);
            int leftOfRadixPointCount = 1 + fnzExpAdjustment;
            int decimalPointLen = (digitLen > leftOfRadixPointCount) ? 1 : 0;
            i = signLen + decimalPointLen + digitLen + expAlignZeroCount;
        }

        int totalLen = i + ((adjustedExp == 0) ? 0 : 1 + 1 + expDigitLen);

        return string.Create(totalLen, (sign, signLen, isZero, zerExpAdjustment, fnzExpAdjustment, adjustedExp, adjustedExpAbs, expSign, u128, digitLen, i), (ascii, state) =>
        {
            if (state.adjustedExp != 0)
            {
                putExponentDigits(ascii, (int)state.adjustedExpAbs);
            }
            if (state.sign)
            {
                writeByte(ascii, 0, ascii_minus);
            }
            if (state.isZero)
            {
                writeByte(ascii, state.signLen, ascii_0);
                if (state.zerExpAdjustment > 0)
                {
                    writeByte(ascii, state.signLen + 1, ascii_dot);
                    writeByte(ascii, state.signLen + 2, ascii_0);
                    if (state.zerExpAdjustment > 1)
                    {
                        writeByte(ascii, state.signLen + 3, ascii_0);
                    }
                }
            }
            else
            {
                int expAlignZeroCount = Math.Min(Math.Max(0, 1 + state.fnzExpAdjustment - state.digitLen), 2);
                int leftOfRadixPointCount = 1 + state.fnzExpAdjustment;
                int decimalPointLen = (state.digitLen > leftOfRadixPointCount) ? 1 : 0;
                u128ToASCII(state.digitLen, state.u128, ref MemoryMarshal.GetReference(ascii), state.signLen + decimalPointLen);

                if (expAlignZeroCount >= 1)
                {
                    int startZeroIdx = state.signLen + decimalPointLen + state.digitLen;
                    if (expAlignZeroCount > 1)
                    {
                        writeByte(ascii, startZeroIdx, ascii_0);
                        writeByte(ascii, startZeroIdx + 1, ascii_0);
                    }
                    else
                    {
                        writeByte(ascii, startZeroIdx, ascii_0);
                    }
                }
                else if (state.digitLen > leftOfRadixPointCount)
                {
                    int j = 0;
                    while (j < leftOfRadixPointCount)
                    {
                        writeByte(ascii, state.signLen + j, readByte(ascii, state.signLen + j + 1));
                        j += 1;
                    }
                    writeByte(ascii, state.signLen + leftOfRadixPointCount, ascii_dot);
                }
            }

            if (state.adjustedExp != 0)
            {
                writeByte(ascii, state.i, ascii_E);
                writeByte(ascii, state.i + 1, state.expSign);
            }
        });
    }

    private static string toCoefficientQExpString(bool sign, int qExp, U128 u128, int digitLen)
    {
        int signLen = sign ? 1 : 0;
        int qExpAbs = Math.Abs(qExp);
        int printedDigitLen = Math.Max(digitLen, 1);
        byte expSignByte = (qExp < 0) ? ascii_minus : ascii_plus;
        int expDigitLen = Math.Max(digitLen_int_32(qExpAbs), 1);
        int totalLen = signLen + printedDigitLen + 1 + 1 + expDigitLen;

        return string.Create(totalLen, (sign, signLen, qExpAbs, printedDigitLen, expSignByte, u128), (ascii, state) =>
        {
            putExponentDigits(ascii, state.qExpAbs);
            if (state.sign)
            {
                writeByte(ascii, 0, ascii_minus);
            }
            u128ToASCII(state.printedDigitLen, state.u128, ref MemoryMarshal.GetReference(ascii), state.signLen);
            int idx = state.signLen + state.printedDigitLen;
            writeByte(ascii, idx, ascii_E);
            writeByte(ascii, idx + 1, state.expSignByte);
        });
    }

    // FORMAT_INTEL_LIBBID, the text of Intel libbid's bid128_to_string: the coefficient and
    // qExp form with a sign always, + or -.
    private static string toIntelLibbidString(bool sign, int qExp, U128 u128, int digitLen)
    {
        string signText = (sign) ? "-" : "+";
        return signText + toCoefficientQExpString(false, qExp, u128, digitLen);
    }

    // FORMAT_INTEL_LIBBID's infinities and NaNs: +Inf, -Inf, +NaN, -NaN, +SNaN, -SNaN. A NaN's
    // payload is not shown, as bid128_to_string does not show it.
    private static string toIntelLibbidNonFinite(d128 x)
    {
        int signBit = d128.d128_signBit(x);
        int index = (d128.d128_isINF(x)) ? 0 : ((d128.d128_isNotSNAN(x)) ? 2 : 4);
        return intelLibbidSpecialStrings[index + signBit];
    }
}
