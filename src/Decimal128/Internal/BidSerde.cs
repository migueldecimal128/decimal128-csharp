// BID (Binary Integer Decimal) encode/decode for decimal128 (IEEE 754-2019
// §3.5.2). The coefficient is a plain binary integer in the trailing significand
// T, with the top 3 coefficient bits in the G combination field (no declets).
//
// 128-bit layout: bit 127 sign; bits 126..110 the 17-bit G field; bits 109..0
// the 110-bit trailing significand T.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Sign;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.PrimitiveTables;

namespace Decimal128.Internal;

internal static class BidSerde
{
    private const int qtinyNeg6176 = -6176;
    private const int qmax6111 = 6111;

    private const long coeffMaxHi = 0x0001_ED09_BEAD_87C0L; // 10^34 - 1, hi half
    private const long coeffMaxLo = 0x378D_8E63_FFFF_FFFFL; // 10^34 - 1, lo half
    private const long payloadMaxHi = 0x0000_314D_C644_8D93L; // 10^33 - 1, hi half
    private const long payloadMaxLo = 0x38C1_5B09_FFFF_FFFFL; // 10^33 - 1, lo half

    private const long coeff64Max = 9_999_999_999_999_999L; // 10^16 - 1, decimal64 coeff max (one word)
    private const long payload64Max = 999_999_999_999_999L; // 10^15 - 1, decimal64 NaN payload max

    // bid128Encode encodes a d128 into its 128-bit BID representation.
    public static U128 bid128Encode(d128 d)
    {
        U128 coeff;
        if (d128.d128_isFIN(d))
        {
            coeff = d128.d128_u128(d);
        }
        else if (d128.d128_isNAN(d))
        {
            coeff = d128.d128_nanPayload(d);
        }
        else
        {
            verify("", d128.d128_isINF(d));
            coeff = new U128(0);
        }

        long coeffHi64 = coeff.dw1;
        int mostSigBits3 = (int)ushr_64_64(coeffHi64, 110 - 64) & 0x07;

        long signCombo = encodeSignAndGCombinationFieldBid128(d, mostSigBits3);

        long significandHi46 = coeffHi64 & ((1L << (110 - 64)) - 1L);
        long bidHi = signCombo | significandHi46;
        long bidLo = coeff.dw0;
        return U128.fromLoHi_128_64x64(bidLo, bidHi);
    }

    private static long encodeSignAndGCombinationFieldBid128(d128 d, int mostSigBits3)
    {
        long signBitLong = (long)d128.d128_signBit(d) << 63;
        int gCombinationField;

        if (d128.d128_isFIN(d))
        {
            int qExp = d128.d128_qExp(d);
            verify("", qExp >= qtinyNeg6176 && qExp <= qmax6111);
            int biasedQExp = qExp - qtinyNeg6176;
            verify("", (biasedQExp & 0x3000) != 0x3000);
            gCombinationField = (biasedQExp << 3) | mostSigBits3;
        }
        else if (d128.d128_isINF(d))
        {
            gCombinationField = 0b11110 << 12;
        }
        else
        {
            verify("", d128.d128_isNAN(d));
            if (d128.d128_isSNAN(d))
            {
                gCombinationField = 0b111111 << 11;
            }
            else
            {
                gCombinationField = 0b111110 << 11;
            }
        }
        return signBitLong | ((long)gCombinationField << 46);
    }

    // bid128Decode decodes a d128 from its 128-bit BID encoding.
    public static d128 bid128Decode(long bidHi, long bidLo)
    {
        const int bias = 6176;
        const int w5 = 17; // combination field width
        const int t = 110; // trailing significand width

        bool sign = ushr_64_64(bidHi, 63) != 0;
        int combination = (int)ushr_64_64(bidHi, t - 64) & 0x1FFFF;
        long coeffTHi = bidHi & ((1L << (t - 64)) - 1L);

        int top2 = combination >> (w5 - 2);
        int top4 = combination >> (w5 - 4);
        int top5 = combination >> (w5 - 5);

        long coeffHiPrefix;
        int qExp;

        if (top2 != 0b11)
        {
            // Case A: biased exponent in top 14 bits, coeff prefix in low 3 bits.
            int biasedExponentE = combination >> 3;
            qExp = biasedExponentE - bias;
            coeffHiPrefix = (long)(combination & 0x07);
        }
        else if (top4 != 0b1111)
        {
            // Case B: biased exponent in middle 14 bits, coeff prefix = 8 + low bit.
            int biasedExponentE = (combination >> 1) & ((1 << 14) - 1);
            qExp = biasedExponentE - bias;
            coeffHiPrefix = 8L + (long)(combination & 1);
        }
        else if (top5 == 0b11110)
        {
            return d128.d128_infinity(sign);
        }
        else
        {
            verify("", top5 == 0b11111);
            bool isSignaling = ((combination >> (w5 - 6)) & 1) != 0;
            long payloadCanonLo, payloadCanonHi;
            if (ucmp_int_64x64(coeffTHi, payloadMaxHi) > 0 ||
                (coeffTHi == payloadMaxHi && ucmp_int_64x64(bidLo, payloadMaxLo) > 0))
            {
                payloadCanonLo = 0;
                payloadCanonHi = 0;
            }
            else
            {
                payloadCanonLo = bidLo;
                payloadCanonHi = coeffTHi;
            }
            return d128.d128_nan_64x64(sign, isSignaling, payloadCanonLo, payloadCanonHi);
        }

        // Finite: assemble the 113-bit coefficient from the prefix and T.
        long dw1Bits = (coeffHiPrefix << (t - 64)) | coeffTHi;
        long dw0Bits = bidLo;

        // Non-canonical finite coefficient (> 10^34 - 1) is treated as zero.
        if (isZero_bool_128(dw0Bits, dw1Bits) ||
            ucmp_int_64x64(dw1Bits, coeffMaxHi) > 0 ||
            (dw1Bits == coeffMaxHi && ucmp_int_64x64(dw0Bits, coeffMaxLo) > 0))
        {
            return d128.d128_zero(sign, qExp);
        }
        return d128.decimalFNZ_64x64(sign, qExp, dw0Bits, dw1Bits);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_from_bid128(U256 bid) => bid128Decode(bid.dw1, bid.dw0);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_from_bid128(U128 bid) => bid128Decode(bid.dw1, bid.dw0);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static U128 d128_to_bid128(d128 x) => bid128Encode(x);

    // bid64Decode decodes a d128 from a 64-bit BID-encoded decimal64 value
    // (IEEE 754-2019 §3.5.2). Every decimal64 value is a strict subset of
    // decimal128, so this decode is exact and lossless — no rounding, no context,
    // no signaling. The coefficient (<= 16 digits, < 2^54) and NaN payload (<= 15
    // digits) each fit one long, so unlike bid128Decode this is entirely
    // single-word. Non-canonical finite coefficients (> 10^16 - 1) are treated as
    // zero; non-canonical NaN payloads (>= 10^15) are canonicalized to zero.
    public static d128 bid64Decode(long bid64)
    {
        const int bias = 398;
        const int w5 = 13; // combination field width
        const int t = 50;  // trailing significand width

        bool sign = ushr_64_64(bid64, 63) != 0;
        int combination = (int)ushr_64_64(bid64, t) & 0x1FFF;
        long coeffT = bid64 & ((1L << t) - 1L); // lower 50 bits of T

        int top2 = combination >> (w5 - 2);
        int top4 = combination >> (w5 - 4);
        int top5 = combination >> (w5 - 5);

        long coeffPrefix;
        int qExp;

        if (top2 != 0b11)
        {
            // Case A: biased exponent in top 10 bits, coeff prefix in low 3 bits.
            int biasedExponentE = combination >> 3;
            qExp = biasedExponentE - bias;
            coeffPrefix = (long)(combination & 0x07);
        }
        else if (top4 != 0b1111)
        {
            // Case B: biased exponent in middle 10 bits, coeff prefix = 8 + low bit.
            int biasedExponentE = (combination >> 1) & ((1 << 10) - 1);
            qExp = biasedExponentE - bias;
            coeffPrefix = 8L + (long)(combination & 1);
        }
        else if (top5 == 0b11110)
        {
            return d128.d128_infinity(sign);
        }
        else
        {
            verify("", top5 == 0b11111);
            bool isSignaling = ((combination >> (w5 - 6)) & 1) != 0;
            long payloadCanon;
            if (ucmp_int_64x64(coeffT, payload64Max) > 0)
            {
                payloadCanon = 0;
            }
            else
            {
                payloadCanon = coeffT;
            }
            return d128.d128_nan_64x64(sign, isSignaling, payloadCanon, 0);
        }

        // Finite: coefficient = prefix (bits 53..50) | T; fits one long, upper word 0.
        long coeff = (coeffPrefix << t) | coeffT;

        // Non-canonical finite coefficient (> 10^16 - 1) is treated as zero.
        if (coeff == 0 || ucmp_int_64x64(coeff, coeff64Max) > 0)
        {
            return d128.d128_zero(sign, qExp);
        }
        return d128.decimalFNZ_64x64(sign, qExp, coeff, 0);
    }

    // d128_from_bid64 takes the bit pattern as an unsigned ulong (mirroring the
    // unsigned U128 seam of d128_from_bid128); the internal bid64Decode is long.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_from_bid64(ulong bid64) => bid64Decode(unchecked((long)bid64));

    // --- Intel BID test-vector hex parser ---
    public static (U128, bool) bid128ParseIntelHex(string s)
    {
        int n = s.Length;
        if (n != 34 && n != 35)
        {
            return (default, false);
        }
        if (s[0] != '[' || s[n - 1] != ']')
        {
            return (default, false);
        }
        int hiStart, loStart;
        if (n == 35)
        {
            if (s[17] != ',')
            {
                return (default, false);
            }
            hiStart = 1;
            loStart = 18;
        }
        else
        {
            hiStart = 1;
            loStart = 17;
        }
        if (!parseHex16(s, hiStart, out long hi))
        {
            return (default, false);
        }
        if (!parseHex16(s, loStart, out long lo))
        {
            return (default, false);
        }
        return (U128.fromLoHi_128_64x64(lo, hi), true);
    }

    // bid64ParseIntelHex parses a BID-64 (decimal64) value in Intel hex format: a
    // bracketed run of exactly 16 hex digits, e.g. "[0000000000000001]" (18 chars).
    public static (ulong, bool) bid64ParseIntelHex(string s)
    {
        if (s.Length != 18)
        {
            return (default, false);
        }
        if (s[0] != '[' || s[s.Length - 1] != ']')
        {
            return (default, false);
        }
        if (!parseHex16(s, 1, out long bits))
        {
            return (default, false);
        }
        return (unchecked((ulong)bits), true);
    }

    public static bool parseHex16(string s, int off, out long dw)
    {
        dw = 0;
        int i = 0;
        while (i < 16)
        {
            char ch = s[off + i];
            long nib;
            if (ch >= '0' && ch <= '9')
            {
                nib = (long)(ch - '0');
            }
            else if (ch >= 'A' && ch <= 'F')
            {
                nib = (long)(ch - 'A' + 10);
            }
            else if (ch >= 'a' && ch <= 'f')
            {
                nib = (long)(ch - 'a' + 10);
            }
            else
            {
                return false;
            }
            dw = (dw << 4) | nib;
            i += 1;
        }
        return true;
    }
}
