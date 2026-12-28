// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// BID (Binary Integer Decimal) encode/decode for decimal128, plus a decimal64-BID
// decode (d128_from_bid64).
//
// Unlike DPD, BID stores the coefficient as a plain
// binary integer in the trailing significand T, with the top 3 coefficient
// bits encoded in the G combination field. There is no declet encoding.
//
// 128-bit BID layout (IEEE 754-2019 Section 3.5.2):
//   bit 127:    sign
//   bits 126..110: 17-bit G combination field (encodes biased exponent + top
//                  3 bits of coefficient, or non-finite tag)
//   bits 109..0:  110-bit trailing significand T
//
// Combination field encoding:
//   G[0:1]  = 00,01,10        Case A: exponent MSBs in G[0:9], MSD bits in G[10:12]
//   G[0:3]  = 1100,1101,1110  Case B: exponent MSBs in G[2:11], MSD bits = 100<G12>
//   G[0:4]  = 11110           Infinity
//   G[0:4]  = 11111           NaN (G[5] = signaling flag)

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.PrimitiveTables;

namespace Decimal128.Internal;

internal static class D128CodecBid
{
    private const int qtinyNeg6176 = -6176;
    private const int qmax6111 = 6111;

    private const long coeffMaxHi = 0x0001_ED09_BEAD_87C0L; // 10^34 - 1, hi half
    private const long coeffMaxLo = 0x378D_8E63_FFFF_FFFFL; // 10^34 - 1, lo half
    private const long payloadMaxHi = 0x0000_314D_C644_8D93L; // 10^33 - 1, hi half
    private const long payloadMaxLo = 0x38C1_5B09_FFFF_FFFFL; // 10^33 - 1, lo half

    private const long coeff64Max = 9_999_999_999_999_999L; // 10^16 - 1, decimal64 coeff max (one word)
    private const long payload64Max = 999_999_999_999_999L; // 10^15 - 1, decimal64 NaN payload max

    // Encodes a `D128` value into its 128-bit BID representation.
    //
    // The high 64 bits hold the sign, 17-bit combination field G, and upper 46 bits
    // of the 110-bit trailing significand T. The low 64 bits hold the lower 64 bits
    // of T.
    internal static U128 bid128Encode(d128 d)
    {
        U128 coeff;
        if (d128.d128_isFinite(d))
        {
            coeff = d128.d128_u128(d);
        }
        else if (d128.d128_isNaN(d))
        {
            coeff = d128.d128_nanPayload(d);
        }
        else
        {
            verify("", d128.d128_isInfinite(d));
            coeff = new U128(0);
        }

        long coeffHi64 = coeff.dw1;
        int mostSigBits3 = (int)ushr_64_64(coeffHi64, 110 - 64) & 0x07;

        long signCombo = encodeSignAndGCombinationFieldBid128(d, mostSigBits3);

        long significandHi46 = coeffHi64 & ((1L << (110 - 64)) - 1L);
        long bidHi = signCombo | significandHi46;
        long bidLo = coeff.dw0;
        return U128Arith.fromLoHi_128_64x64(bidLo, bidHi);
    }

    // Encodes the BID-128 sign bit and 17-bit G combination field, returning them
    // positioned in the upper 18 bits of an `long` (sign in bit 63, G in bits 62..46).
    //
    // For finite values, G encodes the biased exponent (14 bits) shifted left by 3
    // and OR'd with the top 3 coefficient bits.
    // For Infinity / NaN, G uses the reserved patterns.
    private static long encodeSignAndGCombinationFieldBid128(d128 d, int mostSigBits3)
    {
        long signBitLong = (long)d128.d128_signBit(d) << 63;
        int gCombinationField;

        if (d128.d128_isFinite(d))
        {
            int qExp = d128.d128_qExp(d);
            verify("", qExp >= qtinyNeg6176 && qExp <= qmax6111);
            int biasedQExp = qExp - qtinyNeg6176;
            verify("", (biasedQExp & 0x3000) != 0x3000);
            gCombinationField = (biasedQExp << 3) | mostSigBits3;
        }
        else if (d128.d128_isInfinite(d))
        {
            gCombinationField = 0b11110 << 12;
        }
        else
        {
            verify("", d128.d128_isNaN(d));
            if (d128.d128_isSignaling(d))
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

    // Decodes a `D128` from its 128-bit BID encoding (IEEE 754-2019 Section 3.5.2).
    //
    // Combination field decoding:
    // G[0:1] = 00,01,10        -- Case A: biased exponent E in G[0:9],
    // coefficient MSD bits in G[10:12]
    // G[0:3] = 1100,1101,1110  -- Case B: biased exponent E in G[2:11],
    // coefficient prefix = 100<G12>
    // G[0:4] = 11110           -- Infinity (lower bits discarded)
    // G[0:4] = 11111           -- NaN; G[5] selects signaling vs quiet,
    // T is the payload
    //
    // Non-canonical finite coefficients (those exceeding 10^34 - 1) are treated as
    // zero per the IEEE specification. Non-canonical NaN payloads (>= 10^33) are
    // zeroed by `D128.nan`.
    internal static d128 bid128Decode(long bidHi, long bidLo)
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

    // Decode a D128 from a 128-bit BID-encoded value.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_from_bid128(U256 bid)
    {
        return bid128Decode(bid.dw1, bid.dw0);
    }

    // Decode a D128 from a 128-bit BID-encoded value.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_from_bid128(U128 bid)
    {
        return bid128Decode(bid.dw1, bid.dw0);
    }

    // Encode this `D128` into a 128-bit BID-encoded value.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 d128_to_bid128(d128 x)
    {
        return bid128Encode(x);
    }

    // Decodes a `D128` from a 64-bit BID-encoded decimal64 value (IEEE 754-2019
    // Section 3.5.2). Every decimal64 value is a strict subset of decimal128, so this decode
    // is exact and lossless -- there is no rounding, no context, and no signaling. The
    // coefficient (<= 16 digits, < 2^54) and NaN payload (<= 15 digits) each fit in a
    // single 64-bit word, so unlike `bid128Decode` this is entirely single-word.
    //
    // Non-canonical finite coefficients (those exceeding 10^16 - 1) are treated as
    // zero per the IEEE specification. Non-canonical NaN payloads (>= 10^15) are
    // canonicalized to zero.
    internal static d128 bid64Decode(long bid64)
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

    // Decode a `D128` from a 64-bit BID-encoded decimal64 value, its bit pattern
    // taken as one 64-bit word, mirroring the seam of `d128_from_bid128`.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_from_bid64(ulong bid64)
    {
        // The word is a ulong (the analog of BitConverter.DoubleToUInt64Bits), mirroring
        // the unsigned U128 seam of d128_from_bid128; the internal bid64Decode takes a long.
        return bid64Decode(unchecked((long)bid64));
    }
}
