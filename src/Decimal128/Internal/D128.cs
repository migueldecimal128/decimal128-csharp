// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// This file holds the D128 value type, its field accessors, the classification
// predicates, and the finite and non-finite factories.
//
// Layout (UBD.md Section 3.2), two 64-bit limbs:
//   ubdHi64 bits 63..50: qExp (14-bit two's complement, unbiased)
//   ubdHi64 bit  49:     sign
//   ubdHi64 bits 48..0:  coeffHi49 (coefficient bits 112..64)
//   ubdLo64 bits 63..0:  coefficient bits 63..0
// Finite values have qExp in -6176..6111 and coefficient < 10^34.
//
// Non-finite values are coded in qExp values above the finite range:
//   INF:  qExp == 7168         ushr_64_64(ubdHi64, 59) == 14
//   QNAN: qExp in 7680..7683   ushr_64_64(ubdHi64, 58) == 30
//   SNAN: qExp in 7936..7939   ushr_64_64(ubdHi64, 58) == 31
//   any non-finite:            ushr_64_64(ubdHi64, 60) == 7
// ubdHi64 bit 58 is the signaling bit. The sign of INF and NAN is the
// ordinary sign bit (bit 49).
//
// Every non-finite value has NON_FINITE_BIAS (0x1_F000_0000_0000, i.e.
// 0x1F << 44) added to coeffHi49, so its coefficient is >= 0x1F << 108
// (about 1.006e34), which is > 10^34 (coeffHi49 of 10^34 is
// 0x1_ED09_BEAD_87C0). Two consequences:
//   - If a fast-path sum of two coefficients fits in 112 bits, both
//     operands are finite.
//   - No non-finite value has a zero coefficient, so coeff == 0 implies
//     zero.
//
// INF has no payload; its coefficient is exactly 0x1F << 108
// (ubdHi64 = 0x7001_F000_0000_0000 for +INF, 0x7003_F000_0000_0000 for -INF).
//
// NAN payloads of up to 33 digits (< 10^33, so 110 bits; see d128_nan_64x64)
// are split three ways:
//   payload bits 63..0:    ubdLo64
//   payload bits 107..64:  added to NON_FINITE_BIAS in coeffHi49
//   payload bits 109..108: qExp bits 1..0 (ubdHi64 bits 51..50), the payloadQBits
// so a NAN's qExp is 7680 (QNAN) or 7936 (SNAN) plus its payloadQBits.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.CalcBitLenDigitLen;
using static Decimal128.Internal.PrimitiveTables;
using static Decimal128.Internal.D128NonComputational;

namespace Decimal128.Internal;

internal readonly struct d128
{
    internal readonly long ubdLo64;
    internal readonly long ubdHi64;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal d128(long lo, long hi)
    {
        ubdLo64 = lo;
        ubdHi64 = hi;
    }

    // --- finite factories ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128Pack(bool sign, int qExp, long coeffDw0, long coeffDw1)
    {
        verify("", qExp >= -6176 && qExp <= 6111);
        verify("", isLt_pow10_34_bool_128(coeffDw0, coeffDw1));
        long qExpAndSignBit = ((long)qExp << 50) | (((sign) ? 1L : 0L) << 49);
        return new d128(coeffDw0, qExpAndSignBit | coeffDw1);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128FromQExpSignBit(long qExpAndSignBit, long coeffDw0, long coeffDw1)
    {
        verify("", ushr_64_64(qExpAndSignBit, 15) == 0);
        verify("", isLt_pow10_34_bool_128(coeffDw0, coeffDw1));
        return new d128(coeffDw0, (qExpAndSignBit << 49) | coeffDw1);
    }

    // --- field accessors ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static long d128_hi49(d128 x)
    {
        return x.ubdHi64 & ((1L << 49) - 1L);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static int d128_signBit(d128 x)
    {
        return (int)ushr_64_64(x.ubdHi64, 49) & 1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_signFlag(d128 x)
    {
        return d128_signBit(x) != 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static int d128_signMask(d128 x)
    {
        return (int)((x.ubdHi64 << 14) >> 63);
    }

    // The encoded exponent (quantum) of a finite x.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static int d128_qExp(d128 x)
    {
        return (int)(x.ubdHi64 >> 50);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static long d128_qExpAndSignBit(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 49);
    }

    // The coefficient as a U128.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 d128_u128(d128 x)
    {
        return U128Arith.fromLoHi_128_64x64(x.ubdLo64, d128_hi49(x));
    }

    // --- lengths and scientific exponent ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static int d128_bitLen(d128 x)
    {
        return bitLen_int_128(x.ubdLo64, d128_hi49(x));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static int d128_digitLen(d128 x)
    {
        return digitLen_int_128(x.ubdLo64, d128_hi49(x));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static int d128_sciExp(d128 x)
    {
        int digitLen = d128_digitLen(x);
        return d128_qExp(x) + digitLen + (int)(-digitLen >> 63);
    }

    // --- predicates ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isSignMinus(d128 x)
    {
        return d128_signFlag(x);
    }

    // Whether `x` is infinite or NaN.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isNotFinite(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 60) == 7;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isFinite(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 60) != 7;
    }

    // Whether `x` is zero: a finite value whose coefficient is zero.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isZero(d128 x)
    {
        return ((x.ubdHi64 << 15) | x.ubdLo64) == 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isNotZero(d128 x)
    {
        return ((x.ubdHi64 << 15) | x.ubdLo64) != 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isFiniteNonzero(d128 x)
    {
        return d128_isFinite(x) && !d128_isZero(x);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isInfinite(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 59) == 14;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isNaN(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 59) == 15;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isNotNaN(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 59) != 15;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isQuietNaN(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 58) == 30;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isSignaling(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 58) == 31;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isNotSignaling(d128 x)
    {
        return ushr_64_64(x.ubdHi64, 58) != 31;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isSubnormal(d128 x)
    {
        return d128_isFiniteNonzero(x) && d128_sciExp(x) < -6143;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isNormal(d128 x)
    {
        return d128_isFiniteNonzero(x) && d128_sciExp(x) >= -6143;
    }

    // Whether x is a canonical encoding (IEEE 754-2019 Section 3.5.2).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_isCanonical(d128 x)
    {
        return true;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_bothFinite(d128 x, d128 y)
    {
        return d128_isFinite(x) && d128_isFinite(y);
    }

    // --- IEEE 754-2019 §5.7.2 class codes (matching Intel bid128_class 0-9) ---

    internal const int CLASS_SIGNALING_NAN = 0;
    internal const int CLASS_QUIET_NAN = 1;
    internal const int CLASS_NEGATIVE_INFINITY = 2;
    internal const int CLASS_NEGATIVE_NORMAL = 3;
    internal const int CLASS_NEGATIVE_SUBNORMAL = 4;
    internal const int CLASS_NEGATIVE_ZERO = 5;
    internal const int CLASS_POSITIVE_ZERO = 6;
    internal const int CLASS_POSITIVE_SUBNORMAL = 7;
    internal const int CLASS_POSITIVE_NORMAL = 8;
    internal const int CLASS_POSITIVE_INFINITY = 9;

    internal static int d128_ieeeClass(d128 x)
    {
        if (d128_isSignaling(x))
        {
            return CLASS_SIGNALING_NAN;
        }
        if (d128_isQuietNaN(x))
        {
            return CLASS_QUIET_NAN;
        }
        if (d128_isInfinite(x))
        {
            return d128_isSignMinus(x) ? CLASS_NEGATIVE_INFINITY : CLASS_POSITIVE_INFINITY;
        }
        if (d128_isZero(x))
        {
            return d128_isSignMinus(x) ? CLASS_NEGATIVE_ZERO : CLASS_POSITIVE_ZERO;
        }
        if (d128_isSubnormal(x))
        {
            return d128_isSignMinus(x) ? CLASS_NEGATIVE_SUBNORMAL : CLASS_POSITIVE_SUBNORMAL;
        }
        return d128_isSignMinus(x) ? CLASS_NEGATIVE_NORMAL : CLASS_POSITIVE_NORMAL;
    }

    // --- non-finite factories ---

    private const long d128NonFiniteBias = 0x1_F000_0000_0000L;
    private const long d128InfHi64 = 14L << 59;
    private const long d128NanHi64 = 15L << 59;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_infinity(bool sign)
    {
        long signBit = ((sign) ? 1L : 0L) << 49;
        return new d128(0, d128InfHi64 | signBit | d128NonFiniteBias);
    }

    internal static d128 d128_nan_64x64(bool sign, bool signaling, long payloadDw0, long payloadDw1)
    {
        long payload110Lo, payload110Hi;
        if (cmp_int_128x128_pow10(payloadDw0, payloadDw1, 33) >= 0)
        {
            payload110Lo = 0;
            payload110Hi = 0;
        }
        else
        {
            payload110Lo = payloadDw0;
            payload110Hi = payloadDw1;
        }
        long payloadLo64 = payload110Lo;
        long payloadHi46 = payload110Hi;
        long payloadHi2 = ushr_64_64(payloadHi46, 44);
        long payloadMid44 = payloadHi46 & ((1L << 44) - 1L);
        long payloadMid44Biased = d128NonFiniteBias + payloadMid44;
        verify("", payloadMid44Biased < (1L << 49));
        long signBit = ((sign) ? 1L : 0L) << 49;
        long payloadQBits = payloadHi2 << 50;
        long snanBit = ((signaling) ? 1L : 0L) << 58;
        long ubdHi = d128NanHi64 | snanBit | payloadQBits | signBit | payloadMid44Biased;
        return new d128(payloadLo64, ubdHi);
    }

    internal static readonly d128 D128_QNAN0 = new d128(0, d128NanHi64 | d128NonFiniteBias);
    internal static readonly d128 D128_SNAN0 = new d128(0, d128NanHi64 | (1L << 58) | d128NonFiniteBias);
    internal static readonly d128 D128_POS_INFINITY = d128_infinity(false);
    internal static readonly d128 D128_NEG_INFINITY = d128_infinity(true);

    internal static U128 d128_nanPayload(d128 x)
    {
        if (!d128_isNaN(x))
        {
            return new U128(0);
        }
        long ubdHi = x.ubdHi64;
        long payloadMid44Biased = ubdHi & ((1L << 49) - 1L);
        verify("", payloadMid44Biased >= d128NonFiniteBias);
        long payloadMid44 = payloadMid44Biased - d128NonFiniteBias;
        long payloadHi2 = ushr_64_64(ubdHi, 50) & 0x03L;
        long payloadHi46 = (payloadHi2 << 44) | payloadMid44;
        return U128Arith.fromLoHi_128_64x64(x.ubdLo64, payloadHi46);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_quieted(d128 x)
    {
        verify("", d128_isNaN(x));
        return new d128(x.ubdLo64, x.ubdHi64 & ~(1L << 58));
    }

    // --- finite factories ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_zero(bool sign, int qExp)
    {
        int qClamped = Math.Min(Math.Max(qExp, -6176), 6111);
        return d128Pack(sign, qClamped, 0, 0);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 decimalFNZ_128(bool sign, int qExp, long coeffDw0, long coeffDw1)
    {
        verify("", qExp >= -6176 && qExp <= 6111);
        verify("", !isZero_bool_128(coeffDw0, coeffDw1));
        return d128Pack(sign, qExp, coeffDw0, coeffDw1);
    }

    // Limb-native FNZ: pack the D128 straight from the coefficient dwords, without
    // building a U128.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 decimalFNZ_64x64(bool sign, int qExp, long dw0, long dw1)
    {
        verify("", qExp >= -6176 && qExp <= 6111);
        verify("", !isZero_bool_128(dw0, dw1));
        verify("", isLt_pow10_34_bool_128(dw0, dw1));
        long qExpAndSignBit = ((long)qExp << 50) | (((sign) ? 1L : 0L) << 49);
        return new d128(dw0, qExpAndSignBit | dw1);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool d128_bitwiseEQ(d128 x, d128 y)
    {
        return x.ubdLo64 == y.ubdLo64 && x.ubdHi64 == y.ubdHi64;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_fromInt64(long n)
    {
        long mask = n >> 63;
        long abs = unchecked((n ^ mask) - mask);
        long signBit = mask & (1L << 49);
        return new d128(abs, signBit);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_fromUInt64(ulong u)
    {
        return new d128(unchecked((long)u), 0);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_negate(d128 x, bool performNegation)
    {
        return new d128(x.ubdLo64, x.ubdHi64 ^ (((performNegation) ? 1L : 0L) << 49));
    }

    // Placeholder arithmetic/parsing methods for compiling Context/Rounding wrappers
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_add_ctx(d128 x, d128 y, context ctx)
    {
        return D128ArithAdd.d128_add_ctx(x, y, ctx);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_subtract_ctx(d128 x, d128 y, context ctx)
    {
        return D128ArithSub.d128_subtract_ctx(x, y, ctx);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_multiply_ctx(d128 x, d128 y, context ctx)
    {
        return D128ArithMul.d128_multiply_ctx(x, y, ctx);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_divide_ctx(d128 x, d128 y, context ctx)
    {
        return D128ArithDiv.d128_divide_ctx(x, y, ctx);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_add_rnd(d128 x, d128 y, Round rnd)
    {
        return D128ArithAdd.d128_add_rnd(x, y, rnd);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_subtract_rnd(d128 x, d128 y, Round rnd)
    {
        return D128ArithSub.d128_subtract_rnd(x, y, rnd);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_multiply_rnd(d128 x, d128 y, Round rnd)
    {
        return D128ArithMul.d128_multiply_rnd(x, y, rnd);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_divide_rnd(d128 x, d128 y, Round rnd)
    {
        return D128ArithDiv.d128_divide_rnd(x, y, rnd);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static (d128, bool) d128_parse_ctx(string text, context ctx)
    {
        return D128Parse.d128_parse_ctx(text, ctx);
    }
}
