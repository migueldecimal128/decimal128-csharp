// SPDX-License-Identifier: MIT
// pow(x, y) = e^(y ln x) in fixed point, decimal128-c-libbid's method: ln x in 256-bit
// fixed point, times y, then e^u to 34 digits with an error below 2^-42 of a unit in the
// last place. That error decides the rounding of nearly every result. A port of
// decimal128-c's D128PowFixedPoint.c, itself ported from decimal128-c-libbid 7180e91
// (src/bid128_transcendental.c, d128bid_pow, from "|u| = |y ln x|" to expFixed).
//
// In C#: the C's pow(10, yq) is TEN_POWERS_DOUBLE, the nearest doubles to 10^k, which is
// what the platform's libm gives for these k; the C's conversion of an unsigned 128-bit
// integer to double is unsigned128ToDouble, correctly rounded as the C's is. The C's
// ldexp is Math.ScaleB.

using System;
using System.Globalization;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.FinalizeTte;
using static Decimal128.Internal.ElementaryTables;
using static Decimal128.Internal.FixedPointExpLog;

namespace Decimal128.Internal;

[SkipLocalsInit]
internal static unsafe class D128PowFixedPoint
{
    /// TEN_POWERS_DOUBLE[k + TEN_POWERS_BIAS] is 10^k as the nearest double, for k from
    /// -TEN_POWERS_BIAS to TEN_POWERS_BIAS: the C's pow(10, k). pow uses k from -83 to 49.
    private const int TEN_POWERS_BIAS = 100;
    private static readonly double[] TEN_POWERS_DOUBLE = makeTenPowers();

    private static double[] makeTenPowers()
    {
        double[] t = new double[2 * TEN_POWERS_BIAS + 1];
        int k = -TEN_POWERS_BIAS;
        while (k <= TEN_POWERS_BIAS)
        {
            t[k + TEN_POWERS_BIAS] = double.Parse("1e" + k.ToString(CultureInfo.InvariantCulture), CultureInfo.InvariantCulture);
            k += 1;
        }
        return t;
    }

    /// The C's (double) of an unsigned 128-bit (hi:lo), correctly rounded: the top 64 bits
    /// with a sticky bit for the rest round as the whole does, as they keep more than 53 + 2
    /// bits.
    private static double unsigned128ToDouble(ulong lo, ulong hi)
    {
        if (hi == 0)
        {
            return (double)lo;
        }
        int s = 64 - System.Numerics.BitOperations.LeadingZeroCount(hi); // 1 to 64: the bits below the top 64
        ulong top = (s == 64) ? hi : ((hi << (64 - s)) | (lo >> s));
        ulong rest = (s == 64) ? lo : (lo << (64 - s));
        return Math.ScaleB((double)(top | ((rest != 0) ? 1UL : 0UL)), s);
    }

    /// x^y for a finite x > 0 other than 1 and a finite nonzero y that is not an integer.
    /// The correctly rounded result, in result, when the fixed-point value decides the
    /// rounding; false, with no flags, when it does not: an exact result (which takes the
    /// preferred exponent), one within the error of half way between two decimal128
    /// values, a result near or beyond the ends of the range, or |y ln x| below 10^-36. The
    /// caller computes those another way. The callers have already taken every special
    /// value, a negative x and an integer y.
    internal static bool d128_powFixedPoint(d128 x, d128 y, Round rounding, context? ctxnull, out d128 result)
    {
        result = default;
        U128 cx = d128.d128_u128(x), cy = d128.d128_u128(y);
        UInt128 c = u128_of((ulong)cx.dw1, (ulong)cx.dw0), yc = u128_of((ulong)cy.dw1, (ulong)cy.dw0);
        int q = d128.d128_qExp(x), yq = d128.d128_qExp(y);
        bool yneg = d128.d128_signFlag(y);

        // |u| = |y ln x|. ln x is from 10^-34 to 14300 in size.
        int ysci = yq + digitLen_u128((ulong)yc, (ulong)(yc >> 64)) - 1;
        ulong* m = stackalloc ulong[4];
        m[0] = 0;
        m[1] = 0;
        m[2] = 0;
        m[3] = 0;
        int shift = 192;
        bool lneg;
        UInt128 unit = ((q <= 0) && (q >= -34)) ? fixed_ten(-q) : UInt128.Zero;
        UInt128 d = (c > unit) ? c - unit : unit - c;
        if (d == UInt128.Zero)
        {
            return false; // x = 1
        }
        if (d < (unit >> 16))
        {
            lneg = c < unit;
            shift = lnNear1(d, q, lneg, m);
        }
        else
        {
            ulong cHi = (ulong)(c >> 64);
            int e = ((cHi != 0) ? 64 + bitLen_u64(cHi) : bitLen_u64((ulong)c)) - 1;
            UInt128 cf = (e == 0) ? UInt128.Zero : c << (128 - e);
            ulong* v = stackalloc ulong[3];
            v[0] = 0;
            v[1] = (ulong)cf;
            v[2] = (ulong)(cf >> 64);
            addMultiple(m, FIXED_LN10, 2, q);
            addMultiple(m, FIXED_LN2, 0, e);
            lnCore(v, m);
            lneg = (long)m[3] < 0;
            if (lneg)
            {
                words_negate(m, 4);
            }
        }
        bool neg = lneg != yneg;
        double size = 0;
        if ((ysci > -50) && (ysci < 50))
        {
            double l = Math.ScaleB((double)m[3] * TWO_TO_THE_64 + (double)m[2], 128 - shift);
            size = l * unsigned128ToDouble((ulong)yc, (ulong)(yc >> 64)) * TEN_POWERS_DOUBLE[yq + TEN_POWERS_BIAS];
        }
        else if (ysci >= 50)
        {
            size = 1e9;
        }
        // Beyond the range, or so close to 1 that the result is 1 nudged: the caller's.
        if ((size > 14300) || (size < 1e-36))
        {
            return false;
        }

        // u with 256 fraction bits. The error of ln x is below 2^-189, or 2^-172 of it as ln
        // x is at least 2^-17, and u is below 2^14, so e^u is off by less than 2^-45 of a
        // unit in the last place.
        ulong* p = stackalloc ulong[7];
        ulong* w = stackalloc ulong[11];
        ulong* o = stackalloc ulong[5];
        ulong* ycw = stackalloc ulong[2];
        ycw[0] = (ulong)yc;
        ycw[1] = (ulong)(yc >> 64);
        p[0] = 0; // 64 more fraction bits
        words_mul(p + 1, m, 4, ycw, 2);
        shift += 64;
        if (yq >= 0)
        {
            ulong* t = stackalloc ulong[4];
            pow10_4(yq, out t[0], out t[1], out t[2], out t[3]);
            words_mul(w, p, 7, t, 4);
        }
        else
        {
            int j = (15 - yq) >> 4;
            ulong tens = p10lo(16 * j + yq);
            ulong* s = stackalloc ulong[7];
            words_mul(w, p, 7, &tens, 1);
            // The lowest word is 0, and the highest too: m yc < 2^240 2^113, and 10^15 more
            // fits.
            for (int i = 0; i < 7; i++)
            {
                s[i] = w[i + 1];
            }
            shift -= 64;
            words_mul(w, s, 7, FIXED_P10 + 4 * j, 4);
            shift += FIXED_P10_SHIFT[j];
        }
        words_shr(o, 5, w, 11, shift - 256);

        UInt128 z;
        bool aboveHalf;
        int e10;
        if (!expFixed(o, neg, 0, false, 42, out z, out aboveHalf, out e10))
        {
            return false;
        }
        // The fraction after z is neither 0 nor a half (expFixed), so the residue is one of
        // the two.
        U128 coeff = U128Arith.fromLoHi_128_64x64((long)(ulong)z, (long)(ulong)(z >> 64));
        result = finalize_128_ctxnull(false, e10, coeff, aboveHalf ? Residue.GT_HALF : Residue.LT_HALF,
                                               rounding, ctxnull);
        return true;
    }

    /// 2^64, the C's 0x1p64.
    private const double TWO_TO_THE_64 = 18446744073709551616.0;
}
