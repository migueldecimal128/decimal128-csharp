// SPDX-License-Identifier: MIT
// The wide-precision kernel: binary floating point of 6, then 12, 64-bit words, for the results
// the fixed-point paths cannot decide. Slow, simple and right: ported from decimal128-c
// (core/src/WidePrecisionKernel.c, core/src/WidePrecisionKernelBody.h and
// core/include/WidePrecisionKernel.h), itself ported from decimal128-c-libbid 648b420
// (src/bid_wide.c, src/bid_wide_impl.h), which checks it against a 20,000-bit oracle: exp, ln,
// the rounding test and the hyperbolic functions; its trig functions follow with their own step.
// Each operation is right to a few last bits; WIDE_SAFE leaves 80 bits for all of them.
//
// In C#: the C includes its body once for each BN (6 and 12), its functions named name_wBN;
// here the body is WidePrecisionKernel<N>, which inherits WidePrecisionArithmetic<N>
// (WidePrecisionArithmetic.cs) so that its functions are called by their C names.
// floor, log and sqrt are Math.Floor, Math.Log and Math.Sqrt.

using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.FixedPointExpLog;
using static Decimal128.Internal.WidePrecisionTables;

namespace Decimal128.Internal;

/// <summary>The hyperbolic functions (the C's WideHyperbolic).</summary>
internal enum WideHyperbolic
{
    WIDE_SINH,
    WIDE_COSH,
    WIDE_TANH,
    WIDE_ASINH,
    WIDE_ACOSH,
    WIDE_ATANH
}

internal static class WidePrecisionKernel
{
    /// <summary>fn of x = (-1)^neg c 10^q, correctly rounded, with every flag. |x| below 10^5 for
    /// sinh and cosh; not 0, and inside the domain (acosh: x &gt; 1; atanh: |x| &lt; 1); not an
    /// exact result.</summary>
    internal static d128 widePrecisionHyperbolic(WideHyperbolic fn, bool neg, UInt128 c, int q, Round rounding,
                                                 context? ctxnull)
    {
        if (WidePrecisionKernel<SixWords>.hyperbolic(fn, neg, c, q, rounding, ctxnull, out d128 r))
        {
            return r;
        }
        if (WidePrecisionKernel<TwelveWords>.hyperbolic(fn, neg, c, q, rounding, ctxnull, out r))
        {
            return r;
        }
        verify("12 words round every result", false);
        return d128.D128_QNAN0;
    }
}

internal abstract class WidePrecisionKernel<N> : WidePrecisionArithmetic<N> where N : struct, IWideWordCount
{
    private static int WIDE_SAFE => 64 * BN - 80;

    /// <summary>|a| below 2^20</summary>
    private static WideFloat exp(WideFloat a)
    {
        if (isZero(a) || (a.e < -64 * BN))
        {
            return add(of(1), a);
        }
        int k = (int)Math.Floor(
            toDouble((a.e < -900) ? of(0) : a) * 1.4426950408889634 +
            0.5);
        WideFloat r = sub(
            a, scale(
                   mulw(load(WIDE_LN2, 0), (ulong)((k < 0) ? -k : k)),
                   0));
        if (k < 0)
        {
            r = add(
                a, mulw(load(WIDE_LN2, 0), (ulong)-k));
        }
        r.e -= 12;
        WideFloat s = of(1);
        for (int n = 64 * BN / 12; n >= 1; n--)
        {
            s = add(
                of(1),
                divw(mul(s, r), (ulong)n));
        }
        for (int i = 0; i < 12; i++)
        {
            s = mul(s, s);
        }
        return scale(s, k);
    }

    /// <summary>a &gt; 0</summary>
    private static WideFloat ln(WideFloat a)
    {
        int k = a.e;
        a.e = 0;
        if (toDouble(a) < 0.7)
        {
            a.e = 1;
            k--;
        }
        WideFloat y = ofDouble(Math.Log(toDouble(a)));
        WideFloat t = sub(
            mul(a, exp(negate(y))),
            of(1));
        WideFloat s = of(0);
        if (!isZero(t))
        {
            for (int n = 64 * BN / -t.e + 2; n >= 1; n--)
            {
                s = sub(
                    divw(of(1), (ulong)n),
                    mul(t, s));
            }
            s = mul(s, t);
        }
        WideFloat l = mulw(load(WIDE_LN2, 0),
                                                      (ulong)((k < 0) ? -k : k));
        l.neg = k < 0;
        // Near 1, where they would cancel, k is 0.
        return add(l, add(y, s));
    }

    /// <summary>Rounds v, whose error is below 2^(v.e - safe). False when undecided; 12 words
    /// take the result as it is.</summary>
    private static bool round(WideFloat v, int safe, Round rounding, context? ctxnull, out d128 result)
    {
        result = default;
        if (isZero(v) || ((safe < 130) && (BN != 12)))
        {
            return false;
        }
        bool neg = v.neg;
        v.neg = false;
        int d = (int)Math.Floor(((double)v.e - 1) * 0.30102999566398120);
        Span<ulong> o = stackalloc ulong[14];
        Span<ulong> a = stackalloc ulong[14];
        Span<ulong> f = stackalloc ulong[4];
        for (int tries = 0; tries < 4; tries++)
        {
            WideFloat y = pow10(v, 33 - d);
            if ((y.e < 100) || (y.e > 127))
            {
                return false; // y is near 10^33 to 10^34
            }
            a.Clear();
            for (int i = 0; i < BN; i++)
            {
                a[i] = y.w[i];
            }
            // the value is a / 2^(64 BN - y.e): the integer, and the 256 bits below it
            wordsShiftRight(o, 6, a, BN, (64 * BN - y.e - 256 < 0) ? 0 : 64 * BN - y.e - 256);
            UInt128 z = new UInt128(o[5], o[4]);
            if (z >= fixedTen(34))
            {
                d++;
                continue;
            }
            if (z < fixedTen(33))
            {
                d--;
                continue;
            }
            f[0] = o[0] << 1;
            f[1] = (o[1] << 1) | (o[0] >> 63);
            f[2] = (o[2] << 1) | (o[1] >> 63);
            f[3] = (o[3] << 1) | (o[2] >> 63);
            int window = safe - y.e;
            if (window > 250)
            {
                window = 250;
            }
            const ulong ones = ~0UL;
            ulong all0 = 0, all1 = ones;
            for (int left = window - 1, i = 3; (left > 0) && (i >= 0); left -= 64, i--)
            {
                ulong mask = (left >= 64) ? ones : ~(ones >> left);
                all0 |= f[i] & mask;
                all1 &= f[i] | ~mask;
            }
            if (((window < 8) || (all0 == 0) || (all1 == ones)) && (BN != 12))
            {
                return false;
            }
            Residue residue = ((o[3] >> 63) != 0) ? Residue.GT_HALF : Residue.LT_HALF;
            result = finalize_128_ctxnull(neg, d - 33, new U128(z), residue, rounding, ctxnull);
            return true;
        }
        return false;
    }

    /// <summary>|x| = c 10^q, below 10^5 for sinh and cosh.</summary>
    internal static bool hyperbolic(WideHyperbolic fn, bool neg, UInt128 c, int q, Round rounding, context? ctxnull,
                                    out d128 result)
    {
        WideFloat x = pow10(of128(c), q),
                  one = of(1), v;
        int safe = WIDE_SAFE;
        if ((fn == WideHyperbolic.WIDE_SINH) || (fn == WideHyperbolic.WIDE_COSH) || (fn == WideHyperbolic.WIDE_TANH))
        {
            WideFloat e = exp(x), i = inv(e), sum = add(e, i),
                      diff = sub(e, i);
            if (fn != WideHyperbolic.WIDE_COSH)
            {
                safe -= e.e - diff.e; // for a small x
            }
            v = (fn == WideHyperbolic.WIDE_TANH)
                    ? div(diff, sum)
                    : scale((fn == WideHyperbolic.WIDE_SINH) ? diff : sum, -1);
        }
        else
        {
            // |x - 1| exactly, for x near 1
            UInt128 unit = ((q <= 0) && (q >= -34)) ? fixedTen(-q) : UInt128.Zero;
            WideFloat less = (unit != UInt128.Zero)
                                 ? pow10(
                                       of128((unit < c) ? c - unit : unit - c), q)
                                 : sub(x, one);
            less.neg = false;
            if (fn == WideHyperbolic.WIDE_ATANH)
            {
                v = scale(
                    ln(div(add(one, x), less)), -1);
            }
            else
            {
                WideFloat sq = (fn == WideHyperbolic.WIDE_ACOSH)
                                   ? mul(less, add(x, one))
                                   : add(mul(x, x), one);
                v = ln(add(x, sqrt(sq)));
            }
            if (v.e < 0)
            {
                safe += v.e - 1; // the logarithm of a value near 1
            }
        }
        v.neg = neg;
        return round(v, safe, rounding, ctxnull, out result);
    }
}
