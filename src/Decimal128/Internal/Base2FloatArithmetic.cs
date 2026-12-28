// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT
// Base2Float256, Base2Float384 and Base2Float768: radix-2 floating point whose significand
// is 4, 6 or 12 64-bit words (BN); the number is the significand width in bits. A value is
// (-1)^neg * 0.w * 2^e, with the top bit of w set, or zero, with w all 0; e is an int with no
// fixed range, and there are no subnormals, infinities or NaNs. Not an IEEE 754 format.
// The operations: add, multiply, divide, square root and times a power of ten, each right to a
// few last bits. Used at 384 and 768 bits by Base2FloatKernel.cs and at 256 by FixedPointTrig.cs
// and FixedPointHyperbolic.cs. Ported from decimal128-c (core/src/Base2FloatBody.h), itself
// ported from decimal128-c-libbid 648b420 (src/bid_wide_impl.h).
//
// In C#: the C includes its body once for each width, its functions named
// name_base2Float<bits>; here the body is Base2FloatArithmetic<N>, N a struct type whose static
// BN the JIT folds into each instantiation (Base2Float256, Base2Float384, Base2Float768). The
// number type, the C's Base2Float, is Base2Float, whose words are an inline array of 12 of which
// the first BN are used. The C's word buffers are stackalloc'd spans; words_mul is
// wordsMultiply, words_sqr wordsSquare, words_shr wordsShiftRight, words_negate wordsNegate,
// udiv128 divide128By64, addCarry64 and subBorrow64 add64 and sub64; ldexp is Math.ScaleB, and
// frexp is ported below.

using System.Runtime.CompilerServices;
using static Decimal128.Internal.FinalizeTte;
using static Decimal128.Internal.FixedPointExpLog;
using static Decimal128.Internal.MultiPrecisionElementary;
using static Decimal128.Internal.DivPow10WordReciprocal;

namespace Decimal128.Internal;

/// <summary>The word count of a Base2FloatArithmetic instantiation.</summary>
internal interface IWideWordCount
{
    static abstract int BN { get; }
}

internal readonly struct Base2Float256 : IWideWordCount
{
    public static int BN => 4;
}

internal readonly struct Base2Float384 : IWideWordCount
{
    public static int BN => 6;
}

internal readonly struct Base2Float768 : IWideWordCount
{
    public static int BN => 12;
}

/// <summary>Up to 12 words, least significant first.</summary>
[InlineArray(12)]
internal struct WideWords
{
    private ulong w0;
}

/// <summary>(-1)^neg * 0.w * 2^e (the C's Base2Float); the default value is zero.</summary>
internal struct Base2Float
{
    internal WideWords w;
    internal int e;
    internal bool neg;
}

internal abstract class Base2FloatArithmetic<N> where N : struct, IWideWordCount
{
    private protected static int BN => N.BN;

    // The C's 0x1p-64, exactly.
    private const double TWO_TO_MINUS_64 = 1.0 / 18446744073709551616.0;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool isZero(in Base2Float a)
    {
        return a.w[BN - 1] == 0;
    }

    /// <summary>n words, at least BN + 1</summary>
    internal static Base2Float norm(ReadOnlySpan<ulong> w, int n, int e, bool neg)
    {
        Base2Float r = default;
        int top = n - 1;
        while ((top >= 0) && (w[top] == 0))
        {
            top--;
        }
        if (top < 0)
        {
            return r;
        }
        int sh = 64 - bitLen_u64(w[top]);
        for (int i = 0; i < BN; i++)
        {
            ulong hi = (top - i >= 0) ? w[top - i] : 0, lo = (top - i - 1 >= 0) ? w[top - i - 1] : 0;
            r.w[BN - 1 - i] = (sh == 0) ? hi : ((hi << sh) | (lo >> (64 - sh)));
        }
        r.e = e - 64 * (n - 1 - top) - sh;
        r.neg = neg;
        return r;
    }

    internal static Base2Float of(long v)
    {
        Span<ulong> w = stackalloc ulong[13];
        w.Clear();
        w[BN] = (v < 0) ? 0UL - (ulong)v : (ulong)v;
        return norm(w, BN + 1, 64, v < 0);
    }

    internal static Base2Float of128(UInt128 c)
    {
        Span<ulong> w = stackalloc ulong[13];
        w.Clear();
        w[BN] = (ulong)(c >> 64);
        w[BN - 1] = (ulong)c;
        return norm(w, BN + 1, 128, false);
    }

    /// <summary>of 12 words</summary>
    internal static Base2Float load(ReadOnlySpan<ulong> c, int e)
    {
        Base2Float r = default;
        r.e = e;
        for (int i = 0; i < BN; i++)
        {
            r.w[i] = c[12 - BN + i];
        }
        return r;
    }

    internal static Base2Float mul(Base2Float a, Base2Float b)
    {
        Span<ulong> p = stackalloc ulong[24];
        wordsMultiply(p, a.w, BN, b.w, BN);
        return norm(p, 2 * BN, a.e + b.e, a.neg != b.neg);
    }

    /// <summary>a^2, the same as mul(a, a): the exact square, normalized.</summary>
    internal static Base2Float sqr(Base2Float a)
    {
        Span<ulong> p = stackalloc ulong[24];
        wordsSquare(p, a.w, BN);
        return norm(p, 2 * BN, 2 * a.e, false);
    }

    internal static Base2Float mulw(Base2Float a, ulong m)
    {
        Span<ulong> p = stackalloc ulong[13];
        Span<ulong> mw = stackalloc ulong[1] { m };
        wordsMultiply(p, mw, 1, a.w, BN);
        return norm(p, BN + 1, a.e + 64, a.neg);
    }

    internal static Base2Float divw(Base2Float a, ulong d)
    {
        Span<ulong> q = stackalloc ulong[14];
        ulong r = 0;
        for (int i = BN + 1; i >= 0; i--)
        {
            q[i] = divide128By64(r, (i >= 2) ? a.w[i - 2] : 0, d, out r);
        }
        return norm(q, BN + 2, a.e, a.neg);
    }

    // a / 10^k, k from 0 to 19: divw by 10^k with reciprocal multiplies, no divide
    internal static Base2Float divPow10w(Base2Float a, int k)
    {
        Span<ulong> q = stackalloc ulong[14];
        ulong r = 0;
        for (int i = BN + 1; i >= 0; i--)
        {
            q[i] = udiv128_pow10(r, (i >= 2) ? a.w[i - 2] : 0, k, out r);
        }
        return norm(q, BN + 2, a.e, a.neg);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static Base2Float negate(Base2Float a)
    {
        a.neg = !a.neg;
        return a;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static Base2Float scale(Base2Float a, int n)
    {
        a.e += n;
        return a;
    }

    internal static Base2Float add(Base2Float a, Base2Float b)
    {
        if (isZero(a))
        {
            return b;
        }
        if (isZero(b))
        {
            return a;
        }
        if (a.e < b.e)
        {
            Base2Float t = a;
            a = b;
            b = t;
        }
        if (a.e - b.e > 64 * (BN + 1))
        {
            return a;
        }
        Span<ulong> x = stackalloc ulong[14];
        Span<ulong> y = stackalloc ulong[14];
        Span<ulong> z = stackalloc ulong[14];
        x.Clear();
        y.Clear();
        ulong c = 0;
        for (int i = 0; i < BN; i++)
        {
            x[i + 1] = a.w[i];
            y[i + 1] = b.w[i];
        }
        wordsShiftRight(z, BN + 2, y, BN + 2, a.e - b.e);
        if (a.neg == b.neg)
        {
            for (int i = 0; i < BN + 2; i++)
            {
                x[i] = add64(x[i], z[i], c, out c);
            }
            return norm(x, BN + 2, a.e + 64, a.neg);
        }
        for (int i = 0; i < BN + 2; i++)
        {
            x[i] = sub64(x[i], z[i], c, out c);
        }
        if (c != 0)
        {
            wordsNegate(x, BN + 2);
        }
        return norm(x, BN + 2, a.e + 64, a.neg != (c != 0));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static Base2Float sub(Base2Float a, Base2Float b)
    {
        return add(a, negate(b));
    }

    /// <summary>for |exponent| below 1000</summary>
    internal static double toDouble(Base2Float a)
    {
        double d = Math.ScaleB((double)a.w[BN - 1] + (double)a.w[BN - 2] * TWO_TO_MINUS_64, a.e - 64);
        return a.neg ? -d : d;
    }

    /// <summary>C's frexp: d = m 2^e with |m| in [0.5, 1), or m = d and e = 0 for zero, an
    /// infinity or a NaN.</summary>
    private static double frexp(double d, out int e)
    {
        e = 0;
        if ((d == 0) || !double.IsFinite(d))
        {
            return d;
        }
        long bits = BitConverter.DoubleToInt64Bits(d);
        int biased = (int)((bits >> 52) & 0x7ff);
        if (biased == 0)
        {
            // subnormal: scale into the normal range first
            d *= 18014398509481984.0; // 2^54
            bits = BitConverter.DoubleToInt64Bits(d);
            biased = (int)((bits >> 52) & 0x7ff);
            e = -54;
        }
        e += biased - 1022;
        bits = (bits & ~(0x7ffL << 52)) | (1022L << 52);
        return BitConverter.Int64BitsToDouble(bits);
    }

    internal static Base2Float ofDouble(double d)
    {
        double m = frexp(d, out int e);
        return scale(of((long)Math.ScaleB(m, 53)), e - 53);
    }

    internal static Base2Float inv(Base2Float a)
    {
        int e = a.e;
        a.e = 0;
        Base2Float r = ofDouble(1 / toDouble(a));
        for (int bits = 50; bits < 64 * BN; bits *= 2)
        {
            r = add(r, mul(r, sub(of(1), mul(a, r))));
        }
        return scale(r, -e);
    }

    internal static Base2Float div(Base2Float a, Base2Float b)
    {
        return mul(a, inv(b));
    }

    /// <summary>a * 10^j</summary>
    internal static Base2Float pow10(Base2Float a, int j)
    {
        int n = (j < 0) ? -j : j;
        if (n <= 76)
        {
            for (; n > 0; n -= 19)
            {
                int t = (n < 19) ? n : 19;
                a = (j < 0) ? divPow10w(a, t) : mulw(a, p10lo(t));
            }
            return a;
        }
        Base2Float r = of(1), p = of(10);
        for (; n > 0; n >>= 1)
        {
            if ((n & 1) != 0)
            {
                r = mul(r, p);
            }
            p = sqr(p);
        }
        return (j < 0) ? div(a, r) : mul(a, r);
    }

    /// <summary>a &gt;= 0</summary>
    internal static Base2Float sqrt(Base2Float a)
    {
        if (isZero(a))
        {
            return a;
        }
        int half = a.e >> 1;
        a.e &= 1;
        Base2Float r = ofDouble(1 / Math.Sqrt(toDouble(a)));
        for (int bits = 50; bits < 64 * BN; bits *= 2)
        {
            Base2Float t = sub(of(1), mul(a, sqr(r)));
            r = add(r, scale(mul(r, t), -1));
        }
        return scale(mul(a, r), half);
    }
}
