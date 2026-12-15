// SPDX-License-Identifier: MIT
// Fixed-point exp and ln, for pow (D128PowFixedPoint). Words are least significant
// first. Products keep the high words and drop the rest, so each is low by less than one
// last bit. A port of decimal128-c's FixedPointExpLog.h, copied there from
// decimal128-c-libbid 7180e91 (src/bid_fixed.h and src/bid_explog.h); only expFixed
// differs from libbid: it returns the digits, the exponent and whether the fraction is
// above a half, which the caller rounds, instead of a BID value. f3_sqr and toFixed,
// which pow does not use, are left out.
//
// In C#: unsafe code over ulong pointers, as the C's is over uint64_t pointers; a
// three-word fraction (the C's F3) is a struct of three words, and a 128-bit value (the
// C's u128) a UInt128, whose products are formed from Math.BigMul (multiplyAdd). The
// C's addCarry64 / subBorrow64 are FinalizeTte's add64 / sub64. A function the C gives
// results through pointers returns them through out parameters.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.FinalizeTte;
using static Decimal128.Internal.ElementaryTables;

namespace Decimal128.Internal;

[SkipLocalsInit]
internal static unsafe class FixedPointExpLog
{
    /// A fraction of three words (the C's F3): 192 fraction bits unless said otherwise.
    internal struct F3
    {
        public ulong w0;
        public ulong w1;
        public ulong w2;

        public F3(ulong w0, ulong w1, ulong w2)
        {
            this.w0 = w0;
            this.w1 = w1;
            this.w2 = w2;
        }
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static UInt128 u128_of(ulong hi, ulong lo)
    {
        return new UInt128(hi, lo);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong low64(UInt128 a)
    {
        return (ulong)a;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong high64(UInt128 a)
    {
        return (ulong)(a >> 64);
    }

    /// 10^k for k from 0 to 38
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static UInt128 fixed_ten(int k)
    {
        return u128_of(p10hi(k), p10lo(k));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static UInt128 ten33()
    {
        return u128_of(p10hi(33), p10lo(33));
    }

    /// multiplyAdd returns the high word of a * b + c + d, which fits in 128 bits, and its
    /// low word in lo (the C's (u128)a * b + c + d).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong multiplyAdd(ulong a, ulong b, ulong c, ulong d, out ulong lo)
    {
        ulong hi = Math.BigMul(a, b, out ulong l);
        l += c;
        hi += (l < c) ? 1UL : 0UL;
        l += d;
        hi += (l < d) ? 1UL : 0UL;
        lo = l;
        return hi;
    }

    /// The product a * b of two words as a UInt128 (the C's (u128)a * b).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static UInt128 multiplyWide(ulong a, ulong b)
    {
        ulong hi = Math.BigMul(a, b, out ulong lo);
        return new UInt128(hi, lo);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static F3 f3_load(ulong* p)
    {
        return new F3(p[0], p[1], p[2]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static UInt128 f3_top(ulong* p)
    {
        return u128_of(p[2], p[1]);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static F3 f3_of(UInt128 a)
    {
        return new F3(0, low64(a), high64(a));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static F3 f3_add(F3 a, F3 b, out ulong carry)
    {
        ulong c;
        ulong r0 = add64(a.w0, b.w0, 0, out c);
        ulong r1 = add64(a.w1, b.w1, c, out c);
        ulong r2 = add64(a.w2, b.w2, c, out carry);
        return new F3(r0, r1, r2);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static F3 f3_sub(F3 a, F3 b)
    {
        ulong c;
        ulong r0 = sub64(a.w0, b.w0, 0, out c);
        ulong r1 = sub64(a.w1, b.w1, c, out c);
        ulong r2 = sub64(a.w2, b.w2, c, out _);
        return new F3(r0, r1, r2);
    }

    /// The high 192 bits of a * b.
    private static F3 f3_mul(F3 a, F3 b)
    {
        ulong c, r1, r2, r3, r4, lo;
        ulong t = Math.BigMul(a.w0, b.w0, out _);
        t = multiplyAdd(a.w0, b.w1, t, 0, out r1);
        r3 = multiplyAdd(a.w0, b.w2, t, 0, out r2);
        c = multiplyAdd(a.w1, b.w0, r1, 0, out _);
        c = multiplyAdd(a.w1, b.w1, r2, c, out r2);
        r4 = multiplyAdd(a.w1, b.w2, r3, c, out r3);
        c = multiplyAdd(a.w2, b.w0, r2, 0, out _);
        c = multiplyAdd(a.w2, b.w1, r3, c, out r3);
        ulong hi = multiplyAdd(a.w2, b.w2, r4, c, out lo);
        return new F3(r3, lo, hi);
    }

    /// The high 128 bits of a * b.
    private static UInt128 mulhi128(UInt128 a, UInt128 b)
    {
        ulong a0 = low64(a), a1 = high64(a), b0 = low64(b), b1 = high64(b);
        UInt128 x = multiplyWide(a0, b1), y = multiplyWide(a1, b0);
        UInt128 m = (UInt128)high64(multiplyWide(a0, b0)) + low64(x) + low64(y);
        return multiplyWide(a1, b1) + high64(x) + high64(y) + high64(m);
    }

    /// r[0 .. na+nb) = a * b. The first row is stored, not added, so r needs no clearing.
    internal static void words_mul(ulong* r, ulong* a, int na, ulong* b, int nb)
    {
        ulong c = 0;
        ulong ai = a[0];
        for (int j = 0; j < nb; j++)
        {
            c = multiplyAdd(ai, b[j], c, 0, out r[j]);
        }
        r[nb] = c;
        for (int i = 1; i < na; i++)
        {
            c = 0;
            ai = a[i];
            ulong* ri = r + i;
            for (int j = 0; j < nb; j++)
            {
                c = multiplyAdd(ai, b[j], ri[j], c, out ri[j]);
            }
            ri[nb] = c;
        }
    }

    /// r[0 .. n) = a[0 .. na) >> s
    internal static void words_shr(ulong* r, int n, ulong* a, int na, int s)
    {
        int ws = s >> 6, bs = s & 63;
        for (int i = 0; i < n; i++)
        {
            ulong lo = (i + ws < na) ? a[i + ws] : 0, hi = (i + ws + 1 < na) ? a[i + ws + 1] : 0;
            r[i] = (bs == 0) ? lo : ((lo >> bs) | (hi << (64 - bs)));
        }
    }

    internal static void words_negate(ulong* a, int n)
    {
        ulong b = 0;
        for (int i = 0; i < n; i++)
        {
            a[i] = sub64(0, a[i], b, out b);
        }
    }

    /// c * 10^q for c < 10^34 and -80 <= q < 0, as p / 2^(the return value).
    private static int words_decimal(ulong* p, UInt128 c, int q)
    {
        int j = (15 - q) >> 4;
        ulong m = p10lo(16 * j + q);
        ulong* cw = stackalloc ulong[3];
        ulong t = multiplyAdd(low64(c), m, 0, 0, out cw[0]);
        cw[2] = multiplyAdd(high64(c), m, t, 0, out cw[1]);
        words_mul(p, cw, 3, FIXED_P10 + 4 * j, 4);
        return FIXED_P10_SHIFT[j];
    }

    /// e^x for |x| = o, at most 14200, as y 10^k: y has 188 fraction bits, its error is
    /// below 6 of the last, and it is 1 or a last bit less, to 10. False, never in practice,
    /// when r is not below ln 10 as computed.
    private static bool expCore(ulong* o, bool neg, out F3 yOut, out int kOut)
    {
        yOut = default;
        kOut = 0;
        ulong* f = o;
        long whole = (long)o[4];
        if (neg)
        { // x, rounded down
            whole = -whole - (((f[0] | f[1] | f[2] | f[3]) != 0) ? 1L : 0L);
            words_negate(f, 4);
        }
        // k, then r in [0, ln 10). The estimate of k is off by at most 1.
        double t = ((double)whole + (double)f[3] * TWO_TO_THE_MINUS_64) * 0.43429448190325182765;
        long k = (long)t;
        k -= ((double)k > t) ? 1L : 0L;
        ulong ak = (ulong)((k < 0) ? -k : k), b = 0;
        ulong* kl = stackalloc ulong[5];
        ulong* r = stackalloc ulong[4];
        words_mul(kl, &ak, 1, FIXED_LN10, 4);
        long ki = (long)(2 * ak + kl[4]);
        if (k >= 0)
        {
            for (int i = 0; i < 4; i++)
            {
                r[i] = sub64(f[i], kl[i], b, out b);
            }
            whole -= ki + (long)b;
        }
        else
        {
            for (int i = 0; i < 4; i++)
            {
                r[i] = add64(f[i], kl[i], b, out b);
            }
            whole += ki + (long)b;
        }
        if (whole < 0)
        {
            k--;
            b = 0;
            for (int i = 0; i < 4; i++)
            {
                r[i] = add64(r[i], FIXED_LN10[i], b, out b);
            }
            whole += 2 + (long)b;
        }
        else if ((whole > 2) || ((whole == 2) && (r[3] > FIXED_LN10[3])))
        {
            k++;
            b = 0;
            for (int i = 0; i < 4; i++)
            {
                r[i] = sub64(r[i], FIXED_LN10[i], b, out b);
            }
            whole -= 2 + (long)b;
        }
        // r = i1/4 + i2/32 + i3/256 + s, the s < 2^-8 being low by at most 1.1 last bits
        uint i1 = ((uint)whole << 2) | (uint)(r[3] >> 62);
        uint i2 = (uint)(r[3] >> 59) & 7, i3 = (uint)(r[3] >> 56) & 7;
        if (i1 > 9)
        {
            return false;
        }
        F3 s = new F3(r[1], r[2], r[3] & ((1UL << 56) - 1));
        // e = e^s - 1 = s + s^2 (1/2! + s/3! + ... + s^18/20!). The high terms need 128 bits.
        UInt128 s2 = u128_of(s.w2, s.w1), h = f3_top(FIXED_FACT + 3 * 20);
        for (int n = 19; n >= 9; n--)
        {
            h = f3_top(FIXED_FACT + 3 * n) + mulhi128(h, s2);
        }
        F3 p = f3_of(h);
        for (int n = 8; n >= 2; n--)
        {
            p = f3_add(f3_load(FIXED_FACT + 3 * n), f3_mul(p, s), out _);
        }
        F3 e = f3_add(s, f3_mul(f3_mul(s, s), p), out _);
        // Last bits of error, all told: e below 2.7, m below 4.5 (2^-192); a below 1.9, and
        // y below 6 (2^-188). Times 10^33, that is below 2^-75 of a unit in the last place.
        F3 m = f3_load(EXP_T3 + 3 * i3);
        m = f3_add(f3_add(m, e, out _), f3_mul(m, e), out _);
        F3 a = f3_load(EXP_T1 + 3 * i1);
        a = f3_add(a, f3_mul(a, f3_load(EXP_T2 + 3 * i2)), out _);
        yOut = f3_add(a, f3_mul(a, m), out _);
        kOut = (int)k;
        return true;
    }

    /// 2^-64, the C's 0x1p-64.
    private const double TWO_TO_THE_MINUS_64 = 5.42101086242752217003726400434970855712890625E-20;

    /// The same times 10^n or, when less1, minus 1, as its 34 digits z * 10^e10 and whether
    /// the fraction after z is above a half; the error is below 2^-window of a unit, and
    /// with less1 the result is above 10^33. False when that does not decide the rounding,
    /// or near the ends of the range.
    internal static bool expFixed(ulong* o, bool neg, int n, bool less1, int window, out UInt128 zOut,
                                  out bool aboveHalf, out int e10Out)
    {
        zOut = UInt128.Zero;
        aboveHalf = false;
        e10Out = 0;
        F3 y;
        int k;
        if (!expCore(o, neg, out y, out k))
        {
            return false;
        }
        ulong* ten = stackalloc ulong[2];
        ulong* w = stackalloc ulong[5];
        ulong* yw = stackalloc ulong[3];
        ten[0] = p10lo(33);
        ten[1] = p10hi(33);
        yw[0] = y.w0;
        yw[1] = y.w1;
        yw[2] = y.w2;
        words_mul(w, yw, 3, ten, 2);
        UInt128 z = u128_of((w[3] >> 60) | (w[4] << 4), (w[2] >> 60) | (w[3] << 4));
        UInt128 fr = u128_of((w[2] << 4) | (w[1] >> 60), (w[1] << 4) | (w[0] >> 60));
        if (less1)
        {
            UInt128 one = UInt128.Zero; // in the last of 128 fraction bits
            if (k == 33)
            {
                z--;
            }
            else if (k - 33 <= 38)
            {
                one = UInt128.MaxValue / fixed_ten(k - 33);
            }
            z -= (fr < one) ? UInt128.One : UInt128.Zero;
            fr -= one;
        }
        UInt128 gap = UInt128.One << (128 - window), half = UInt128.One << 127;
        if ((fr + gap < 2 * gap) || (fr - half + gap < 2 * gap))
        {
            return false;
        }
        // The last exponent in range is left out, for rounding up to the next.
        int e10 = k + n - 33;
        if ((z < ten33()) || (z >= 10 * ten33()) || (e10 < -6176) || (e10 > 6110))
        {
            return false;
        }
        zOut = z;
        aboveHalf = fr >= half;
        e10Out = e10;
        return true;
    }

    /// s += f
    private static void addFraction(ulong* s, ulong* f)
    {
        ulong b = 0;
        for (int i = 0; i < 3; i++)
        {
            s[i] = add64(s[i], f[i], b, out b);
        }
        s[3] += b;
    }

    /// s += k (whole + f / 2^256), to within a last bit
    internal static void addMultiple(ulong* s, ulong* f, ulong whole, int k)
    {
        ulong a = (ulong)((k < 0) ? -k : k), b = 0;
        ulong* p = stackalloc ulong[5];
        words_mul(p, &a, 1, f, 4);
        p[4] += whole * a;
        if (k >= 0)
        {
            for (int i = 0; i < 4; i++)
            {
                s[i] = add64(s[i], p[i + 1], b, out b);
            }
        }
        else
        {
            for (int i = 0; i < 4; i++)
            {
                s[i] = sub64(s[i], p[i + 1], b, out b);
            }
        }
    }

    /// v = (1 + v) a / 2^bits - 1, exactly, with a / 2^bits just above 1 / (1 + v)
    private static void shrink(ulong* v, ulong a, int bits)
    {
        ulong* w = stackalloc ulong[4];
        words_mul(w, &a, 1, v, 3);
        w[3] += a;
        for (int i = 0; i < 3; i++)
        {
            v[i] = (w[i] >> bits) | (w[i + 1] << (64 - bits));
        }
    }

    /// s += ln(1 + v), to within 3 last bits. It overwrites v.
    internal static void lnCore(ulong* v, ulong* s)
    {
        int i = (int)(v[2] >> 61);
        addFraction(s, LOG_T1 + 3 * i);
        shrink(v, LOG_A1[i], 6);
        i = (int)(v[2] >> 58);
        addFraction(s, LOG_T2 + 3 * i);
        shrink(v, LOG_A2[i], 9);
        i = (int)(v[2] >> 55);
        addFraction(s, LOG_T3 + 3 * i);
        shrink(v, LOG_A3[i], 12);
        // ln(1 + z) = z - z^2 (1/2 - z/3 + ... - z^23/25). The high terms need 128 bits.
        F3 z = f3_load(v);
        UInt128 z2 = u128_of(z.w2, z.w1), h = f3_top(FIXED_INV + 3 * 25);
        for (int n = 24; n >= 9; n--)
        {
            h = f3_top(FIXED_INV + 3 * n) - mulhi128(h, z2);
        }
        F3 p = f3_of(h);
        for (int n = 8; n >= 2; n--)
        {
            p = f3_sub(f3_load(FIXED_INV + 3 * n), f3_mul(p, z));
        }
        F3 l = f3_sub(z, f3_mul(f3_mul(z, z), p));
        ulong* lw = stackalloc ulong[3];
        lw[0] = l.w0;
        lw[1] = l.w1;
        lw[2] = l.w2;
        addFraction(s, lw);
    }

    /// |ln(1 + d * 10^q)| or, when neg, |ln(1 - d * 10^q)|, as m / 2^(the return value), for
    /// d * 10^q below 2^-16. The error is below 2^-187 of it.
    internal static int lnNear1(UInt128 d, int q, bool neg, ulong* m)
    {
        ulong* p = stackalloc ulong[7];
        int sh = words_decimal(p, d, q), top = 6;
        while (p[top] == 0)
        {
            top--;
        }
        int cut = 64 * top + bitLen_u64(p[top]) - 192;
        ulong* zw = stackalloc ulong[3];
        ulong* fw = stackalloc ulong[3];
        // |x - 1| = z / 2^(192 + g), and the same as a fraction
        words_shr(zw, 3, p, 7, cut);
        int g = sh - cut - 192;
        words_shr(fw, 3, zw, 3, g);
        F3 z = f3_load(zw), f = f3_load(fw);
        F3 h = f3_load(FIXED_INV + 3 * 13);
        ulong carry = 0;
        for (int n = 12; n >= 2; n--)
        {
            F3 tn = f3_mul(h, f);
            h = neg ? f3_add(f3_load(FIXED_INV + 3 * n), tn, out carry) : f3_sub(f3_load(FIXED_INV + 3 * n), tn);
        }
        F3 t = f3_mul(z, f3_mul(f, h));
        carry = 0;
        F3 y = neg ? f3_add(z, t, out carry) : f3_sub(z, t);
        m[0] = y.w0;
        m[1] = y.w1;
        m[2] = y.w2;
        m[3] = carry;
        return 192 + g;
    }
}
