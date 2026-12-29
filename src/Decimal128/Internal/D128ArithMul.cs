// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// IEEE 754 multiply and square. `d128_multiply_rnd_ctxnull` is the general body; the
// `_rnd` and `_ctx` forms are thin specializations of it (rounding/ctx folded in). The
// bare `_tte` multiply has its own compact entry and one-frame wide path
// (d128_multiply_slow_tte); `d128_square_tte` is the general body at ties to even. Fast/slow split (as in add): the fast entry carries the cheap 64x64
// compact-product guard inline and tail-calls the slow entry
// `d128_multiply_slow_rnd_ctxnull` for every other case. The slow entry does the full
// 128x128->256 product (with its own fits-in-112 early-out before finalize), plus the
// FNZ and non-finite cases. Square's fast entry carries an x^2-specialized guard and
// tail-calls the same slow entry.
//
// In C#: the fast entry is AggressiveInlining, so it collapses into the caller; the
// slow entry is NoInlining.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.U256Mul;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.RoundOps;
using static Decimal128.Internal.D128NextUpDown;
using static Decimal128.Internal.context;
using static Decimal128.Internal.FinalizeTte;
using static Decimal128.Internal.PrimitiveTables;
using static Decimal128.Internal.Round05Up;

namespace Decimal128.Internal;

internal static class D128ArithMul
{
    // The ties-to-even multiply without a context. The compact product (both coefficients
    // one word, the 64x64 product below 2^112, the exponent sum in [-4096, 4095]) is three
    // tests folded into one, without a branch, with the sign XORed in place; everything
    // else goes to d128_multiply_slow_tte. Go writes both into one frame; C# keeps the
    // compact product inline in the caller, as its other fast entries do
    // (GoUbdKernelGapWorkOrder.md L1, C's measurement).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_multiply_tte(d128 x, d128 y)
    {
        ulong ph = Math.BigMul((ulong)x.ubdLo64, (ulong)y.ubdLo64, out ulong pl);
        int prodQExp = d128.d128_qExp(x) + d128.d128_qExp(y);
        if (((((ulong)(x.ubdHi64 | y.ubdHi64)) << 15) | (ph >> 48) | ((ulong)(long)(prodQExp + 4096) >> 13)) == 0)
        {
            // The sign is the XOR of the operands' sign bits (bit 49), taken in place.
            return new d128((long)pl, ((long)prodQExp << 50) | ((x.ubdHi64 ^ y.ubdHi64) & (1L << 49)) | (long)ph);
        }
        return d128_multiply_slow_tte(x, y);
    }

    // d128_multiply_slow_tte is the ties-to-even multiply without a context past the
    // compact product (d128_multiply_tte), in one frame: the 128x128 product and its
    // rounding. The general rounding (finalize_256_ctxnull: a digit count, a reciprocal
    // division that classifies the discarded digits as a residue, then roundAndPack)
    // serves every rounding mode and the context flags; ties to even without a context
    // needs neither. Half of the divisor is added first, so the rounded quotient is the
    // truncated one, and a tie is exactly a zero remainder, whose quotient is made even.
    // Anything that is not a plain finite result in range (a special operand, an exponent
    // that overflows or reaches the subnormal range) goes to
    // d128_multiply_slow_rnd_ctxnull, which gives the same value there and handles those.
    // GoUbdKernelGapWorkOrder.md L1.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static d128 d128_multiply_slow_tte(d128 x, d128 y)
    {
        if (!d128.d128_bothFinite(x, y))
        {
            return d128_multiply_slow_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);
        }
        long signBit = (x.ubdHi64 ^ y.ubdHi64) & (1L << 49); // the product's sign, at bit 49
        int qExp = d128.d128_qExp(x) + d128.d128_qExp(y);    // the product's exponent

        // The product, four words.
        ulong x0 = (ulong)x.ubdLo64, x1 = (ulong)d128.d128_hi49(x);
        ulong y0 = (ulong)y.ubdLo64, y1 = (ulong)d128.d128_hi49(y);
        ulong g00 = mul64(out ulong p0, x0, y0);
        ulong g01 = mul64(out ulong f01, x0, y1);
        ulong g10 = mul64(out ulong f10, x1, y0);
        ulong g11 = mul64(out ulong f11, x1, y1);
        ulong p1 = add64(out ulong k1, g00, f01, 0);
        p1 = add64(out ulong k2, p1, f10, 0);
        ulong p2 = add64(out k1, g01, g10, k1);
        p2 = add64(out k2, p2, f11, k2);
        ulong p3 = g11 + k1 + k2;

        // The digits of p, by the bit length and a borrow compare.
        int j = digitLen_u256(p0, p1, p2, p3) - 34;
        if (j <= 0)
        {
            // Fewer than 35 digits: exact.
            if (qExp < -6176 || qExp > 6111)
            {
                return d128_multiply_slow_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);
            }
            return new d128((long)p0, ((long)qExp << 50) | signBit | (long)p1);
        }
        if (qExp + j < -6176)
        {
            // The subnormal range removes more digits than the precision does.
            return d128_multiply_slow_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);
        }

        // Biased by half of d = 10^j.
        ulong d0 = p10lo(j), d1 = p10hi(j);
        p0 = add64(out ulong c, p0, (d0 >> 1) | (d1 << 63), 0);
        p1 = add64(out c, p1, d1 >> 1, c);
        p2 = add64(out c, p2, 0, c);
        p3 += c;

        // a = floor(p / 2^s), below 2^127.
        int s = recip10_128_s(j & 63);
        ulong w0 = (s >= 64) ? p1 : p0;
        ulong w1 = (s >= 64) ? p2 : p1;
        ulong w2 = (s >= 64) ? p3 : p2;
        int sh = s & 63;
        ulong a0 = (w0 >> sh) | shl64(w1, 64 - sh);
        ulong a1 = (w1 >> sh) | shl64(w2, 64 - sh);

        // qe = floor(a * m / 2^128).
        ulong m0 = recip10_128_m((j << 1) & 127);
        ulong m1 = recip10_128_m(((j << 1) | 1) & 127);
        ulong h00 = mul64(out _, a0, m0);
        ulong h01 = mul64(out ulong l01, a0, m1);
        ulong h10 = mul64(out ulong l10, a1, m0);
        ulong h11 = mul64(out ulong l11, a1, m1);
        ulong mid = add64(out ulong c1, h00, l01, 0);
        add64(out ulong c2, mid, l10, 0);
        ulong q0 = add64(out c1, h01, h10, c1);
        q0 = add64(out c2, q0, l11, c2);
        ulong q1 = h11 + c1 + c2;

        // r = p - qe * d, exact in 128 bits; one correction when r >= d.
        ulong rh = mul64(out ulong rl, q0, d0);
        rh += q0 * d1 + q1 * d0;
        rl = sub64(out c, p0, rl, 0);
        rh = sub64(out _, p1, rh, c);
        sub64(out ulong lt, rl, d0, 0);
        sub64(out lt, rh, d1, lt);
        ulong ge = lt ^ 1; // 1 when r >= d
        q0 = add64(out c, q0, ge, 0);
        q1 += c;
        rl = sub64(out c, rl, d0 & (0 - ge), 0);
        rh = sub64(out _, rh, d1 & (0 - ge), c);
        if ((rl | rh) == 0)
        {
            q0 &= ~1UL; // a tie: the even neighbour
        }

        int exp = qExp + j;
        if (q0 == p10lo(34) && q1 == p10hi(34))
        {
            // Rounded up to 10^34: one digit too many.
            q0 = p10lo(33);
            q1 = p10hi(33);
            exp = exp + 1;
        }
        if (exp > 6111)
        {
            return d128_multiply_slow_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);
        }
        return new d128((long)q0, ((long)exp << 50) | signBit | (long)q1);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_multiply_rnd(d128 x, d128 y, Round rnd)
    {
        return d128_multiply_rnd_ctxnull(x, y, rnd, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_multiply_ctx(d128 x, d128 y, context ctx)
    {
        return d128_multiply_rnd_ctxnull(x, y, ctx.round, ctx);
    }

    // Fast entry: both coefficients fit in 64 bits, the exponent sum is in range,
    // and the 64*64 product fits in 112 bits (a canonical coefficient): returns
    // directly, no rounding, no flags. Every other case tail-calls the out-of-line
    // d128_multiply_slow_rnd_ctxnull.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_multiply_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        // ubdHi64 is [ qExp:14 | sign:1 | coeffHi:49 ]; a 15-bit left shift drops
        // sign+qExp, so the OR is zero iff both coeffHi49 fields are zero (both
        // coefficients fit in 64 bits) -> no per-operand mask needed.
        long allHiBits = (x.ubdHi64 | y.ubdHi64) << 15;
        int prodQExp = d128.d128_qExp(x) + d128.d128_qExp(y);
        if (allHiBits == 0 && prodQExp >= -6176 && prodQExp <= 6111)
        {
            bool prodSignFlag = d128.d128_signFlag(x) != d128.d128_signFlag(y);
            U128 prod = mul_128_64x64(x.ubdLo64, y.ubdLo64);
            if (ushr_64_64(prod.dw1, 48) == 0)
            {
                return d128.d128Pack(prodSignFlag, prodQExp, prod.dw0, prod.dw1);
            }
        }
        if (rounding == Round.ROUND_TIES_TO_EVEN && ctxnull == null)
        {
            // A caller whose rounding direction is a variable: ties to even without a
            // context takes d128_multiply_tte's wide product. The test above takes every
            // product d128_multiply_tte's own test does, so it need not be repeated.
            return d128_multiply_slow_tte(x, y);
        }
        if (rounding == Round.ROUND_05_UP)
        {
            // Checked here, not in the slow entry, so that entry stays as it was.
            return d128_multiply05Up_ctxnull(x, y, ctxnull);
        }
        return d128_multiply_slow_rnd_ctxnull(x, y, rounding, ctxnull);
    }

    // Slow entry: the wide 128*128->256 product (with its own fits-in-112
    // early-out before finalize), plus the zero and non-finite cases. Kept out of
    // line so the fast entry stays small; square's fast entry also tail-calls
    // it.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static d128 d128_multiply_slow_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        long xHi49 = d128.d128_hi49(x);
        long yHi49 = d128.d128_hi49(y);
        U256 prod = mulProduct_256(x.ubdLo64, xHi49, y.ubdLo64, yHi49);
        long hi49Sum = xHi49 + yHi49;
        int prodQExp = d128.d128_qExp(x) + d128.d128_qExp(y);
        bool prodSignFlag = d128.d128_signFlag(x) != d128.d128_signFlag(y);
        if (ushr_64_64(hi49Sum, 48) == 0 && prodQExp >= -6176 && prodQExp <= 6111 &&
            (prod.dw3 | prod.dw2) == 0 && ushr_64_64(prod.dw1, 48) == 0)
        {
            // Secondary fast return: coefficients too wide for the 64×64 guard,
            // but the full product still fits in 112 bits canonical -> skip finalize.
            U128 lo = new U128(prod.lo);
            return d128.d128Pack(prodSignFlag, prodQExp, lo.dw0, lo.dw1);
        }
        if (d128.d128_bothFinite(x, y))
        {
            // Reuse the product already computed above (no recompute) and round.
            return finalize_256_ctxnull(prodSignFlag, prodQExp, prod, Residue.RESIDUE_EXACT, rounding, ctxnull);
        }
        if (d128.d128_isNaN(x) || d128.d128_isNaN(y))
        {
            return ctxNanOperand2_ctxnull(ctxnull, x, y);
        }
        verify("", d128.d128_isInfinite(x) || d128.d128_isInfinite(y));
        if ((d128.d128_isInfinite(x) && d128.d128_isZero(y)) || (d128.d128_isInfinite(y) && d128.d128_isZero(x)))
        {
            return ctxSignalInvalidOperation_ctxnull(ctxnull, InvalidCause.INVALID_CAUSE_MUL_ZERO_BY_INFINITY, d128.D128_QNAN0);
        }
        return d128.d128_infinity(prodSignFlag);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_square_tte(d128 x)
    {
        return d128_square_rnd_ctxnull(x, Round.ROUND_TIES_TO_EVEN, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_square_rnd(d128 x, Round rnd)
    {
        return d128_square_rnd_ctxnull(x, rnd, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_square_ctx(d128 x, context ctx)
    {
        return d128_square_rnd_ctxnull(x, ctx.round, ctx);
    }

    // Square: x*x. The fast entry carries a square-specialized compact guard (one
    // operand to check; the sign is always non-negative) and tail-calls the
    // multiply slow entry for everything else.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_square_rnd_ctxnull(d128 x, Round rounding, context? ctxnull)
    {
        // See d128_multiply_rnd_ctxnull: the 15-bit left shift drops sign+qExp, so
        // this is zero iff x's coeffHi49 is zero (x fits in 64 bits).
        long allHiBits = x.ubdHi64 << 15;
        int xQ = d128.d128_qExp(x);
        int prodQExp = xQ + xQ;
        if (allHiBits == 0 && prodQExp >= -6176 && prodQExp <= 6111)
        {
            U128 prod = mul_128_64x64(x.ubdLo64, x.ubdLo64);
            if (ushr_64_64(prod.dw1, 48) == 0)
            {
                return d128.d128Pack(false, prodQExp, prod.dw0, prod.dw1); // a square is always non-negative
            }
        }
        if (rounding == Round.ROUND_05_UP)
        {
            // Checked here, not in the slow entry, so that entry stays as it was.
            return d128_multiply05Up_ctxnull(x, x, ctxnull);
        }
        return d128_multiply_slow_rnd_ctxnull(x, x, rounding, ctxnull);
    }

    // Full 128×128->256 coefficient product, dispatching to the narrower 128×64
    // kernel when one operand fits in 64 bits (high half zero). On the multiply
    // bands at most one operand can exceed 64 bits (two >64-bit operands imply a
    // >38-digit product = XP, still handled here), so this halves the partial-
    // product count for the common wide×narrow case. The returned U256 is
    // bit-identical to mul_256_128x128 for every input — a pure dispatch, no
    // behavioral change.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static U256 mulProduct_256(long xLo, long xHi, long yLo, long yHi)
    {
        if (yHi == 0)
        {
            return mul_256_128x64(U128Arith.fromLoHi_128_64x64(xLo, xHi), (ulong)yLo);
        }
        if (xHi == 0)
        {
            return mul_256_128x64(U128Arith.fromLoHi_128_64x64(yLo, yHi), (ulong)xLo);
        }
        return mul_256_128x128(xLo, xHi, yLo, yHi);
    }

    // The round-05up route for multiply (Round05Up.cs): toward zero, then fix the last
    // digit.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static d128 d128_multiply05Up_ctxnull(d128 x, d128 y, context? ctxnull)
    {
        context tz = newContextRound(Round.ROUND_TOWARD_ZERO);
        d128 t = d128_multiply_slow_rnd_ctxnull(x, y, Round.ROUND_TOWARD_ZERO, tz);
        return round05Up_finish_ctxnull(t, tz.flags, ctxnull);
    }
}
