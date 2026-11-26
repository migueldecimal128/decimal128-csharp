// IEEE 754 multiply and square. `d128_multiply_rnd_ctxnull` is the general body; the
// `_tte` (bare), `_rnd`, and `_ctx` forms are thin specializations of it (rounding/ctx
// folded in). Fast/slow split (as in add): the fast entry carries the cheap 64x64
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

namespace Decimal128.Internal;

internal static class D128ArithMul
{
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_multiply_tte(d128 x, d128 y)
    {
        return d128_multiply_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_multiply_rnd(d128 x, d128 y, Round rnd)
    {
        return d128_multiply_rnd_ctxnull(x, y, rnd, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_multiply_ctx(d128 x, d128 y, context ctx)
    {
        return d128_multiply_rnd_ctxnull(x, y, ctx.round, ctx);
    }

    // Fast entry: both coefficients fit in 64 bits, the exponent sum is in range,
    // and the 64*64 product fits in 112 bits (a canonical coefficient): returns
    // directly, no rounding, no flags. Every other case tail-calls the out-of-line
    // d128_multiply_slow_rnd_ctxnull.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_multiply_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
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
        if (d128.bothFinite(x, y))
        {
            // Reuse the product already computed above (no recompute) and round.
            return finalize_256_ctxnull(prodSignFlag, prodQExp, prod, Residue.EXACT, rounding, ctxnull);
        }
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            return ctxNanOperand2_ctxnull(ctxnull, x, y);
        }
        verify("", d128.d128_isINF(x) || d128.d128_isINF(y));
        if ((d128.d128_isINF(x) && d128.d128_isZER(y)) || (d128.d128_isINF(y) && d128.d128_isZER(x)))
        {
            return ctxSignalInvalidOperation_ctxnull(ctxnull, InvalidCause.CAUSE_MUL_ZERO_BY_INFINITY, d128.D128_QNAN0);
        }
        return d128.d128_infinity(prodSignFlag);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_square_tte(d128 x)
    {
        return d128_square_rnd_ctxnull(x, Round.ROUND_TIES_TO_EVEN, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_square_rnd(d128 x, Round rnd)
    {
        return d128_square_rnd_ctxnull(x, rnd, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_square_ctx(d128 x, context ctx)
    {
        return d128_square_rnd_ctxnull(x, ctx.round, ctx);
    }

    // Square: x*x. The fast entry carries a square-specialized compact guard (one
    // operand to check; the sign is always non-negative) and tail-calls the
    // multiply slow entry for everything else.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_square_rnd_ctxnull(d128 x, Round rounding, context? ctxnull)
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
}
