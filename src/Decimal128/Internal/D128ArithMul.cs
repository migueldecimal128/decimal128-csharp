// Multiply and square. d128_multiply_rnd_ctxnull is the general body; the bare
// _tte forms keep a cheaper 64×64 fast-path prologue. A square forwards to
// multiply (x·x), inheriting the same fast path and finalization.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Sign;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.U256Mul;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.context;

namespace Decimal128.Internal;

internal static class D128ArithMul
{
    public static d128 d128_multiply_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        long xHi49 = d128.d128_hi49(x);
        long yHi49 = d128.d128_hi49(y);
        U256 prod = mul_256_128x128(x.ubdLo64, xHi49, y.ubdLo64, yHi49);
        long hi49Sum = xHi49 + yHi49;
        int prodQExp = d128.d128_qExp(x) + d128.d128_qExp(y);
        bool prodSignFlag = d128.d128_signFlag(x) != d128.d128_signFlag(y);
        if (ushr_64_64(hi49Sum, 48) == 0 && prodQExp >= -6176 && prodQExp <= 6111 &&
            (prod.dw3 | prod.dw2) == 0 && ushr_64_64(prod.dw1, 48) == 0)
        {
            U128 lo = new U128(prod.lo);
            return d128.d128Pack(prodSignFlag, prodQExp, lo.dw0, lo.dw1);
        }
        if (d128.bothFinite(x, y))
        {
            return mulFnzFnz_rnd_ctxnull(x, y, rounding, ctxnull);
        }
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            return ctxNanOperand2_ctxnull(ctxnull, x, y);
        }
        verify("", d128.d128_isINF(x) || d128.d128_isINF(y));
        if ((d128.d128_isINF(x) && d128.d128_isZER(y)) || (d128.d128_isINF(y) && d128.d128_isZER(x)))
        {
            return ctxSignalInvalidOperation_ctxnull(ctxnull, InvalidCause.CAUSE_MUL_ZERO_BY_INFINITY);
        }
        return d128.d128_infinity(prodSignFlag);
    }

    public static d128 d128_multiply_tte(d128 x, d128 y)
    {
        U128 x128 = d128.d128_u128(x);
        U128 y128 = d128.d128_u128(y);
        long allHiBits = x128.dw1 | y128.dw1;
        int prodQExp = d128.d128_qExp(x) + d128.d128_qExp(y);
        if (allHiBits == 0 && prodQExp >= -6176 && prodQExp <= 6111)
        {
            bool prodSignFlag = d128.d128_signFlag(x) != d128.d128_signFlag(y);
            U128 prod = mul_128_64x64(x128.dw0, y128.dw0);
            if (ushr_64_64(prod.dw1, 48) == 0)
            {
                return d128.d128Pack(prodSignFlag, prodQExp, prod.dw0, prod.dw1);
            }
        }
        return d128_multiply_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_multiply_rnd(d128 x, d128 y, Round rnd) => d128_multiply_rnd_ctxnull(x, y, rnd, null);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_multiply_ctx(d128 x, d128 y, context ctx) => d128_multiply_rnd_ctxnull(x, y, ctx.round, ctx);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_square_rnd_ctxnull(d128 x, Round rounding, context? ctxnull)
    {
        return d128_multiply_rnd_ctxnull(x, x, rounding, ctxnull);
    }

    public static d128 d128_square_tte(d128 x)
    {
        U128 x128 = d128.d128_u128(x);
        int xQ = d128.d128_qExp(x);
        int prodQExp = xQ + xQ;
        if (x128.dw1 == 0 && prodQExp >= -6176 && prodQExp <= 6111)
        {
            U128 prod = mul_128_64x64(x128.dw0, x128.dw0);
            if (ushr_64_64(prod.dw1, 48) == 0)
            {
                return d128.d128Pack(false, prodQExp, prod.dw0, prod.dw1); // a square is non-negative
            }
        }
        return d128_multiply_rnd_ctxnull(x, x, Round.ROUND_TIES_TO_EVEN, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_square_rnd(d128 x, Round rnd) => d128_multiply_rnd_ctxnull(x, x, rnd, null);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_square_ctx(d128 x, context ctx) => d128_multiply_rnd_ctxnull(x, x, ctx.round, ctx);

    private static d128 mulFnzFnz_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        U256 prod = mul_256_128x128(x.ubdLo64, d128.d128_hi49(x), y.ubdLo64, d128.d128_hi49(y));
        bool prodSign = d128.d128_signFlag(x) != d128.d128_signFlag(y);
        int prodQExp = d128.d128_qExp(x) + d128.d128_qExp(y);
        return finalize_256_ctxnull(prodSign, prodQExp, prod, Residue.EXACT, rounding, ctxnull);
    }
}
