// Subtract. The general body (d128_subtract_rnd_ctxnull) underlies the
// _tte/_rnd/_ctx forms. Aligned same-exponent subtracts take a flag-free fast
// path; otherwise subtract negates y and delegates to add's FNZ×FNZ helper
// (subtract(x,y) = add(x, negate(y)) for the aligned magnitude-add subcase).

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Sign;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.U256AddSub;
using static Decimal128.Internal.CalcBitLenDigitLen;
using static Decimal128.Internal.MulPow10;
using static Decimal128.Internal.DivPow10;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.ResidueCore;
using static Decimal128.Internal.CompareMag;
using static Decimal128.Internal.context;
using static Decimal128.Internal.PrimitiveTables;
using static Decimal128.Internal.D128ArithAdd;

namespace Decimal128.Internal;

internal static class D128ArithSub
{
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_subtract_tte(d128 x, d128 y) => d128_subtract_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_subtract_rnd(d128 x, d128 y, Round rnd) => d128_subtract_rnd_ctxnull(x, y, rnd, null);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_subtract_ctx(d128 x, d128 y, context ctx) => d128_subtract_rnd_ctxnull(x, y, ctx.round, ctx);

    // Fast entry: same exponent with a magnitude add/subtract that fits in 112
    // bits (and is non-zero) returns inline; every other case tail-calls slow.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_subtract_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        long xHi49 = d128.d128_hi49(x);
        long yHi49 = d128.d128_hi49(y);
        long hi49Sum = xHi49 + yHi49;
        if (ushr_64_64(hi49Sum, 48) == 0 && d128.d128_qExp(x) == d128.d128_qExp(y))
        {
            if (d128.d128_qExpAndSignBit(x) != d128.d128_qExpAndSignBit(y))
            {
                // Opposite sign at equal qExp is a magnitude add: add y's coefficient
                // straight onto x's full UBD word (x's qExp/sign ride along untouched).
                U128 coeffSum = add_128_128x128(x.ubdLo64, x.ubdHi64, y.ubdLo64, yHi49);
                return new d128(coeffSum.dw0, coeffSum.dw1);
            }
            diff128Swap ds = subAbs_d128swap_128x128(x.ubdLo64, xHi49, y.ubdLo64, yHi49);
            if (!isZero_bool_128(ds.diffDw0, ds.diffDw1))
            {
                long resultQExpAndSignBit = d128.d128_qExpAndSignBit(x) ^ boolToInt64(ds.swap);
                return d128.d128FromQExpSignBit(resultQExpAndSignBit, ds.diffDw0, ds.diffDw1);
            }
        }
        return d128_subtract_slow_rnd_ctxnull(x, y, rounding, ctxnull);
    }

    // Cold entry: NaN, then negate-y and delegate to add's non-finite/zero/FNZ paths.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static d128 d128_subtract_slow_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            return ctxNanOperand2_ctxnull(ctxnull, x, y);
        }
        d128 yNeg = d128.d128_negate(y);
        if (d128.d128_isNonFinite(x) || d128.d128_isNonFinite(yNeg) || d128.d128_isZER(x) || d128.d128_isZER(yNeg))
        {
            return d128_add_rnd_ctxnull(x, yNeg, rounding, ctxnull);
        }
        return addFnzFnz_rnd_ctxnull(x, yNeg, rounding, ctxnull);
    }
}
