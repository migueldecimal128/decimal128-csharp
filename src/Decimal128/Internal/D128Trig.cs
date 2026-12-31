// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT
// IEEE 754-2019 Section 9.2 sin, cos and tan of x in radians, correctly rounded in every rounding
// direction. Only sin(+-0), tan(+-0) (+-0) and cos(+-0) (+1) are exact, with the preferred
// exponent 0 (9.2.1, 9.2.2): the sine, cosine and tangent of a nonzero algebraic number are
// transcendental (Lindemann-Weierstrass). sin, cos and tan of an infinity are invalid.
//
// Ported from decimal128-c (core/src/D128Trig.c and core/include/D128Trig.h), after
// decimal128-c-libbid 648b420 (src/bid128_trig.c, trig) for the special values and the tiny
// arguments: for |x| below 10^-20, x nudged toward zero (sin, x - x^3/6) or away from it (tan, x +
// x^3/3), and 1 nudged down (cos, 1 - x^2/2). The rest in fixed point (FixedPointTrig.cs) for |x|
// below 10^38, with a 4-word series behind it for |x| below 10^-3, and otherwise, or when its error
// bound does not decide the rounding, in the base-2 float kernel (Base2FloatKernel.cs), whose
// reduction takes any exponent: correctly rounded.
//
// In C#: the C's four entry points for each function, written by its TRIG_ENTRIES macro, are
// written out.

using static Decimal128.Internal.context;
using static Decimal128.Internal.FinalizeTte;
using static Decimal128.Internal.FixedPointElementary;
using static Decimal128.Internal.FixedPointTrig;
using static Decimal128.Internal.Base2FloatKernel;
using static Decimal128.Internal.D128LogBScaleB;
using static Decimal128.Internal.Round05Up;

namespace Decimal128.Internal;

internal static class D128Trig
{
    private static d128 trigImpl(TrigFunction fn, d128 x, Round rounding, context? ctxnull)
    {
        if (rounding == Round.ROUND_05_UP)
        {
            // Cold route: toward zero, then fix the last digit (Round05Up.cs).
            context tz = newContextRound(Round.ROUND_TOWARD_ZERO);
            d128 t = trigImpl(fn, x, Round.ROUND_TOWARD_ZERO, tz);
            return round05Up_finish_ctxnull(t, tz.flags, ctxnull);
        }
        if (d128.d128_isNaN(x))
        {
            return ctxNanOperand1_ctxnull(ctxnull, x);
        }
        if (d128.d128_isInfinite(x))
        {
            return ctxSignalInvalidOperation_ctxnull(ctxnull, InvalidCause.INVALID_CAUSE_OUTSIDE_DOMAIN, d128.D128_QNAN0);
        }
        bool neg = d128.d128_signFlag(x);
        if (d128.d128_isZero(x))
        {
            if (fn == TrigFunction.TRIG_FUNCTION_COS)
            {
                return d128_fromInt64QExp_ctxnull(1, 0, ctxnull);
            }
            return d128.d128_zero(neg, 0);
        }
        UInt128 c = d128.d128_u128(x).Value;
        int q = d128.d128_qExp(x);
        int n = digitLen_u128((ulong)c, (ulong)(c >> 64));
        if (q + n <= -20)
        {
            // 1 - x^2/2, or x and a term in x^3
            if (fn == TrigFunction.TRIG_FUNCTION_COS)
            {
                return fixedNudge(false, UInt128.One, 0, false, rounding, ctxnull);
            }
            return fixedNudge(neg, c, q, fn == TrigFunction.TRIG_FUNCTION_TAN, rounding, ctxnull);
        }
        if ((q + n <= 38) && fixedPointTrig(out d128 r, fn, neg, c, q, rounding, ctxnull))
        {
            return r;
        }
        if ((q + n <= -3) && fixedPointTrigNearZero(out r, fn, neg, c, q, rounding, ctxnull))
        {
            return r;
        }
        return base2FloatTrig(fn, neg, c, q, rounding, ctxnull);
    }

    internal static d128 d128_sin_rnd_ctxnull(d128 x, Round rounding, context? ctxnull)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_SIN, x, rounding, ctxnull);
    }
    internal static d128 d128_sin_tte(d128 x)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_SIN, x, Round.ROUND_TIES_TO_EVEN, null);
    }
    internal static d128 d128_sin_rnd(d128 x, Round rnd)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_SIN, x, rnd, null);
    }
    internal static d128 d128_sin_ctx(d128 x, context ctx)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_SIN, x, ctx.round, ctx);
    }

    internal static d128 d128_cos_rnd_ctxnull(d128 x, Round rounding, context? ctxnull)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_COS, x, rounding, ctxnull);
    }
    internal static d128 d128_cos_tte(d128 x)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_COS, x, Round.ROUND_TIES_TO_EVEN, null);
    }
    internal static d128 d128_cos_rnd(d128 x, Round rnd)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_COS, x, rnd, null);
    }
    internal static d128 d128_cos_ctx(d128 x, context ctx)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_COS, x, ctx.round, ctx);
    }

    internal static d128 d128_tan_rnd_ctxnull(d128 x, Round rounding, context? ctxnull)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_TAN, x, rounding, ctxnull);
    }
    internal static d128 d128_tan_tte(d128 x)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_TAN, x, Round.ROUND_TIES_TO_EVEN, null);
    }
    internal static d128 d128_tan_rnd(d128 x, Round rnd)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_TAN, x, rnd, null);
    }
    internal static d128 d128_tan_ctx(d128 x, context ctx)
    {
        return trigImpl(TrigFunction.TRIG_FUNCTION_TAN, x, ctx.round, ctx);
    }
}
