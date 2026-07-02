// IEEE 754-2019 §5.3.2 quantize: rescale x to the quantum (encoded exponent) of
// y, keeping the sign of x. A finer target appends zeros (exact, but invalid if
// it would exceed 34 digits); a coarser target rounds and may signal inexact.
// quantize never signals overflow/underflow — the target exponent comes from a
// valid operand.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Sign;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.CalcBitLenDigitLen;
using static Decimal128.Internal.MulPow10;
using static Decimal128.Internal.DivPow10;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.context;

namespace Decimal128.Internal;

internal static class D128Quantize
{
    public static d128 d128_quantize_ctxnull(d128 x, d128 y, context? ctxnull)
    {
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            return ctxNanOperand2_ctxnull(ctxnull, x, y);
        }
        bool xInf = d128.d128_isINF(x);
        bool yInf = d128.d128_isINF(y);
        if (xInf || yInf)
        {
            if (xInf && yInf)
            {
                return d128.d128_infinity(d128.d128_signFlag(x));
            }
            return ctxSignalInvalidOperation_ctxnull(ctxnull, InvalidCause.CAUSE_QUANTIZE_EXACTLY_ONE_OPERAND_IS_INFINITE);
        }

        // Both operands finite. The result takes its sign from x and its exponent
        // from y; only the coefficient is recomputed.
        bool sign = d128.d128_signFlag(x);
        int qTarget = d128.d128_qExp(y);
        U128 coeff = d128.d128_u128(x);

        // Zero has no significant digits: representable at any exponent, exactly.
        if (isZero_bool_128(coeff.dw0, coeff.dw1))
        {
            return d128.d128_zero(sign, qTarget);
        }

        int delta = d128.d128_qExp(x) - qTarget;
        if (delta == 0)
        {
            return x;
        }
        Round rounding = Round.TIES_TO_EVEN;
        if (ctxnull != null)
        {
            rounding = ctxnull.round;
        }
        if (delta > 0)
        {
            // Finer quantum: append delta zeros. Exact, unless the coefficient
            // would exceed 34 digits — which GDAS / IEEE 754 make invalid.
            if (digitLen_int_128(coeff.dw0, coeff.dw1) + delta > 34)
            {
                return ctxSignalInvalidOperation_ctxnull(ctxnull, InvalidCause.CAUSE_QUANTIZE_RESULT_WOULD_EXCEED_PRECISION);
            }
            U128 scaled = mulPow10_128_128(coeff.dw0, coeff.dw1, delta);
            return finalize_128_ctxnull(sign, qTarget, scaled, Residue.EXACT, rounding, ctxnull);
        }
        // Coarser quantum: drop -delta low digits, rounding via finalize (which
        // raises inexact when the discarded digits are non-zero).
        quot128Residue qr = div_128_pow10_checked_q128res(coeff, -delta);
        U128 reduced = U128.fromLoHi_128_64x64(qr.quotDw0, qr.quotDw1);
        return finalize_128_ctxnull(sign, qTarget, reduced, qr.residue, rounding, ctxnull);
    }
}
