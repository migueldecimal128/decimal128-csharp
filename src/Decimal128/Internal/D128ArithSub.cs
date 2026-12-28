// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// IEEE 754 subtract. Subtraction is add-with-negated-y after its own aligned fast
// path: `d128_subtract_rnd_ctxnull` is the general body under the `_tte`, `_rnd` and
// `_ctx` forms. The aligned magnitude-add subcase delegates to add's
// `addFnzFnz_rnd_ctxnull`; the unaligned magnitude-subtract kernel
// `subMagUnalignedFnzFnz_rnd_ctxnull` lives here, and add's unlike-sign path reaches it
// too.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.U256AddSub;
using static Decimal128.Internal.CalcBitLenDigitLen;
using static Decimal128.Internal.MulPow10;
using static Decimal128.Internal.DivPow10;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.RoundOps;
using static Decimal128.Internal.D128NextUpDown;
using static Decimal128.Internal.ResidueCore;
using static Decimal128.Internal.D128ArithCompare;
using static Decimal128.Internal.context;
using static Decimal128.Internal.PrimitiveTables;
using static Decimal128.Internal.D128ArithAdd;
using static Decimal128.Internal.Round05Up;

namespace Decimal128.Internal;

internal static class D128ArithSub
{
    // The ties-to-even subtract without a context: d128_add_tte with y's sign flipped
    // (x - y = x + (-y)). One exponent, opposite signs, coefficients of one word: the sum of
    // the magnitudes and its carry into x's high word, inline in the caller. Everything else
    // goes to d128_subtract_slow_tte (GoUbdKernelGapWorkOrder.md L4, L5).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_subtract_tte(d128 x, d128 y)
    {
        long xHi = x.ubdHi64;
        if (((xHi ^ y.ubdHi64 ^ (1L << 49)) | (xHi << 15)) == 0)
        {
            ulong lo = (ulong)x.ubdLo64 + (ulong)y.ubdLo64;
            return new d128((long)lo, xHi + (lo < (ulong)x.ubdLo64 ? 1L : 0L));
        }
        return d128_subtract_slow_tte(x, y);
    }

    // The ties-to-even subtract past its first path: the word paths of add's shared body
    // addSub_slow_tte with y's sign flipped, in a frameless leaf. Everything else goes on to
    // d128_subtract_rest_tte.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static d128 d128_subtract_slow_tte(d128 x, d128 y)
    {
        return D128ArithAdd.addSub_slow_tte(x, y, true);
    }

    // The ties-to-even subtract past its word paths, in one frame: add's shared body
    // addSub_rest_tte with y's sign flipped.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static d128 d128_subtract_rest_tte(d128 x, d128 y)
    {
        return D128ArithAdd.addSub_rest_tte(x, y, true);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_subtract_rnd(d128 x, d128 y, Round rnd)
    {
        return d128_subtract_rnd_ctxnull(x, y, rnd, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_subtract_ctx(d128 x, d128 y, context ctx)
    {
        return d128_subtract_rnd_ctxnull(x, y, ctx.round, ctx);
    }

    // Fast entry: same sign and exponent, and both coefficients below 2^64 (an
    // effective subtraction), returns directly unless the difference is zero. A
    // zero difference, and every other case, tail-calls the out-of-line
    // d128_subtract_slow_rnd_ctxnull.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_subtract_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        // Add's one-test guard: same qExp, same sign, no coefficient bits in
        // either high word.
        long xHi = x.ubdHi64;
        if (((xHi ^ y.ubdHi64) | (xHi << 15)) == 0)
        {
            // One-word arithmetic on longs. The low words borrow exactly when xLo
            // is unsigned-below yLo, that is, when |y| > |x|: the all-ones mask
            // then negates the difference and flips the sign. A zero difference
            // goes to the slow entry, since its sign depends on the rounding
            // direction.
            long xLo = x.ubdLo64;
            long yLo = y.ubdLo64;
            long diff = xLo - yLo;
            if (diff != 0)
            {
                long borrowMask = ((ulong)xLo < (ulong)yLo) ? -1L : 0L;
                return new d128((diff ^ borrowMask) - borrowMask, xHi ^ (borrowMask & (1L << 49)));
            }
        }
        if (rounding == Round.ROUND_TIES_TO_EVEN && ctxnull == null)
        {
            // A caller whose rounding direction is a variable: ties to even without a
            // context takes d128_subtract_tte. Its inline test (one exponent, opposite
            // signs) is not the one above, and its word paths assume that test missed.
            return d128_subtract_tte(x, y);
        }
        if (rounding == Round.ROUND_05_UP)
        {
            // Checked here, not in the slow entry, so that entry stays as it was.
            return d128_subtract05Up_ctxnull(x, y, ctxnull);
        }
        return d128_subtract_slow_rnd_ctxnull(x, y, rounding, ctxnull);
    }

    // Slow entry: NaN operands, then everything else the fast entry did not
    // resolve, through add's non-finite, zero and finite-nonzero paths with y
    // negated (subtract(x, y) = add(x, negate(y))).
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static d128 d128_subtract_slow_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        // Aligned operands whose coefficients sum below 2^112, ahead of the cold
        // ladder. hi49Sum < 2^48 proves both operands finite (non-finite
        // coefficients are >= 10^34, whose bit 48 is set). Opposite signs add the
        // magnitudes; same signs subtract them unless the difference is zero.
        long xHi49 = d128.d128_hi49(x);
        long yHi49 = d128.d128_hi49(y);
        long hi49Sum = xHi49 + yHi49;
        if (ushr_64_64(hi49Sum, 48) == 0 && d128.d128_qExp(x) == d128.d128_qExp(y))
        {
            if (d128.d128_qExpAndSignBit(x) != d128.d128_qExpAndSignBit(y))
            {
                // Opposite signs: magnitude addition; x's qExp and sign carry through.
                U128 coeffSum = add_128_128x128(x.ubdLo64, x.ubdHi64, y.ubdLo64, yHi49);
                return new d128(coeffSum.dw0, coeffSum.dw1);
            }
            diff128Swap ds = subAbs_d128swap_128x128(x.ubdLo64, xHi49, y.ubdLo64, yHi49);
            if (!isZero_bool_128(ds.diffDw0, ds.diffDw1))
            {
                long resultQExpAndSignBit = d128.d128_qExpAndSignBit(x) ^ ((ds.swap) ? 1L : 0L);
                return d128.d128FromQExpSignBit(resultQExpAndSignBit, ds.diffDw0, ds.diffDw1);
            }
        }
        // The NaN, non-finite, zero and general cases.
        if (d128.d128_isNaN(x) || d128.d128_isNaN(y))
        {
            return ctxNanOperand2_ctxnull(ctxnull, x, y);
        }
        d128 yNeg = D128NonComputational.d128_negate(y);
        if (d128.d128_isNotFinite(x) || d128.d128_isNotFinite(yNeg) || d128.d128_isZero(x) || d128.d128_isZero(yNeg))
        {
            return d128_add_rnd_ctxnull(x, yNeg, rounding, ctxnull);
        }
        return addFnzFnz_rnd_ctxnull(x, yNeg, rounding, ctxnull);
    }

    internal static d128 subMagUnalignedFnzFnz_rnd_ctxnull(bool zSign, d128 m, d128 s, Round rounding, context? ctxnull)
    {
        verify("", d128.d128_isFiniteNonzero(m) && d128.d128_isFiniteNonzero(s));
        verify("", d128.d128_qExp(m) != d128.d128_qExp(s));
        verify("", cmpMagFnzFnz(m, s) > 0);
        int mQ = d128.d128_qExp(m);
        U128 mCoeff = d128.d128_u128(m);
        int mDigitLen = digitLen_int_128(mCoeff.dw0, mCoeff.dw1);
        int sQ = d128.d128_qExp(s);
        U128 sCoeff = d128.d128_u128(s);
        int sDigitLen = -1;
        int gap = mQ - sQ;
        if (gap < 0)
        {
            U128 prod = mulPow10_128_128(sCoeff.dw0, sCoeff.dw1, -gap);
            U128 diff = sub_128_128x128(mCoeff.dw0, mCoeff.dw1, prod.dw0, prod.dw1);
            return finalize_128_ctxnull(zSign, mQ, diff, Residue.RESIDUE_EXACT, rounding, ctxnull);
        }
        verify("", mDigitLen <= 34);
        int headroom = 34 - mDigitLen;

        // MQ fast tail (unlike-sign / magnitude subtraction): gap fully absorbed
        // into m's headroom ⇒ s already sits at the result scale, so m·10^gap − s is
        // EXACT — no guard digit, no div-by-0, no residue finalize. Mirror of the
        // like-sign add fast tail. diff < 10^34 since m>s in magnitude and m·10^gap
        // has ≤34 digits (gap ≤ headroom); result qExp = sQ = the preferred exponent.
        if (gap <= headroom)
        {
            U128 mScaled = mulPow10_128_128(mCoeff.dw0, mCoeff.dw1, gap);
            U128 diff = sub_128_128x128(mScaled.dw0, mScaled.dw1, sCoeff.dw0, sCoeff.dw1);
            if (isLt_pow10_34_bool_128(diff.dw0, diff.dw1))
            {
                return d128.d128Pack(zSign, sQ, diff.dw0, diff.dw1);
            }
            return finalize_128_ctxnull(zSign, sQ, diff, Residue.RESIDUE_EXACT, rounding, ctxnull);
        }

        // Fully/Borderline swamped fast path at 34-digit scale.
        int shiftM34 = Math.Min(gap, headroom);
        int qAlign34 = mQ - shiftM34;
        int shiftS34 = qAlign34 - sQ;
        bool isSwamped = (shiftS34 >= 35);
        if (!isSwamped)
        {
            sDigitLen = digitLen_int_128(sCoeff.dw0, sCoeff.dw1);
            isSwamped = (shiftS34 >= sDigitLen);
        }
        if (isSwamped)
        {
            U128 mScaled;
            if (shiftM34 == 0)
            {
                mScaled = mCoeff;
            }
            else
            {
                mScaled = mulPow10_128_128(mCoeff.dw0, mCoeff.dw1, shiftM34);
            }
            if (cmp_int_128x128_pow10(mScaled.dw0, mScaled.dw1, 33) != 0) // not 10^33
            {
                Residue raw = Residue.RESIDUE_LT_HALF;
                if (!(shiftS34 >= 35 || shiftS34 > sDigitLen))
                {
                    raw = residueFromDecadeWithDigitLen_128(sCoeff.dw0, sCoeff.dw1, sDigitLen);
                }
                U128 z = sub_128_128x128(mScaled.dw0, mScaled.dw1, 1, 0);
                return finalizeSwampedFnz_128_ctxnull(zSign, qAlign34, z, residueSubtractionInverse(raw), rounding, ctxnull);
            }
            // mScaled == 10^33: fall through to the guard path.
        }

        return subMagGuardFnz_rnd_ctxnull(zSign, m, s, rounding, ctxnull);
    }

    // The round-05up route for subtract (Round05Up.cs): toward zero, then fix the last
    // digit.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static d128 d128_subtract05Up_ctxnull(d128 x, d128 y, context? ctxnull)
    {
        context tz = newContextRound(Round.ROUND_TOWARD_ZERO);
        d128 t = d128_subtract_slow_rnd_ctxnull(x, y, Round.ROUND_TOWARD_ZERO, tz);
        return round05Up_finish_ctxnull(t, tz.flags, ctxnull);
    }
}
