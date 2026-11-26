// IEEE 754 add. `d128_add_rnd_ctxnull` is the general body; the `_tte` (bare), `_rnd`,
// and `_ctx` forms are thin specializations of it (rounding/ctx folded in). Its fast
// entry returns directly, with no rounding and no flags, for the same sign, the same
// exponent and coefficients that each fit in 64 bits; every other case tail-calls
// the out-of-line `d128_add_slow_rnd_ctxnull`. Subtract reaches the shared
// `addFnzFnz_rnd_ctxnull` for its aligned magnitude-add subcase.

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
using static Decimal128.Internal.D128ArithSub;

namespace Decimal128.Internal;

internal static class D128ArithAdd
{
    // The cold ladder past the hoisted subAbs arm, split into its own method so
    // d128_add_slow stays small (RyuJIT codegen quality degrades with method
    // growth; measured: the 22-line hoist inside the ladder cost ~11-16 ns/op on
    // the deeper cold adds).
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static d128 d128_add_slow2_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        if (d128.d128_isNonFinite(x) || d128.d128_isNonFinite(y))
        {
            return addNonFinite_rnd_ctxnull(x, y, ctxnull);
        }
        if (d128.d128_isZER(x))
        {
            if (d128.d128_isZER(y))
            {
                bool resultSign = (d128.d128_signFlag(x) && d128.d128_signFlag(y)) ||
                    (d128.d128_signFlag(x) != d128.d128_signFlag(y) && rounding == Round.ROUND_TOWARD_NEGATIVE);
                return d128.d128_zero(resultSign, Math.Min(d128.d128_qExp(x), d128.d128_qExp(y)));
            }
            return preferMinimumQExp_exact(y, d128.d128_qExp(x));
        }
        if (d128.d128_isZER(y))
        {
            return preferMinimumQExp_exact(x, d128.d128_qExp(y));
        }
        return addFnzFnz_rnd_ctxnull(x, y, rounding, ctxnull);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_add_tte(d128 x, d128 y)
    {
        return d128_add_rnd_ctxnull(x, y, Round.ROUND_TIES_TO_EVEN, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_add_rnd(d128 x, d128 y, Round rnd)
    {
        return d128_add_rnd_ctxnull(x, y, rnd, null);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_add_ctx(d128 x, d128 y, context ctx)
    {
        return d128_add_rnd_ctxnull(x, y, ctx.round, ctx);
    }

    // Fast entry: same sign and exponent, and both coefficients below 2^64,
    // returns directly (no rounding, no flags). Every other case tail-calls the
    // out-of-line d128_add_slow_rnd_ctxnull.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static d128 d128_add_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        // One test: (xHi ^ yHi) | xHi << 15 == 0 holds exactly when the high words
        // are equal (same qExp and sign) and hold no coefficient bits, which also
        // excludes the non-finite values (their coefficient bits are set).
        long xHi = x.ubdHi64;
        if (((xHi ^ y.ubdHi64) | (xHi << 15)) == 0)
        {
            // The sum is below 2^65, so canonical; its carry goes into x's high
            // word, whose qExp and sign carry through unchanged. One-word
            // arithmetic on longs: the low words carry exactly when the sum is
            // unsigned-below xLo.
            long xLo = x.ubdLo64;
            long lo = xLo + y.ubdLo64;
            long carry = ((ulong)lo < (ulong)xLo) ? 1L : 0L;
            return new d128(lo, xHi + carry);
        }
        return d128_add_slow_rnd_ctxnull(x, y, rounding, ctxnull);
    }

    // Slow entry: the non-finite, zero, and general finite-nonzero cases. Kept out
    // of line so the fast entry stays small.
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static d128 d128_add_slow_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        // Aligned operands whose coefficients sum below 2^112, ahead of the cold
        // ladder. hi49Sum fitting in 48 bits proves BOTH operands finite (nonfinite
        // coefficients are >= 10^34, whose bit 48 is set). The same sign adds the
        // two-word coefficients; otherwise the signs differ and the magnitudes
        // subtract. Both coefficients are canonical and unscaled, so the
        // difference is < 10^34 and packs raw; swapped means |x| < |y|, and the
        // result takes the larger magnitude's sign. Mirror of the subtract slow
        // entry's first test.
        long xHi49 = d128.d128_hi49(x);
        long yHi49 = d128.d128_hi49(y);
        long hi49Sum = xHi49 + yHi49;
        if (ushr_64_64(hi49Sum, 48) == 0 && d128.d128_qExp(x) == d128.d128_qExp(y))
        {
            if (d128.d128_qExpAndSignBit(x) == d128.d128_qExpAndSignBit(y))
            {
                // Same sign, coefficients of up to 112 bits: the two-word sum.
                // hi49Sum < 2^48, so the sum never carries into the qExp field and
                // x's qExp and sign carry through in its high word.
                U128 coeffSum = add_128_128x128(x.ubdLo64, x.ubdHi64, y.ubdLo64, yHi49);
                return new d128(coeffSum.dw0, coeffSum.dw1);
            }
            verify("", d128.d128_signFlag(x) != d128.d128_signFlag(y));
            diff128Swap ds = subAbs_d128swap_128x128(x.ubdLo64, xHi49, y.ubdLo64, yHi49);
            if (isZero_bool_128(ds.diffDw0, ds.diffDw1))
            {
                return d128.d128_zero(rounding == Round.ROUND_TOWARD_NEGATIVE, d128.d128_qExp(x));
            }
            long resultQExpAndSignBit = d128.d128_qExpAndSignBit(x) ^ ((ds.swap) ? 1L : 0L);
            return d128.d128FromQExpSignBit(resultQExpAndSignBit, ds.diffDw0, ds.diffDw1);
        }
        return d128_add_slow2_rnd_ctxnull(x, y, rounding, ctxnull);
    }

    // Finite-nonzero + finite-nonzero add core: nearly aligned operands are
    // aligned exactly, the rest go to the unaligned kernels. Subtract delegates
    // here through subtract(x, y) = add(x, negate(y)), so it is module-internal
    // rather than file-private.
    internal static d128 addFnzFnz_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        int qAligned = Math.Min(d128.d128_qExp(x), d128.d128_qExp(y));
        int absXShift = d128.d128_qExp(x) - qAligned; // one of these is zero
        int absYShift = d128.d128_qExp(y) - qAligned;
        if (absXShift + absYShift <= 4)
        {
            // Nearly aligned: align to qAligned without overflowing 128 bits.
            U128 xCoeffAligned;
            if (absXShift == 0)
            {
                xCoeffAligned = d128.d128_u128(x);
            }
            else
            {
                xCoeffAligned = mulPow10_128_128(x.ubdLo64, d128.d128_hi49(x), absXShift);
            }
            U128 yCoeffAligned;
            if (absYShift == 0)
            {
                yCoeffAligned = d128.d128_u128(y);
            }
            else
            {
                yCoeffAligned = mulPow10_128_128(y.ubdLo64, d128.d128_hi49(y), absYShift);
            }

            bool resultSign;
            U128 resultCoeff;
            if (d128.d128_signFlag(x) == d128.d128_signFlag(y))
            {
                resultSign = d128.d128_signFlag(x);
                resultCoeff = add_128_128x128(xCoeffAligned.dw0, xCoeffAligned.dw1, yCoeffAligned.dw0, yCoeffAligned.dw1);
            }
            else
            {
                diff128Swap ds = subAbs_d128swap_128x128(xCoeffAligned.dw0, xCoeffAligned.dw1, yCoeffAligned.dw0, yCoeffAligned.dw1);
                if (isZero_bool_128(ds.diffDw0, ds.diffDw1))
                {
                    return d128.d128_zero(rounding == Round.ROUND_TOWARD_NEGATIVE, qAligned);
                }
                resultSign = d128.d128_signFlag(x) != ds.swap;
                resultCoeff = U128Arith.fromLoHi_128_64x64(ds.diffDw0, ds.diffDw1);
            }
            if (isLt_pow10_34_bool_128(resultCoeff.dw0, resultCoeff.dw1))
            {
                return d128.d128Pack(resultSign, qAligned, resultCoeff.dw0, resultCoeff.dw1);
            }
            return finalize_128_ctxnull(resultSign, qAligned, resultCoeff, Residue.EXACT, rounding, ctxnull);
        }
        if (d128.d128_signFlag(x) == d128.d128_signFlag(y))
        {
            return addFnzFnzUnalignedLikeSign_rnd_ctxnull(x, y, rounding, ctxnull);
        }
        return addFnzFnzUnalignedUnlikeSign_rnd_ctxnull(x, y, rounding, ctxnull);
    }

    [MethodImpl(MethodImplOptions.NoInlining)]
    private static d128 addFnzFnzUnalignedLikeSign_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        // Unaligned band kernels: own NoInlining compilation roots so each gets its own
        // RyuJIT inline budget -- inlined into the add_slow2 root they starved it (5.1 KB
        // body with the UInt128 operators left as out-of-line calls on the swamped path;
        // same JIT motivation as the divCompact/divWide split).
        int xQ = d128.d128_qExp(x);
        int yQ = d128.d128_qExp(y);
        verify("", xQ != yQ);
        verify("", d128.d128_signFlag(x) == d128.d128_signFlag(y));

        d128 m, n;
        int mQ, nQ;
        if (xQ > yQ)
        {
            m = x; n = y;
            mQ = xQ; nQ = yQ;
        }
        else
        {
            m = y; n = x;
            mQ = yQ; nQ = xQ;
        }
        int mDigitLen = d128.d128_digitLen(m);
        int qDelta = mQ - nQ;
        verify("", qDelta > 0);
        int headroom = 34 - mDigitLen;
        int shiftLeft = Math.Min(Math.Max(headroom, 0), qDelta);
        U128 zCoeff;
        if (shiftLeft == 0)
        {
            zCoeff = d128.d128_u128(m);
        }
        else
        {
            zCoeff = mulPow10_128_128(m.ubdLo64, d128.d128_hi49(m), shiftLeft);
        }
        int qAlign = mQ - shiftLeft;
        int shiftRight = qAlign - nQ;
        // MQ fast tail: gap fully absorbed into m's headroom (shiftRight == 0) ⇒ n
        // already sits at the result scale, same sign, so the sum is EXACT. Mirrors
        // the NQ near-path tail; skips div-by-0 + residue-bearing finalize.
        if (shiftRight == 0)
        {
            U128 nCoeff = d128.d128_u128(n);
            U128 sum = add_128_128x128(zCoeff.dw0, zCoeff.dw1, nCoeff.dw0, nCoeff.dw1);
            if (isLt_pow10_34_bool_128(sum.dw0, sum.dw1))
            {
                return d128.d128Pack(d128.d128_signFlag(m), qAlign, sum.dw0, sum.dw1);
            }
            return finalize_128_ctxnull(d128.d128_signFlag(m), qAlign, sum, Residue.EXACT, rounding, ctxnull);
        }
        // Swamped fast path: n lies strictly below the result's LSD (LT_HALF residue).
        if (shiftRight >= 35 || shiftRight > d128.d128_digitLen(n))
        {
            return finalizeSwampedFnz_128_ctxnull(d128.d128_signFlag(m), qAlign, zCoeff, Residue.LT_HALF, rounding, ctxnull);
        }
        quot128Residue qr = div_128_pow10_checked_q128res(d128.d128_u128(n), shiftRight);
        Residue res = qr.residue;
        zCoeff = add_128_128x128(zCoeff.dw0, zCoeff.dw1, qr.quotDw0, qr.quotDw1);
        return finalizeAddSubFnz_128_ctxnull(d128.d128_signFlag(m), qAlign, zCoeff, res, rounding, ctxnull);
    }

    private static d128 addFnzFnzUnalignedUnlikeSign_rnd_ctxnull(d128 x, d128 y, Round rounding, context? ctxnull)
    {
        verify("", d128.d128_qExp(x) != d128.d128_qExp(y));
        verify("", d128.d128_signFlag(x) != d128.d128_signFlag(y));
        int cmp = cmpMagFnzFnz(x, y);
        if (cmp > 0)
        {
            return subMagUnalignedFnzFnz_rnd_ctxnull(d128.d128_signFlag(x), x, y, rounding, ctxnull);
        }
        if (cmp < 0)
        {
            return subMagUnalignedFnzFnz_rnd_ctxnull(d128.d128_signFlag(y), y, x, rounding, ctxnull);
        }
        return d128.d128_zero(rounding == Round.ROUND_TOWARD_NEGATIVE, Math.Min(d128.d128_qExp(x), d128.d128_qExp(y)));
    }

    private static d128 addNonFinite_rnd_ctxnull(d128 x, d128 y, context? ctxnull)
    {
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            return ctxNanOperand2_ctxnull(ctxnull, x, y);
        }
        verify("", d128.d128_isINF(x) || d128.d128_isINF(y));
        if (d128.d128_isFIN(x))
        {
            return y;
        }
        if (d128.d128_isFIN(y))
        {
            return x;
        }
        if (d128.d128_signFlag(x) == d128.d128_signFlag(y))
        {
            return x;
        }
        return ctxSignalInvalidOperation_ctxnull(ctxnull, InvalidCause.CAUSE_MAGNITUDE_SUBTRACTION_OF_INFINITIES, d128.D128_QNAN0);
    }

    // Lowers x's exponent toward otherExp by scaling its coefficient up into the
    // free digits, exactly (the value is unchanged). Returns x unchanged when
    // there is no headroom or otherExp >= qExp(x). Shared with fma.
    public static d128 preferMinimumQExp_exact(d128 x, int otherExp)
    {
        bool xSign = d128.d128_signFlag(x);
        int xQ = d128.d128_qExp(x);
        U128 xCoeff = d128.d128_u128(x);
        int delta = xQ - otherExp;
        if (delta <= 0)
        {
            return x;
        }
        int headroom = Math.Max(0, 34 - d128.d128_digitLen(x));
        if (headroom == 0)
        {
            return x;
        }
        int expRoom = xQ + 6176;
        int shiftLeft = Math.Min(Math.Min(headroom, delta), expRoom);
        U128 zCoeff;
        if (shiftLeft == 0)
        {
            zCoeff = xCoeff;
        }
        else
        {
            zCoeff = mulPow10_128_128(xCoeff.dw0, xCoeff.dw1, shiftLeft);
        }
        int zQ = xQ - shiftLeft;
        verify("", isCanonical34_128(zQ, zCoeff));
        return d128.d128Pack(xSign, zQ, zCoeff.dw0, zCoeff.dw1);
    }

    // Guard-digit path (the 10^33 exception and partial overlap) — the residue-heavy
    // arm, as its own NoInlining compilation root so the exact/swamped exits above
    // compile lean under every profile. Recomputes the cheap front (extracts and
    // digitLen) from m/s rather than threading nine parameters across the boundary.
    [MethodImpl(MethodImplOptions.NoInlining)]
    internal static d128 subMagGuardFnz_rnd_ctxnull(bool zSign, d128 m, d128 s, Round rounding, context? ctxnull)
    {
        int mQ = d128.d128_qExp(m);
        U128 mCoeff = d128.d128_u128(m);
        int mDigitLen = digitLen_int_128(mCoeff.dw0, mCoeff.dw1);
        int sQ = d128.d128_qExp(s);
        U128 sCoeff = d128.d128_u128(s);
        int gap = mQ - sQ;
        int headroom = 34 - mDigitLen;
        int headroomWithGuard = 1 + headroom;
        int shiftMLeft = Math.Min(gap, headroomWithGuard);
        int qAlign = mQ - shiftMLeft;
        int shiftSRight = qAlign - sQ;
        verify("", shiftSRight >= 0);

        U128 zCoeff = mulPow10_128_128(mCoeff.dw0, mCoeff.dw1, shiftMLeft);
        int sDigitLen = digitLen_int_128(sCoeff.dw0, sCoeff.dw1);
        if (shiftSRight > sDigitLen)
        {
            U128 borrowed = sub_128_128x128(zCoeff.dw0, zCoeff.dw1, 1, 0);
            return finalizeAddSubFnz_128_ctxnull(zSign, qAlign, borrowed, residueSubtractionInverse(Residue.LT_HALF), rounding, ctxnull);
        }
        quot128Residue qr = div_128_pow10_checked_q128res(sCoeff, shiftSRight);
        Residue rawResidue = qr.residue;
        zCoeff = sub_128_128x128(zCoeff.dw0, zCoeff.dw1, qr.quotDw0, qr.quotDw1);
        Residue res = Residue.EXACT;
        if (rawResidue != Residue.EXACT)
        {
            res = residueSubtractionInverse(rawResidue);
            zCoeff = sub_128_128x128(zCoeff.dw0, zCoeff.dw1, 1, 0);
        }
        return finalizeAddSubFnz_128_ctxnull(zSign, qAlign, zCoeff, res, rounding, ctxnull);
    }
}
