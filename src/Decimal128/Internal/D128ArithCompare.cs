// IEEE 754-2019 Section 5.6.1 comparison: the quiet and signaling tri-state cores over
// Comparison754, the Int boundary shims (`d128_comparePartial`,
// `d128_comparePartialSignaling`), the FNZ magnitude compare `cmpMagFnzFnz` (shared
// with the other operations) with its binary-exponent bracket pre-check, and the
// Boolean comparison predicates, each in a quiet and a `_ctx` form. NaN operands yield
// UNORDERED; the quiet cores signal invalid only on sNaN, the signaling cores on any
// NaN.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Comparison754;
using static Decimal128.Internal.context;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.CalcBitLenDigitLen;
using static Decimal128.Internal.MulPow10;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.BExpMinMax;

namespace Decimal128.Internal;

internal static class D128ArithCompare
{
    // --- tri-state cores ---

    // IEEE 754 quiet compare core. NaN operands yield `.unordered`.
    // Signaling NaNs do not signal under `Quiet` (flags discarded).
    public static int comparePartialQuiet754(d128 x, d128 y)
    {
        if (d128.bothFinite(x, y))
        {
            return compareFinFin(x, y);
        }
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            return CMP754_UNORDERED;
        }
        return compareNonFinite(x, y);
    }

    // IEEE 754 signaling compare core. Same as `comparePartialQuiet754` but signals
    // invalid on any NaN (quiet or signaling). Under `Quiet`, signaling is a no-op.
    public static int comparePartialSignaling754(d128 x, d128 y)
    {
        if (d128.bothFinite(x, y))
        {
            return compareFinFin(x, y);
        }
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            signalInvalidCompare_quiet();
            return CMP754_UNORDERED;
        }
        return compareNonFinite(x, y);
    }

    // --- Int boundary (quiet) ---

    // IEEE 754 quiet compare. Returns a `CMP754_*` code; NaN operands yield
    // `CMP754_UNORDERED`.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartial(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y);
    }

    // IEEE 754 signaling compare. As `d128_comparePartial`, but signals invalid on any
    // NaN. Returns a `CMP754_*` code.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartialSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y);
    }

    // Magnitude compare of two finite-nonzero values: -1 / 0 / +1. Shared with the
    // add and subtract cores.
    public static int cmpMagFnzFnz(d128 x, d128 y)
    {
        verify("", d128.d128_isFNZ(x) && d128.d128_isFNZ(y));
        int qDelta = d128.d128_qExp(x) - d128.d128_qExp(y);
        if (qDelta >= 34)
        {
            return 1;
        }
        if (qDelta <= -34)
        {
            return -1;
        }
        U128 xCoeff = d128.d128_u128(x);
        U128 yCoeff = d128.d128_u128(y);
        int xBitLen = bitLen_int_128(xCoeff.dw0, xCoeff.dw1);
        int yBitLen = bitLen_int_128(yCoeff.dw0, yCoeff.dw1);
        int xDigitLen = digitLen_int_128_withBitLen(xCoeff.dw0, xCoeff.dw1, xBitLen);
        int yDigitLen = digitLen_int_128_withBitLen(yCoeff.dw0, yCoeff.dw1, yBitLen);
        int cmpBExp = compareBExpMagnitudeFnzFnz(d128.d128_qExp(x), xBitLen, xDigitLen, d128.d128_qExp(y), yBitLen, yDigitLen);
        if (cmpBExp != 0)
        {
            return cmpBExp;
        }
        U128 xAligned = xCoeff;
        U128 yAligned = yCoeff;
        // |qDelta| is bounded by digitLen_max (34 for decimal128) because sciExps
        // match, so qDelta = digitLen_y - digitLen_x. The binary-bracket pre-check
        // makes typical qDelta small but doesn't tighten this worst-case bound.
        if (qDelta > 0)
        {
            xAligned = mulPow10_128_128(xAligned.dw0, xAligned.dw1, qDelta);
        }
        else if (qDelta < 0)
        {
            yAligned = mulPow10_128_128(yAligned.dw0, yAligned.dw1, -qDelta);
        }
        return cmp_int_128x128(xAligned.dw0, xAligned.dw1, yAligned.dw0, yAligned.dw1);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int compareBExpMagnitudeFnzFnz(int xQExp, int xBitLen, int xDigitLen, int yQExp, int yBitLen, int yDigitLen)
    {
        int xE = eExpFnz(xQExp, xDigitLen);
        int yE = eExpFnz(yQExp, yDigitLen);
        if (xE != yE)
        {
            return (int)((long)(xE - yE) >> 63) | 1; // -1 or 1
        }
        if (calcBExpMin(xBitLen, xQExp) > calcBExpMax(yBitLen, yQExp))
        {
            return 1;
        }
        if (calcBExpMax(xBitLen, xQExp) < calcBExpMin(yBitLen, yQExp))
        {
            return -1;
        }
        return 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int eExpFnz(int qExp, int digitLen)
    {
        verify("", digitLen > 0);
        return qExp + digitLen - 1;
    }

    // --- quiet Boolean predicates (11) ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isEqual(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqual(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) != CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLess(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) == CMP754_LT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqual(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreater(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) == CMP754_GT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqual(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_GT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnordered(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrdered(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) != CMP754_UNORDERED;
    }

    // `not(x > y)` -- true when `x <= y` or unordered. Distinct from
    // `isLessEqual` because NaN cases differ: this returns true on
    // unordered, the other false.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreater(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) != CMP754_GT;
    }

    // `not(x < y)` -- true when `x >= y` or unordered.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLess(d128 x, d128 y)
    {
        return comparePartialQuiet754(x, y) != CMP754_LT;
    }

    // True when `x > y` or unordered.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterUnordered(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_GT || r == CMP754_UNORDERED;
    }

    // True when `x < y` or unordered.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessUnordered(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_LT || r == CMP754_UNORDERED;
    }

    // --- signaling Boolean predicates (11) — quiet-path no-op, same values ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isEqualSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqualSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) != CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) == CMP754_LT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqualSignaling(d128 x, d128 y)
    {
        int r = comparePartialSignaling754(x, y);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) == CMP754_GT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqualSignaling(d128 x, d128 y)
    {
        int r = comparePartialSignaling754(x, y);
        return r == CMP754_GT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnorderedSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrderedSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) != CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreaterSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) != CMP754_GT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLessSignaling(d128 x, d128 y)
    {
        return comparePartialSignaling754(x, y) != CMP754_LT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterUnorderedSignaling(d128 x, d128 y)
    {
        int r = comparePartialSignaling754(x, y);
        return r == CMP754_GT || r == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessUnorderedSignaling(d128 x, d128 y)
    {
        int r = comparePartialSignaling754(x, y);
        return r == CMP754_LT || r == CMP754_UNORDERED;
    }

    private static int compareFinFin(d128 x, d128 y)
    {
        verify("", d128.bothFinite(x, y));
        if (d128.d128_isZER(x))
        {
            if (d128.d128_isZER(y))
            {
                return CMP754_EQ;
            }
            if (d128.d128_signFlag(y))
            {
                return CMP754_GT;
            }
            return CMP754_LT;
        }
        if (d128.d128_isZER(y))
        {
            if (d128.d128_signFlag(x))
            {
                return CMP754_LT;
            }
            return CMP754_GT;
        }
        bool xSignFlag = d128.d128_signFlag(x);
        if (xSignFlag != d128.d128_signFlag(y))
        {
            if (xSignFlag)
            {
                return CMP754_LT;
            }
            return CMP754_GT;
        }
        int cmpMag = cmpMagFnzFnz(x, y);
        if (cmpMag == 0)
        {
            return CMP754_EQ;
        }
        int signedVal = cmpMag;
        if (xSignFlag)
        {
            signedVal = -cmpMag;
        }
        return comparison754FromSignum(signedVal);
    }

    private static int compareNonFinite(d128 x, d128 y)
    {
        verify("", !d128.d128_isNAN(x) && !d128.d128_isNAN(y));
        verify("", d128.d128_isINF(x) || d128.d128_isINF(y));
        if (d128.d128_isINF(x) && d128.d128_isINF(y))
        {
            if (d128.d128_signFlag(x) == d128.d128_signFlag(y))
            {
                return CMP754_EQ;
            }
            if (d128.d128_signFlag(x))
            {
                return CMP754_LT;
            }
            return CMP754_GT;
        }
        if (d128.d128_isINF(x))
        {
            if (d128.d128_signFlag(x))
            {
                return CMP754_LT;
            }
            return CMP754_GT;
        }
        if (d128.d128_signFlag(y))
        {
            return CMP754_GT;
        }
        return CMP754_LT;
    }

    // --- context-aware cores ---

    public static int comparePartialQuiet754_ctx(d128 x, d128 y, context ctx)
    {
        if (d128.bothFinite(x, y))
        {
            return compareFinFin(x, y);
        }
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            if (d128.d128_isSNAN(x) || d128.d128_isSNAN(y))
            {
                ctxSignalInvalidOperation_ctxnull(ctx, InvalidCause.CAUSE_SNAN_OPERAND, d128.D128_QNAN0);
            }
            return CMP754_UNORDERED;
        }
        return compareNonFinite(x, y);
    }

    public static int comparePartialSignaling754_ctx(d128 x, d128 y, context ctx)
    {
        if (d128.bothFinite(x, y))
        {
            return compareFinFin(x, y);
        }
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            InvalidCause cause = InvalidCause.CAUSE_NAN_OPERAND;
            if (d128.d128_isSNAN(x) || d128.d128_isSNAN(y))
            {
                cause = InvalidCause.CAUSE_SNAN_OPERAND;
            }
            ctxSignalInvalidOperation_ctxnull(ctx, cause, d128.D128_QNAN0);
            return CMP754_UNORDERED;
        }
        return compareNonFinite(x, y);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartial_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartialSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx);
    }

    // --- quiet Boolean predicates (ctx) ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isEqual_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqual_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) != CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLess_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) == CMP754_LT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqual_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialQuiet754_ctx(x, y, ctx);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreater_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) == CMP754_GT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqual_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialQuiet754_ctx(x, y, ctx);
        return r == CMP754_GT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnordered_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrdered_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) != CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreater_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) != CMP754_GT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLess_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialQuiet754_ctx(x, y, ctx) != CMP754_LT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterUnordered_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialQuiet754_ctx(x, y, ctx);
        return r == CMP754_GT || r == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessUnordered_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialQuiet754_ctx(x, y, ctx);
        return r == CMP754_LT || r == CMP754_UNORDERED;
    }

    // --- signaling Boolean predicates (ctx) ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isEqualSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqualSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) != CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) == CMP754_LT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqualSignaling_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialSignaling754_ctx(x, y, ctx);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) == CMP754_GT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqualSignaling_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialSignaling754_ctx(x, y, ctx);
        return r == CMP754_GT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnorderedSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrderedSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) != CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreaterSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) != CMP754_GT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLessSignaling_ctx(d128 x, d128 y, context ctx)
    {
        return comparePartialSignaling754_ctx(x, y, ctx) != CMP754_LT;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterUnorderedSignaling_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialSignaling754_ctx(x, y, ctx);
        return r == CMP754_GT || r == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessUnorderedSignaling_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialSignaling754_ctx(x, y, ctx);
        return r == CMP754_LT || r == CMP754_UNORDERED;
    }
}
