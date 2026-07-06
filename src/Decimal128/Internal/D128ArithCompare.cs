// IEEE 754-2019 §5.6.1 comparison. Two tri-state cores (quiet / signaling) over
// Comparison754, the 22 required Boolean predicates, and the Int CMP754_* shims.
// NaN operands yield UNORDERED; the quiet cores signal invalid only on sNaN, the
// signaling cores on any NaN. The magnitude compare (cmpMagFnzFnz) lives in
// CompareMag.cs.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Sign;
using static Decimal128.Internal.CompareMag;
using static Decimal128.Internal.context;

namespace Decimal128.Internal;

internal static class D128ArithCompare
{
    // Comparison754 tri-state codes (the wrapper/core boundary value).
    public const int CMP754_LT = 0;
    public const int CMP754_EQ = 1;
    public const int CMP754_GT = 2;
    public const int CMP754_UNORDERED = 3;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int comparison754FromSignum(int signum)
    {
        verify("", signum >= -1 && signum <= 1);
        return signum + 1;
    }

    // --- tri-state cores ---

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

    public static int comparePartialSignaling754(d128 x, d128 y)
    {
        if (d128.bothFinite(x, y))
        {
            return compareFinFin(x, y);
        }
        if (d128.d128_isNAN(x) || d128.d128_isNAN(y))
        {
            return CMP754_UNORDERED; // signal is a no-op on the quiet path
        }
        return compareNonFinite(x, y);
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

    // --- Int boundary (quiet) ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartial(d128 x, d128 y) => comparePartialQuiet754(x, y);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartialSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y);

    // --- quiet Boolean predicates (11) ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isEqual(d128 x, d128 y) => comparePartialQuiet754(x, y) == CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqual(d128 x, d128 y) => comparePartialQuiet754(x, y) != CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLess(d128 x, d128 y) => comparePartialQuiet754(x, y) == CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreater(d128 x, d128 y) => comparePartialQuiet754(x, y) == CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnordered(d128 x, d128 y) => comparePartialQuiet754(x, y) == CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrdered(d128 x, d128 y) => comparePartialQuiet754(x, y) != CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreater(d128 x, d128 y) => comparePartialQuiet754(x, y) != CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLess(d128 x, d128 y) => comparePartialQuiet754(x, y) != CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqual(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqual(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_GT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterUnordered(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_GT || r == CMP754_UNORDERED;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessUnordered(d128 x, d128 y)
    {
        int r = comparePartialQuiet754(x, y);
        return r == CMP754_LT || r == CMP754_UNORDERED;
    }

    // --- signaling Boolean predicates (11) — quiet-path no-op, same values ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isEqualSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) == CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqualSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) != CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) == CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) == CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnorderedSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) == CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrderedSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) != CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreaterSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) != CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLessSignaling(d128 x, d128 y) => comparePartialSignaling754(x, y) != CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqualSignaling(d128 x, d128 y)
    {
        int r = comparePartialSignaling754(x, y);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqualSignaling(d128 x, d128 y)
    {
        int r = comparePartialSignaling754(x, y);
        return r == CMP754_GT || r == CMP754_EQ;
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
                ctxSignalInvalidOperation_ctxnull(ctx, InvalidCause.CAUSE_SNAN_OPERAND);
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
            ctxSignalInvalidOperation_ctxnull(ctx, cause);
            return CMP754_UNORDERED;
        }
        return compareNonFinite(x, y);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartial_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx);

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static int d128_comparePartialSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx);

    // --- quiet Boolean predicates (ctx) ---

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isEqual_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) == CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqual_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) != CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLess_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) == CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreater_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) == CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnordered_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) == CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrdered_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) != CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreater_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) != CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLess_ctx(d128 x, d128 y, context ctx) => comparePartialQuiet754_ctx(x, y, ctx) != CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqual_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialQuiet754_ctx(x, y, ctx);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqual_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialQuiet754_ctx(x, y, ctx);
        return r == CMP754_GT || r == CMP754_EQ;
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
    public static bool d128_isEqualSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) == CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotEqualSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) != CMP754_EQ;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) == CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) == CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isUnorderedSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) == CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isOrderedSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) != CMP754_UNORDERED;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotGreaterSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) != CMP754_GT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isNotLessSignaling_ctx(d128 x, d128 y, context ctx) => comparePartialSignaling754_ctx(x, y, ctx) != CMP754_LT;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isLessEqualSignaling_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialSignaling754_ctx(x, y, ctx);
        return r == CMP754_LT || r == CMP754_EQ;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool d128_isGreaterEqualSignaling_ctx(d128 x, d128 y, context ctx)
    {
        int r = comparePartialSignaling754_ctx(x, y, ctx);
        return r == CMP754_GT || r == CMP754_EQ;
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
