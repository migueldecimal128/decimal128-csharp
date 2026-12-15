// IEEE 754-2019 Section 9.2 pown(x, n) = x^n, Go's math/decimal Pown: the special cases
// and the exact powers decided from the coefficients, and the rest computed in multiple
// precision (MultiPrecisionElementary) and rounded once, so that the results are Go's bit
// for bit under ties to even. Go rounds only to nearest with ties to even; the other
// rounding directions round the same 37 digits and sticky bit, which serve any
// direction. The flags are decimal128-c's: zero to a negative power is a division by
// zero, and the rounding signals inexact, overflow and underflow.
//
// In C#: the exact path's word strings are stack words reached through pointers, as in
// decimal128-c, and are not cleared before use (SkipLocalsInit): a product stores its
// first row instead of adding it to zeros, and the power is left in whichever of the
// two buffers holds it.

using System.Runtime.CompilerServices;
using static Decimal128.Internal.PrimitiveTables;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.FinalizeTte;
using static Decimal128.Internal.context;
using static Decimal128.Internal.D128ArithMul;
using static Decimal128.Internal.D128ArithDiv;
using static Decimal128.Internal.MultiPrecisionElementary;
using static Decimal128.Internal.Round05Up;

namespace Decimal128.Internal;

[SkipLocalsInit]
internal static unsafe class D128Pown
{
    // --- small n: the exact power, rounded once ---

    // The exact path keeps c^|n| whole when it fits in this many bits (16 words).
    private const int EXACT_POWER_MAX_BITS = 1024;
    private const int EXACT_POWER_MAX_WORDS = EXACT_POWER_MAX_BITS / 64;

    // The digits the exact path hands to the rounding: the format's 34 and 3 more, as the
    // multiple-precision path does, so a nonzero remainder below them only needs to be
    // marked (Residue.LT_HALF), never compared with a half.
    private const int EXACT_POWER_KEPT_DIGITS = 37;

    private static int trimmedWordCount(ulong* words, int count)
    {
        while (count > 0 && words[count - 1] == 0)
        {
            count--;
        }
        return count;
    }

    private static int wordStringBitLength(ulong* words, int count)
    {
        return (count == 0) ? 0 : 64 * (count - 1) + bitLen_u64(words[count - 1]);
    }

    /// multiplyAddWords returns the high word of a * b + c + d, which fits in 128 bits,
    /// and its low word in lo.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong multiplyAddWords(ulong a, ulong b, ulong c, ulong d, out ulong lo)
    {
        ulong hi = System.Math.BigMul(a, b, out ulong l);
        l += c;
        hi += (l < c) ? 1UL : 0UL;
        l += d;
        hi += (l < d) ? 1UL : 0UL;
        lo = l;
        return hi;
    }

    // multiplyWordStrings sets product (room for aCount + bCount words) to a * b, for
    // aCount >= 1, and returns its word count without leading zero words. The first row
    // is stored, not added, so product needs no clearing.
    private static int multiplyWordStrings(ulong* product, ulong* a, int aCount, ulong* b, int bCount)
    {
        ulong carry = 0;
        ulong ai = a[0];
        for (int j = 0; j < bCount; j++)
        {
            carry = multiplyAddWords(ai, b[j], carry, 0, out product[j]);
        }
        product[bCount] = carry;
        for (int i = 1; i < aCount; i++)
        {
            carry = 0;
            ai = a[i];
            ulong* row = product + i;
            for (int j = 0; j < bCount; j++)
            {
                carry = multiplyAddWords(ai, b[j], row[j], carry, out row[j]);
            }
            row[bCount] = carry;
        }
        return trimmedWordCount(product, aCount + bCount);
    }

    // multiplyWordStringBySmall multiplies words (count words, room for one more) by
    // factor in place and returns the new count.
    private static int multiplyWordStringBySmall(ulong* words, int count, ulong factor)
    {
        ulong carry = 0;
        for (int i = 0; i < count; i++)
        {
            carry = multiplyAddWords(words[i], factor, carry, 0, out words[i]);
        }
        words[count] = carry;
        if (carry != 0)
        {
            return count + 1;
        }
        return trimmedWordCount(words, count);
    }

    // powerOfTenWords sets words (room for WORD_STRING_MAX_WORDS) to 10^digits and returns
    // its word count.
    private static int powerOfTenWords(ulong* words, int digits)
    {
        words[0] = 1;
        int count = 1;
        for (; digits >= 19; digits -= 19)
        {
            count = multiplyWordStringBySmall(words, count, p10lo(19));
        }
        if (digits > 0)
        {
            count = multiplyWordStringBySmall(words, count, p10lo(digits));
        }
        return count;
    }

    // exactCoefficientPower sets one of first and second (room for 2 *
    // EXACT_POWER_MAX_WORDS words each) to coefficient^count, by squaring and multiplying,
    // and returns it, with its word count in powerWords. The caller has checked that the
    // power fits in EXACT_POWER_MAX_BITS; the two buffers take turns as the product.
    private static ulong* exactCoefficientPower(ulong* first, ulong* second, ulong* coefficient, int coefficientWords,
                                                ulong count, out int powerWords)
    {
        ulong* current = first;
        ulong* next = second;
        current[0] = coefficient[0];
        if (coefficientWords > 1)
        {
            current[1] = coefficient[1];
        }
        int currentWords = coefficientWords;
        for (int bit = bitLen_u64(count) - 2; bit >= 0; bit--)
        {
            currentWords = multiplyWordStrings(next, current, currentWords, current, currentWords);
            ulong* swap = current;
            current = next;
            next = swap;
            if (((count >> bit) & 1) != 0)
            {
                currentWords = multiplyWordStrings(next, current, currentWords, coefficient, coefficientWords);
                swap = current;
                current = next;
                next = swap;
            }
        }
        powerWords = currentWords;
        return current;
    }

    // decimalDigitsAtMost returns a lower bound on the number of decimal digits of a
    // positive integer of bitLength bits: the true count or one less.
    private static int decimalDigitsAtMost(int bitLength)
    {
        return (int)(((long)(bitLength - 1) * 1233) >> 12) + 1;
    }

    // pownByExactPower computes x^n, for a finite nonzero x and |n| >= 2, from the exact
    // integer power of x's coefficient, rounded once: correctly rounded, so the result is
    // the one Go gives. It returns false, and leaves the work to the multiple-precision
    // path, when the power would not fit in EXACT_POWER_MAX_BITS or when the result is
    // exact (whose exponent then follows the preferred one).
    private static bool pownByExactPower(d128 x, int n, Round rounding, context? ctxnull, out d128 result)
    {
        result = default;
        U128 c128 = d128.d128_u128(x);
        ulong* coefficient = stackalloc ulong[2];
        coefficient[0] = (ulong)c128.dw0;
        coefficient[1] = (ulong)c128.dw1;
        int exponent = d128.d128_qExp(x);
        // Without trailing zeros, the power has none either, so a power longer than the
        // kept digits is never exact.
        while (true)
        {
            ulong remainder;
            ulong high = coefficient[1] / 10;
            ulong low = divide128By64(coefficient[1] - high * 10, coefficient[0], 10, out remainder);
            if (remainder != 0)
            {
                break;
            }
            coefficient[0] = low;
            coefficient[1] = high;
            exponent++;
        }
        int coefficientWords = (coefficient[1] != 0) ? 2 : 1;
        ulong count = (n < 0) ? (ulong)(-(long)n) : (ulong)n;
        int coefficientBits = wordStringBitLength(coefficient, coefficientWords);
        if ((ulong)coefficientBits * count > EXACT_POWER_MAX_BITS)
        {
            return false;
        }
        if (n > 0 && (ulong)coefficientBits * count <= 126)
        {
            // The power has at most coefficientBits * count bits: the check on powerBits
            // below, made before the power is computed.
            return false;
        }
        bool negative = d128.d128_signFlag(x) && (n & 1) != 0;
        ulong* first = stackalloc ulong[2 * EXACT_POWER_MAX_WORDS];
        ulong* second = stackalloc ulong[2 * EXACT_POWER_MAX_WORDS];
        int powerWords;
        ulong* power = exactCoefficientPower(first, second, coefficient, coefficientWords, count, out powerWords);
        int powerBits = wordStringBitLength(power, powerWords);
        long powerExponent = (long)exponent * (long)count;
        bool remainderNonzero;
        ulong* kept = stackalloc ulong[WORD_STRING_MAX_WORDS + 2]; // dividend words - divisor words + 2
        ulong* ten = stackalloc ulong[WORD_STRING_MAX_WORDS];
        long keptExponent;
        if (n > 0)
        {
            if (powerBits <= 126)
            {
                return false; // at most 38 digits: exact, or the multiple-precision path is as quick
            }
            // Drop all but the first 37 or 38 digits: power / 10^dropped.
            int dropped = decimalDigitsAtMost(powerBits) - EXACT_POWER_KEPT_DIGITS;
            int tenWords = powerOfTenWords(ten, dropped);
            remainderNonzero = divideWordStrings(kept, power, powerWords, ten, tenWords);
            keptExponent = powerExponent + dropped;
        }
        else
        {
            // 1 / (power * 10^powerExponent) = (10^scale / power) * 10^(-scale -
            // powerExponent), with scale such that the quotient has 36 or 37 digits.
            int scale = decimalDigitsAtMost(powerBits) + EXACT_POWER_KEPT_DIGITS - 1;
            int tenWords = powerOfTenWords(ten, scale);
            remainderNonzero = divideWordStrings(kept, ten, tenWords, power, powerWords);
            keptExponent = -(long)scale - powerExponent;
        }
        if (!remainderNonzero)
        {
            return false; // exact: the multiple-precision path gives the preferred exponent
        }
        // keptExponent is within a few million of zero: |exponent| <= 6177 + 33 and count
        // <= EXACT_POWER_MAX_BITS; finalize overflows or underflows it as needed.
        U128 keptCoefficient = U128Arith.fromLoHi_128_64x64((long)kept[0], (long)kept[1]);
        result = finalize_128_ctxnull(negative, (int)keptExponent, keptCoefficient, Residue.LT_HALF, rounding,
                                               ctxnull);
        return true;
    }

    // --- ladder ---

    public static d128 d128_pown_tte(d128 x, int n)
    {
        return d128_pown_rnd_ctxnull(x, n, Round.ROUND_TIES_TO_EVEN, null);
    }
    public static d128 d128_pown_rnd(d128 x, int n, Round rnd)
    {
        return d128_pown_rnd_ctxnull(x, n, rnd, null);
    }
    public static d128 d128_pown_ctx(d128 x, int n, context ctx)
    {
        return d128_pown_rnd_ctxnull(x, n, ctx.round, ctx);
    }

    // IEEE 754-2019 Section 9.2 pown(x, n): x raised to a signed integer power, correctly
    // rounded in every rounding direction.
    public static d128 d128_pown_rnd_ctxnull(d128 x, int n, Round rounding, context? ctxnull)
    {
        if (rounding == Round.ROUND_05_UP)
        {
            // Cold route: toward zero, then fix the last digit (Round05Up.cs).
            context tz = newContextRound(Round.ROUND_TOWARD_ZERO);
            d128 t = d128_pown_rnd_ctxnull(x, n, Round.ROUND_TOWARD_ZERO, tz);
            return round05Up_finish_ctxnull(t, tz.flags, ctxnull);
        }
        if (d128.d128_isNAN(x))
        {
            // pown(x, 0) is 1 unless x is a signaling NaN (IEEE 754-2019 Section 9.2).
            if (n == 0 && d128.d128_isQNAN(x))
            {
                return d128.d128_fromInt64(1);
            }
            return ctxNanOperand1_ctxnull(ctxnull, x);
        }
        if (d128.d128_isFIN(x) && !d128.d128_isZER(x))
        {
            // One correctly rounded operation, whose preferred exponent is pown's n *
            // Q(x): the same result as the evaluation below, without it.
            if (n == 1)
            {
                return x;
            }
            if (n == 2)
            {
                return d128_square_rnd_ctxnull(x, rounding, ctxnull);
            }
            if (n == -1)
            {
                return d128_divide_rnd_ctxnull(d128.d128_fromInt64(1), x, rounding, ctxnull);
            }
            if (n == 0)
            {
                return d128.d128_fromInt64(1);
            }
            d128 result;
            if (pownByExactPower(x, n, rounding, ctxnull, out result))
            {
                return result;
            }
        }
        UnpackedDecimal dx = unpackedFromD128(x);
        UnroundedResult r = multiPrecisionPown128(dx, n);
        if (r.value.kind == UnpackedKind.UNPACKED_INFINITY)
        {
            if (dx.kind == UnpackedKind.UNPACKED_FINITE)
            {
                return ctxSignalDivByZero_ctxnull(ctxnull, r.value.negative); // 0^(n<0)
            }
            return d128.d128_infinity(r.value.negative); // inf^(n>0)
        }
        // c has 37 digits when sticky is set, so the rounding drops at least three and the
        // fraction below c's last digit only breaks a tie among them.
        return roundUnroundedResult_ctxnull(r, rounding, ctxnull);
    }

    // --- exact builders ---

    /// +/-1 carrying quantum exponent `qExp` (in [-33, 0]); coefficient is 10^(-qExp).
    internal static d128 d128_oneWithQExp(bool sign, int qExp)
    {
        int p = -qExp;
        U128 coeff = U128Arith.fromLoHi_128_64x64(pow10_128_dw0(p), pow10_128_dw1(p));
        return d128.d128Pack(sign, qExp, coeff.dw0, coeff.dw1);
    }
}
