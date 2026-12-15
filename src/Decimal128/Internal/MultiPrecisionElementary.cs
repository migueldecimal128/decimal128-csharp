// SPDX-License-Identifier: MIT
// A small multiple-precision binary floating-point arithmetic, and the correctly
// rounded evaluation built on it: a port of decimal128-c's MultiPrecisionElementary.c,
// itself a port of Go's math/decimal (internal/decimal mp.go and elementary.go), so that
// exp, log, log10, rootn, pow, pown and compound give Go's results bit for bit. exp10,
// ln(1 + x), log2(1 + x), log10(1 + x), e^x - 1 and 10^x - 1, which Go does not have, use
// the same evaluation.
//
// Every operation takes its precision n, in 64-bit words, and truncates its result
// toward zero to n words. An evaluation computes its value at 3 words, takes 37 digits
// (the format's 34 and 3 more), and redoes it at twice the precision if an error of the
// evaluation could change those digits (Ziv's strategy).
//
// Function by function it follows the C, so that its results are the C's; each
// function's comment gives the Go name it ports. In C#:
//   - the word arithmetic is unsafe code over ulong pointers, as the C's is over
//     uint64_t pointers: Go's slices are a pointer and a length (MultiWordFloat), and the
//     constant tables are in native memory (ElementaryTables). Values the C returns
//     through pointers come back through out and ref parameters;
//   - the words of an evaluation come from a store (WordArena): a 128-word store on the
//     stack first, which every pass in the test inputs fits, and the full 4096-word store
//     of the C, a pinned array allocated then, only for a pass that does not fit in it
//     (see evaluateWithRisingPrecision). The class skips the zeroing of its stack
//     memory (SkipLocalsInit), as the C leaves it uninitialized;
//   - Go's bits.Mul64 is Math.BigMul (FinalizeTte.mul64), and bits.Add64 / bits.Sub64 are
//     FinalizeTte's add64 / sub64;
//   - C#'s shifts take the count mod 64, so a shift the C guards (shiftRightOrZero) stays
//     guarded, and every other shift is by less than 64 as in the C.

using System;
using System.Numerics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using static Decimal128.Internal.Finalize;
using static Decimal128.Internal.FinalizeTte;
using static Decimal128.Internal.ElementaryTables;

namespace Decimal128.Internal;

/// An unsigned 128-bit integer (Go's bid.Uint128).
internal struct UnsignedInt128
{
    public ulong lo;
    public ulong hi;

    public UnsignedInt128(ulong hi, ulong lo)
    {
        this.lo = lo;
        this.hi = hi;
    }
}

/// The kinds of an UnpackedDecimal, as Go's bid.Kind.
internal enum UnpackedKind : int
{
    UNPACKED_FINITE = 0,
    UNPACKED_INFINITY = 1,
    UNPACKED_NAN = 2
}

/// An unpacked decimal (Go's dec): a finite one is (-1)^negative * coefficient *
/// 10^exponent.
internal struct UnpackedDecimal
{
    public UnpackedKind kind;
    public bool negative;
    public UnsignedInt128 coefficient;
    public int exponent;

    public UnpackedDecimal(UnpackedKind kind, bool negative, UnsignedInt128 coefficient, int exponent)
    {
        this.kind = kind;
        this.negative = negative;
        this.coefficient = coefficient;
        this.exponent = exponent;
    }
}

/// A value to be rounded (Go's result): for a finite one, (-1)^negative * (coefficient +
/// f) * 10^exponent, with f zero unless sticky is set, and then strictly between 0 and 1.
internal struct UnroundedResult
{
    public UnpackedDecimal value;
    public bool sticky;

    public UnroundedResult(UnpackedDecimal value, bool sticky)
    {
        this.value = value;
        this.sticky = sticky;
    }
}

[SkipLocalsInit]
internal static unsafe class MultiPrecisionElementary
{
    // MARK: - Words

    /// shiftRightOrZero is Go's shr.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong shiftRightOrZero(ulong x, int s)
    {
        return (s >= 64) ? 0UL : x >> s;
    }

    /// leadingZeros64 is Go's lz64.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int leadingZeros64(ulong x)
    {
        return BitOperations.LeadingZeroCount(x);
    }

    /// bitLength64 is Go's len64.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int bitLength64(ulong x)
    {
        return 64 - BitOperations.LeadingZeroCount(x);
    }

    /// pow10_64 returns 10^k, for k in [0, 19].
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong pow10_64(int k)
    {
        return p10lo(k);
    }

    /// divide128By64 is Go's bits.Div64, for hi < d: the quotient of hi*2^64 + lo by d and
    /// its remainder (the C's udiv128; Hacker's Delight's divlu, on 32-bit halves).
    internal static ulong divide128By64(ulong hi, ulong lo, ulong d, out ulong rem)
    {
        const ulong b = 1UL << 32;
        int s = BitOperations.LeadingZeroCount(d);
        ulong v = d << s;
        ulong vn1 = v >> 32;
        ulong vn0 = v & 0xffffffffUL;
        ulong un32 = (s == 0) ? hi : ((hi << s) | (lo >> (64 - s)));
        ulong un10 = lo << s;
        ulong un1 = un10 >> 32;
        ulong un0 = un10 & 0xffffffffUL;
        ulong q1 = un32 / vn1;
        ulong rhat = un32 - q1 * vn1;
        while (q1 >= b || q1 * vn0 > ((rhat << 32) | un1))
        {
            q1 -= 1;
            rhat += vn1;
            if (rhat >= b)
            {
                break;
            }
        }
        ulong un21 = (un32 << 32) + un1 - q1 * v;
        ulong q0 = un21 / vn1;
        rhat = un21 - q0 * vn1;
        while (q0 >= b || q0 * vn0 > ((rhat << 32) | un0))
        {
            q0 -= 1;
            rhat += vn1;
            if (rhat >= b)
            {
                break;
            }
        }
        rem = ((un21 << 32) + un0 - q0 * v) >> s;
        return (q1 << 32) + q0;
    }

    /// minInt is Go's built-in min or max.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int minInt(int a, int b)
    {
        return (a < b) ? a : b;
    }

    /// maxInt is Go's built-in min or max.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int maxInt(int a, int b)
    {
        return (a > b) ? a : b;
    }

    /// minInt64 is Go's built-in min or max.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static long minInt64(long a, long b)
    {
        return (a < b) ? a : b;
    }

    /// maxInt64 is Go's built-in min or max.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static long maxInt64(long a, long b)
    {
        return (a > b) ? a : b;
    }

    /// copyWords copies k words from s to d, ascending, so d may overlap s from below (the
    /// C's memmove and memcpy). Up to six words are stored one by one: a library copy costs
    /// more than the copy at the sizes these evaluations use (3 to 6 words at the first
    /// precision).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void copyWords(ulong* d, ulong* s, int k)
    {
        if (k > 6)
        {
            Buffer.MemoryCopy(s, d, (long)k * sizeof(ulong), (long)k * sizeof(ulong));
            return;
        }
        if (k > 0)
        {
            d[0] = s[0];
        }
        if (k > 1)
        {
            d[1] = s[1];
        }
        if (k > 2)
        {
            d[2] = s[2];
        }
        if (k > 3)
        {
            d[3] = s[3];
        }
        if (k > 4)
        {
            d[4] = s[4];
        }
        if (k > 5)
        {
            d[5] = s[5];
        }
    }

    /// zeroWords sets k words of d to 0 (the C's memset), storing up to six one by one, as
    /// copyWords does.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void zeroWords(ulong* d, int k)
    {
        if (k > 6)
        {
            new Span<ulong>(d, k).Clear();
            return;
        }
        if (k > 0)
        {
            d[0] = 0;
        }
        if (k > 1)
        {
            d[1] = 0;
        }
        if (k > 2)
        {
            d[2] = 0;
        }
        if (k > 3)
        {
            d[3] = 0;
        }
        if (k > 4)
        {
            d[4] = 0;
        }
        if (k > 5)
        {
            d[5] = 0;
        }
    }

    // MARK: - Multi-word floats (Go's mpf) and the arena

    /// A MultiWordFloat (Go's mpf) is the number (-1)^negative * words * 2^binaryExponent,
    /// where words is the integer whose wordCount words, least significant first, are at
    /// words. A nonzero MultiWordFloat returned by a function here is normalized: the top
    /// bit of its last word is set. wordCount 0 is zero (Go's nil slice).
    private struct MultiWordFloat
    {
        public ulong* words;
        public int wordCount;
        public int binaryExponent;
        public bool negative;

        public MultiWordFloat(ulong* words, int wordCount, int binaryExponent, bool negative)
        {
            this.words = words;
            this.wordCount = wordCount;
            this.binaryExponent = binaryExponent;
            this.negative = negative;
        }
    }

    private static MultiWordFloat MULTI_WORD_FLOAT_ZERO => new MultiWordFloat(null, 0, 0, false);

    /// binaryExponentAbove (Go's top) returns the exponent of the power of two just above |x|.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int binaryExponentAbove(MultiWordFloat x)
    {
        return x.binaryExponent + 64 * x.wordCount;
    }

    /// The words of one evaluation (Go's arena). overflowed is set when a request does not
    /// fit, and the evaluation's value is not used. In the small store
    /// (evaluateWithRisingPrecision) such a request is given words of the full store,
    /// allocated then, so that the pass goes on over words of its own. In the full store it
    /// is given the store's first words again, so that nothing is written outside it
    /// (evaluateWithRisingPrecision sizes its precisions to the full store; this is the
    /// backstop, as in the C).
    private struct WordArena
    {
        public ulong* words;
        public int used;
        public int capacity;
        public bool overflowed;
        public ulong[]? fullStoreArray; // the small store's spill, pinned: the full store
        public ulong* fullStore;
        public int fullStoreUsed;

        public WordArena(ulong* words, int capacity)
        {
            this.words = words;
            this.used = 0;
            this.capacity = capacity;
            this.overflowed = false;
            this.fullStoreArray = null;
            this.fullStore = null;
            this.fullStoreUsed = 0;
        }
    }

    /// arenaTakeWords is Go's arenaWords.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong* arenaTakeWords(ref WordArena a, int k)
    {
        if (a.used + k > a.capacity)
        {
            return arenaTakeWordsBeyond(ref a, k);
        }
        ulong* w = a.words + a.used;
        a.used += k;
        return w;
    }

    /// arenaTakeWordsBeyond answers a request the store has no room for (see WordArena).
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static ulong* arenaTakeWordsBeyond(ref WordArena a, int k)
    {
        a.overflowed = true;
        if (a.capacity >= EVALUATION_STORE_WORDS)
        {
            return a.words; // k is far below capacity: see evaluateWithRisingPrecision
        }
        if (a.fullStoreArray == null)
        {
            a.fullStoreArray = GC.AllocateUninitializedArray<ulong>(EVALUATION_STORE_WORDS, pinned: true);
            a.fullStore = (ulong*)Unsafe.AsPointer(ref MemoryMarshal.GetArrayDataReference(a.fullStoreArray));
        }
        if (a.fullStoreUsed + k > EVALUATION_STORE_WORDS)
        {
            a.fullStoreUsed = 0; // past any pass the small store serves: its value is not used anyway
        }
        ulong* w = a.fullStore + a.fullStoreUsed;
        a.fullStoreUsed += k;
        return w;
    }

    /// arenaTakeZeroedWords is Go's arenaZeros.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong* arenaTakeZeroedWords(ref WordArena a, int k)
    {
        ulong* w = arenaTakeWords(ref a, k);
        zeroWords(w, k);
        return w;
    }

    /// arenaCurrentMark is Go's arenaMark.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int arenaCurrentMark(ref WordArena a)
    {
        return a.used;
    }

    /// arenaReleaseToMark is Go's arenaRelease.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static void arenaReleaseToMark(ref WordArena a, int m)
    {
        a.used = m;
    }

    /// arenaReleaseKeeping (Go's ret) gives back the words handed out since m, and returns x
    /// in words of its own (x may be among those given back).
    private static MultiWordFloat arenaReleaseKeeping(ref WordArena a, int m, MultiWordFloat x)
    {
        arenaReleaseToMark(ref a, m);
        if (x.wordCount == 0)
        {
            return x;
        }
        ulong* w = arenaTakeWords(ref a, x.wordCount);
        if (w != x.words)
        {
            copyWords(w, x.words, x.wordCount);
        }
        x.words = w;
        return x;
    }

    /// copyIntoSlot (Go's mpKeep) copies x, of at most the slot's words, into slot.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static MultiWordFloat copyIntoSlot(ulong* slot, MultiWordFloat x)
    {
        if (x.wordCount == 0)
        {
            return x;
        }
        if (slot != x.words)
        {
            copyWords(slot, x.words, x.wordCount);
        }
        x.words = slot;
        return x;
    }

    /// normalizeIntoWords (Go's mpNormTo) sets m (n words), which must not overlap w, to the
    /// first n words of the integer w (l words), and returns (-1)^neg * w * 2^exp truncated
    /// to them.
    private static MultiWordFloat normalizeIntoWords(ulong* m, int n, ulong* w, int l, int exp, bool neg)
    {
        while (l > 0 && w[l - 1] == 0)
        {
            l--;
        }
        if (l == 0)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        int lz = leadingZeros64(w[l - 1]);
        int d = l - n;
        if (d >= 0)
        {
            ulong* s = w + d;
            if (lz == 0)
            {
                copyWords(m, s, n);
            }
            else
            {
                ulong lo = (d > 0) ? w[d - 1] : 0;
                for (int i = 0; i < n; i++)
                {
                    ulong hi = s[i];
                    m[i] = (hi << lz) | (lo >> (64 - lz));
                    lo = hi;
                }
            }
            return new MultiWordFloat(m, n, exp + 64 * d - lz, neg);
        }
        for (int i = n - 1; i >= 0; i--)
        {
            int j = l - n + i;
            ulong hi = 0, lo = 0;
            if (j >= 0)
            {
                hi = w[j];
            }
            if (j >= 1)
            {
                lo = w[j - 1];
            }
            m[i] = hi << lz;
            if (lz != 0)
            {
                m[i] |= lo >> (64 - lz);
            }
        }
        return new MultiWordFloat(m, n, exp + 64 * (l - n) - lz, neg);
    }

    /// normalizeInArena is Go's mpNorm.
    private static MultiWordFloat normalizeInArena(ref WordArena a, int n, ulong* w, int l, int exp, bool neg)
    {
        return normalizeIntoWords(arenaTakeWords(ref a, n), n, w, l, exp, neg);
    }

    /// floatFromWord is Go's mpWord.
    private static MultiWordFloat floatFromWord(ref WordArena a, int n, ulong w)
    {
        if (w == 0)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        ulong* m = arenaTakeZeroedWords(ref a, n);
        int lz = leadingZeros64(w);
        m[n - 1] = w << lz;
        return new MultiWordFloat(m, n, 64 * (1 - n) - lz, false);
    }

    /// floatFromUnsigned128 is Go's mpInt.
    private static MultiWordFloat floatFromUnsigned128(ref WordArena a, int n, ulong hi, ulong lo)
    {
        if (hi == 0)
        {
            return floatFromWord(ref a, n, lo);
        }
        ulong* m = arenaTakeZeroedWords(ref a, n);
        int lz = leadingZeros64(hi);
        if (lz != 0)
        {
            hi = (hi << lz) | (lo >> (64 - lz));
            lo = lo << lz;
        }
        m[n - 1] = hi;
        if (n >= 2)
        {
            m[n - 2] = lo;
        }
        return new MultiWordFloat(m, n, 64 * (2 - n) - lz, false);
    }

    /// negateFloat is Go's mpNeg.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static MultiWordFloat negateFloat(MultiWordFloat x)
    {
        x.negative = !x.negative;
        return x;
    }

    /// scaleByPowerOfTwo is Go's mpShift.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static MultiWordFloat scaleByPowerOfTwo(MultiWordFloat x, int k)
    {
        if (x.wordCount != 0)
        {
            x.binaryExponent += k;
        }
        return x;
    }

    // MARK: - Three words

    /// topThreeWordsOfProduct (Go's top3) sets z to the first 192 bits of w, the product of
    /// two three-word numbers whose top bits are set, and returns how far it shifted them up.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int topThreeWordsOfProduct(ulong* z, ulong* w)
    {
        int s = (int)(~w[5] >> 63);
        z[0] = (w[3] << s) | shiftRightOrZero(w[2], 64 - s);
        z[1] = (w[4] << s) | shiftRightOrZero(w[3], 64 - s);
        z[2] = (w[5] << s) | shiftRightOrZero(w[4], 64 - s);
        return s;
    }

    /// multiplyThreeWords is Go's mulWords3.
    private static void multiplyThreeWords(ulong* w, ulong* x, ulong* y)
    {
        ulong c, h0, l0, h1, l1, h2, l2;
        h0 = mul64(x[0], y[0], out l0);
        h1 = mul64(x[0], y[1], out l1);
        h2 = mul64(x[0], y[2], out l2);
        ulong w0 = l0;
        ulong w1 = add64(l1, h0, 0, out c);
        ulong w2 = add64(l2, h1, c, out c);
        ulong w3 = h2 + c;

        h0 = mul64(x[1], y[0], out l0);
        h1 = mul64(x[1], y[1], out l1);
        h2 = mul64(x[1], y[2], out l2);
        w1 = add64(w1, l0, 0, out c);
        w2 = add64(w2, l1, c, out c);
        w3 = add64(w3, l2, c, out c);
        ulong w4 = c;
        w2 = add64(w2, h0, 0, out c);
        w3 = add64(w3, h1, c, out c);
        w4 += h2 + c;

        h0 = mul64(x[2], y[0], out l0);
        h1 = mul64(x[2], y[1], out l1);
        h2 = mul64(x[2], y[2], out l2);
        w2 = add64(w2, l0, 0, out c);
        w3 = add64(w3, l1, c, out c);
        w4 = add64(w4, l2, c, out c);
        ulong w5 = c;
        w3 = add64(w3, h0, 0, out c);
        w4 = add64(w4, h1, c, out c);
        w5 += h2 + c;

        w[0] = w0;
        w[1] = w1;
        w[2] = w2;
        w[3] = w3;
        w[4] = w4;
        w[5] = w5;
    }

    /// squareThreeWords is Go's sqrWords3.
    private static void squareThreeWords(ulong* w, ulong* x)
    {
        ulong c, c1, l02, l12;
        ulong h01 = mul64(x[0], x[1], out c1);
        ulong h02 = mul64(x[0], x[2], out l02);
        ulong h12 = mul64(x[1], x[2], out l12);
        ulong c2 = add64(h01, l02, 0, out c);
        ulong c3 = add64(h02, l12, c, out c);
        ulong c4 = h12 + c;

        ulong w0, l1, l2;
        ulong h0 = mul64(x[0], x[0], out w0);
        ulong h1 = mul64(x[1], x[1], out l1);
        ulong h2 = mul64(x[2], x[2], out l2);
        ulong w1 = add64(c1 << 1, h0, 0, out c);
        ulong w2 = add64((c2 << 1) | (c1 >> 63), l1, c, out c);
        ulong w3 = add64((c3 << 1) | (c2 >> 63), h1, c, out c);
        ulong w4 = add64((c4 << 1) | (c3 >> 63), l2, c, out c);
        ulong w5 = (c4 >> 63) + h2 + c;

        w[0] = w0;
        w[1] = w1;
        w[2] = w2;
        w[3] = w3;
        w[4] = w4;
        w[5] = w5;
    }

    /// powerOfThreeWords (Go's powWords3) sets r to b^u for u >= 1, b the three-word number
    /// b * 2^bexp with its top bit set, and returns r's exponent.
    private static int powerOfThreeWords(ulong* r, ulong* b, int bexp, ulong u)
    {
        r[0] = b[0];
        r[1] = b[1];
        r[2] = b[2];
        int exp = bexp;
        ulong* w = stackalloc ulong[6];
        for (int i = bitLength64(u) - 2; i >= 0; i--)
        {
            squareThreeWords(w, r);
            exp = 2 * exp + 3 * 64 - topThreeWordsOfProduct(r, w);
            if (((u >> i) & 1) != 0)
            {
                multiplyThreeWords(w, r, b);
                exp += bexp + 3 * 64 - topThreeWordsOfProduct(r, w);
            }
        }
        return exp;
    }

    // MARK: - Arithmetic

    /// multiplyFloats is Go's mpMul.
    private static MultiWordFloat multiplyFloats(ref WordArena a, int n, MultiWordFloat x, MultiWordFloat y)
    {
        if (x.wordCount == 0 || y.wordCount == 0)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        ulong* r = arenaTakeWords(ref a, n);
        if (n == 3 && x.wordCount <= 3 && y.wordCount <= 3)
        {
            ulong* xs = stackalloc ulong[3];
            ulong* ys = stackalloc ulong[3];
            ulong* w3 = stackalloc ulong[6];
            // xs, ys: the operands' words at the top, zeros below (the C's memcpy into zeros)
            xs[0] = (x.wordCount == 3) ? x.words[0] : 0;
            xs[1] = (x.wordCount == 3) ? x.words[1] : (x.wordCount == 2) ? x.words[0] : 0;
            xs[2] = x.words[x.wordCount - 1];
            ys[0] = (y.wordCount == 3) ? y.words[0] : 0;
            ys[1] = (y.wordCount == 3) ? y.words[1] : (y.wordCount == 2) ? y.words[0] : 0;
            ys[2] = y.words[y.wordCount - 1];
            multiplyThreeWords(w3, xs, ys);
            int exp3 = x.binaryExponent + y.binaryExponent + 64 * (x.wordCount + y.wordCount - 3);
            int shift = topThreeWordsOfProduct(r, w3);
            return new MultiWordFloat(r, 3, exp3 - shift, x.negative != y.negative);
        }
        int m = arenaCurrentMark(ref a);
        int lw = x.wordCount + y.wordCount;
        ulong* w = arenaTakeZeroedWords(ref a, lw);
        for (int i = 0; i < x.wordCount; i++)
        {
            ulong c = 0;
            ulong xi = x.words[i];
            for (int j = 0; j < y.wordCount; j++)
            {
                ulong lo, c1, c2;
                ulong hi = mul64(xi, y.words[j], out lo);
                lo = add64(lo, w[i + j], 0, out c1);
                lo = add64(lo, c, 0, out c2);
                w[i + j] = lo;
                c = hi + c1 + c2;
            }
            w[i + y.wordCount] = c;
        }
        MultiWordFloat z = normalizeIntoWords(r, n, w, lw, x.binaryExponent + y.binaryExponent, x.negative != y.negative);
        arenaReleaseToMark(ref a, m);
        return z;
    }

    /// multiplyFloatByWord is Go's mpMulWord.
    private static MultiWordFloat multiplyFloatByWord(ref WordArena a, int n, MultiWordFloat x, ulong w)
    {
        if (x.wordCount == 0 || w == 0)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        ulong* r = arenaTakeWords(ref a, n);
        int m = arenaCurrentMark(ref a);
        ulong* p = arenaTakeWords(ref a, x.wordCount + 1);
        ulong c = 0;
        for (int i = 0; i < x.wordCount; i++)
        {
            ulong lo, c1;
            ulong hi = mul64(x.words[i], w, out lo);
            p[i] = add64(lo, c, 0, out c1);
            c = hi + c1;
        }
        p[x.wordCount] = c;
        MultiWordFloat z = normalizeIntoWords(r, n, p, x.wordCount + 1, x.binaryExponent, x.negative);
        arenaReleaseToMark(ref a, m);
        return z;
    }

    /// divideBySmallWord (Go's divSmall) returns the quotient and remainder of hi*2^64 + lo
    /// by d, for hi < d < 2^32.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong divideBySmallWord(ulong hi, ulong lo, ulong d, out ulong rem)
    {
        ulong t = (hi << 32) | (lo >> 32);
        ulong qh = t / d;
        ulong r = t - qh * d;
        t = (r << 32) | (lo & 0xffffffffUL);
        ulong ql = t / d;
        rem = t - ql * d;
        return (qh << 32) | ql;
    }

    /// divideFloatByWord is Go's mpDivWord.
    private static MultiWordFloat divideFloatByWord(ref WordArena a, int n, MultiWordFloat x, ulong w)
    {
        if (x.wordCount == 0)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        ulong* r = arenaTakeWords(ref a, n);
        int m = arenaCurrentMark(ref a);
        int k = maxInt(n - x.wordCount, 0) + 1;
        int lq = x.wordCount + k;
        ulong* q = arenaTakeWords(ref a, lq);
        ulong rem = 0;
        if (w >> 32 == 0)
        {
            for (int i = x.wordCount - 1; i >= 0; i--)
            {
                q[i + k] = divideBySmallWord(rem, x.words[i], w, out rem);
            }
            for (int i = k - 1; i >= 0; i--)
            {
                q[i] = divideBySmallWord(rem, 0, w, out rem);
            }
        }
        else
        {
            for (int i = x.wordCount - 1; i >= 0; i--)
            {
                q[i + k] = divide128By64(rem, x.words[i], w, out rem);
            }
            for (int i = k - 1; i >= 0; i--)
            {
                q[i] = divide128By64(rem, 0, w, out rem);
            }
        }
        MultiWordFloat z = normalizeIntoWords(r, n, q, lq, x.binaryExponent - 64 * k, x.negative);
        arenaReleaseToMark(ref a, m);
        return z;
    }

    /// shiftWordsLeft (Go's shlWords) sets r, which is zero and long enough, to w (l words)
    /// * 2^s.
    private static void shiftWordsLeft(ulong* r, ulong* w, int l, int s)
    {
        int ws = s / 64;
        int bs = s % 64;
        for (int i = 0; i < l; i++)
        {
            r[i + ws] |= w[i] << bs;
            if (bs != 0)
            {
                r[i + ws + 1] = w[i] >> (64 - bs);
            }
        }
    }

    /// compareMagnitudes is Go's mpCmpAbs.
    private static int compareMagnitudes(MultiWordFloat x, MultiWordFloat y)
    {
        if (x.wordCount == 0 && y.wordCount == 0)
        {
            return 0;
        }
        if (x.wordCount == 0)
        {
            return -1;
        }
        if (y.wordCount == 0)
        {
            return 1;
        }
        if (binaryExponentAbove(x) != binaryExponentAbove(y))
        {
            return (binaryExponentAbove(x) < binaryExponentAbove(y)) ? -1 : 1;
        }
        int i = x.wordCount - 1, j = y.wordCount - 1;
        for (; i >= 0 && j >= 0; i--, j--)
        {
            if (x.words[i] != y.words[j])
            {
                return (x.words[i] < y.words[j]) ? -1 : 1;
            }
        }
        for (; i >= 0; i--)
        {
            if (x.words[i] != 0)
            {
                return 1;
            }
        }
        for (; j >= 0; j--)
        {
            if (y.words[j] != 0)
            {
                return -1;
            }
        }
        return 0;
    }

    /// addFloats is Go's mpAdd.
    private static MultiWordFloat addFloats(ref WordArena a, int n, MultiWordFloat x, MultiWordFloat y)
    {
        if (x.wordCount == 0)
        {
            return normalizeInArena(ref a, n, y.words, y.wordCount, y.binaryExponent, y.negative);
        }
        if (y.wordCount == 0)
        {
            return normalizeInArena(ref a, n, x.words, x.wordCount, x.binaryExponent, x.negative);
        }
        if (binaryExponentAbove(x) < binaryExponentAbove(y))
        {
            MultiWordFloat t = x;
            x = y;
            y = t;
        }
        if (binaryExponentAbove(x) - binaryExponentAbove(y) > 64 * n + 64)
        {
            return normalizeInArena(ref a, n, x.words, x.wordCount, x.binaryExponent, x.negative);
        }
        bool sub = x.negative != y.negative;
        if (sub && compareMagnitudes(x, y) < 0)
        {
            MultiWordFloat t = x;
            x = y;
            y = t;
        }
        ulong* r = arenaTakeWords(ref a, n);
        int m = arenaCurrentMark(ref a);
        int e = minInt(x.binaryExponent, y.binaryExponent);
        int sx = x.binaryExponent - e, sy = y.binaryExponent - e;
        int l = maxInt(x.wordCount + sx / 64, y.wordCount + sy / 64) + 2;
        ulong* p = arenaTakeZeroedWords(ref a, l);
        shiftWordsLeft(p, x.words, x.wordCount, sx);
        int ws = sy / 64;
        int bs = sy % 64;
        ulong c = 0, low = 0;
        ulong* tw = p + ws;
        if (sub)
        {
            for (int i = 0; i < y.wordCount; i++)
            {
                ulong w = y.words[i];
                ulong v = (w << bs) | low;
                low = 0;
                if (bs != 0)
                {
                    low = w >> (64 - bs);
                }
                tw[i] = sub64(tw[i], v, c, out c);
            }
            for (int i = y.wordCount; (c | low) != 0; i++)
            {
                tw[i] = sub64(tw[i], low, c, out c);
                low = 0;
            }
        }
        else
        {
            for (int i = 0; i < y.wordCount; i++)
            {
                ulong w = y.words[i];
                ulong v = (w << bs) | low;
                low = 0;
                if (bs != 0)
                {
                    low = w >> (64 - bs);
                }
                tw[i] = add64(tw[i], v, c, out c);
            }
            for (int i = y.wordCount; (c | low) != 0; i++)
            {
                tw[i] = add64(tw[i], low, c, out c);
                low = 0;
            }
        }
        MultiWordFloat z = normalizeIntoWords(r, n, p, l, e, x.negative);
        arenaReleaseToMark(ref a, m);
        return z;
    }

    /// subtractFloats is Go's mpSub.
    private static MultiWordFloat subtractFloats(ref WordArena a, int n, MultiWordFloat x, MultiWordFloat y)
    {
        return addFloats(ref a, n, x, negateFloat(y));
    }

    /// wordReciprocal (Go's reciprocal) returns floor((2^128-1)/d) - 2^64 for d with its top
    /// bit set.
    private static ulong wordReciprocal(ulong d)
    {
        return divide128By64(~d, ~0UL, d, out _);
    }

    /// divideByReciprocal (Go's divRecip) returns the quotient and remainder of hi*2^64 + lo
    /// by d, whose top bit is set and whose reciprocal is inv, for hi < d.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static ulong divideByReciprocal(ulong hi, ulong lo, ulong d, ulong inv, out ulong rem)
    {
        ulong q0, c;
        ulong q = mul64(inv, hi, out q0);
        q0 = add64(q0, lo, 0, out c);
        q = add64(q, hi, c, out c);
        q++;
        ulong r = lo - q * d;
        if (r > q0)
        {
            q--;
            r += d;
        }
        if (r >= d)
        {
            q++;
            r -= d;
        }
        rem = r;
        return q;
    }

    /// divideWords (Go's divWords) sets q (lq words) to the quotient of the integer u (lu
    /// words) by v (nv words), whose top bit is set. The top word of u is zero, lq = lu - nv,
    /// and u is overwritten.
    private static void divideWords(ulong* q, int lq, ulong* u, ulong* v, int nv)
    {
        ulong inv = wordReciprocal(v[nv - 1]);
        if (nv == 1)
        {
            ulong r = 0;
            for (int i = lq - 1; i >= 0; i--)
            {
                q[i] = divideByReciprocal(r, u[i], v[0], inv, out r);
            }
            return;
        }
        ulong vn1 = v[nv - 1], vn2 = v[nv - 2];
        for (int j = lq - 1; j >= 0; j--)
        {
            ulong qhat = ~0UL;
            ulong ujn = u[j + nv];
            if (ujn < vn1)
            {
                ulong rhat;
                qhat = divideByReciprocal(ujn, u[j + nv - 1], vn1, inv, out rhat);
                while (true)
                {
                    ulong lo;
                    ulong hi = mul64(qhat, vn2, out lo);
                    if (hi < rhat || (hi == rhat && lo <= u[j + nv - 2]))
                    {
                        break;
                    }
                    qhat--;
                    rhat += vn1;
                    if (rhat < vn1)
                    {
                        break;
                    }
                }
            }
            ulong borrow = 0, carry = 0;
            for (int i = 0; i < nv; i++)
            {
                ulong lo, c;
                ulong hi = mul64(qhat, v[i], out lo);
                lo = add64(lo, carry, 0, out c);
                carry = hi + c;
                u[j + i] = sub64(u[j + i], lo, borrow, out borrow);
            }
            u[j + nv] = sub64(u[j + nv], carry, borrow, out borrow);
            if (borrow != 0)
            {
                qhat--;
                ulong c = 0;
                for (int i = 0; i < nv; i++)
                {
                    u[j + i] = add64(u[j + i], v[i], c, out c);
                }
                u[j + nv] += c;
            }
            q[j] = qhat;
        }
    }

    /// divideFloats is Go's mpDiv.
    private static MultiWordFloat divideFloats(ref WordArena a, int n, MultiWordFloat x, MultiWordFloat y)
    {
        if (x.wordCount == 0)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        ulong* r = arenaTakeWords(ref a, n);
        int m = arenaCurrentMark(ref a);
        int k = maxInt(n + 1 + y.wordCount - x.wordCount, 0);
        int lu = k + x.wordCount + 1;
        ulong* u = arenaTakeWords(ref a, lu);
        zeroWords(u, k);
        copyWords(u + k, x.words, x.wordCount);
        u[lu - 1] = 0;
        int lq = lu - y.wordCount;
        ulong* q = arenaTakeWords(ref a, lq);
        divideWords(q, lq, u, y.words, y.wordCount);
        MultiWordFloat z = normalizeIntoWords(r, n, q, lq, x.binaryExponent - 64 * k - y.binaryExponent,
                                              x.negative != y.negative);
        arenaReleaseToMark(ref a, m);
        return z;
    }

    /// The most words divideWordStrings takes in its dividend or its divisor.
    internal const int WORD_STRING_MAX_WORDS = 24;

    /// divideWordStrings sets quotient to floor(dividend / divisor), where both are
    /// unsigned integers stored as words, least significant first, and returns whether the
    /// remainder is nonzero. divisor's top word is not zero, divisorCount <= dividendCount
    /// <= WORD_STRING_MAX_WORDS, and quotient has room for dividendCount - divisorCount + 2
    /// words, the top ones zero.
    internal static bool divideWordStrings(ulong* quotient, ulong* dividend, int dividendCount,
                                           ulong* divisor, int divisorCount)
    {
        if (divisorCount == 1)
        {
            // One word: the reciprocal division (divideByReciprocal) on the divisor
            // shifted up to set its top bit, and the dividend shifted with it.
            int shift1 = leadingZeros64(divisor[0]);
            ulong normalized = divisor[0] << shift1;
            ulong inverse = wordReciprocal(normalized);
            ulong remainder = (shift1 == 0) ? 0 : dividend[dividendCount - 1] >> (64 - shift1);
            for (int i = dividendCount - 1; i >= 0; i--)
            {
                ulong below = (i > 0) ? dividend[i - 1] : 0;
                ulong word = (shift1 == 0) ? dividend[i] : ((dividend[i] << shift1) | (below >> (64 - shift1)));
                quotient[i] = divideByReciprocal(remainder, word, normalized, inverse, out remainder);
            }
            quotient[dividendCount] = 0;
            return remainder != 0;
        }
        // Knuth's algorithm D (divideWords) on the operands shifted so that the
        // divisor's top bit is set, with a zero word on top of the dividend.
        ulong* shiftedDivisor = stackalloc ulong[WORD_STRING_MAX_WORDS];
        ulong* shiftedDividend = stackalloc ulong[WORD_STRING_MAX_WORDS + 2];
        int shift = leadingZeros64(divisor[divisorCount - 1]);
        for (int i = divisorCount - 1; i >= 0; i--)
        {
            ulong below = (i > 0) ? divisor[i - 1] : 0;
            shiftedDivisor[i] = (shift == 0) ? divisor[i] : ((divisor[i] << shift) | (below >> (64 - shift)));
        }
        for (int i = dividendCount; i >= 0; i--)
        {
            ulong word = (i < dividendCount) ? dividend[i] : 0;
            ulong below = (i > 0) ? dividend[i - 1] : 0;
            shiftedDividend[i] = (shift == 0) ? word : ((word << shift) | (below >> (64 - shift)));
        }
        shiftedDividend[dividendCount + 1] = 0;
        int dividendWords = dividendCount + 2;
        divideWords(quotient, dividendWords - divisorCount, shiftedDividend, shiftedDivisor, divisorCount);
        for (int i = 0; i < divisorCount; i++)
        {
            if (shiftedDividend[i] != 0)
            {
                return true;
            }
        }
        return false;
    }

    // MARK: - 128-bit integers

    /// makeUnsigned128 is Go's u128.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static UnsignedInt128 makeUnsigned128(ulong hi, ulong lo)
    {
        return new UnsignedInt128(hi, lo);
    }

    /// powerOfTen128 (Go's pow10U) returns 10^k, for k in [0, 38].
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static UnsignedInt128 powerOfTen128(int k)
    {
        return makeUnsigned128(p10hi(k), p10lo(k));
    }

    /// compareUnsigned128 is Go's cmpU.
    private static int compareUnsigned128(UnsignedInt128 a, UnsignedInt128 b)
    {
        if (a.hi != b.hi)
        {
            return (a.hi < b.hi) ? -1 : 1;
        }
        if (a.lo != b.lo)
        {
            return (a.lo < b.lo) ? -1 : 1;
        }
        return 0;
    }

    /// isOneUnsigned128 is Go's isOneU.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool isOneUnsigned128(UnsignedInt128 a)
    {
        return a.hi == 0 && a.lo == 1;
    }

    /// isZeroUnsigned128 is Go's isZeroU.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static bool isZeroUnsigned128(UnsignedInt128 a)
    {
        return (a.hi | a.lo) == 0;
    }

    /// addUnsigned128 is Go's addU.
    private static UnsignedInt128 addUnsigned128(UnsignedInt128 a, UnsignedInt128 b)
    {
        ulong c;
        ulong lo = add64(a.lo, b.lo, 0, out c);
        ulong hi = add64(a.hi, b.hi, c, out c);
        return makeUnsigned128(hi, lo);
    }

    /// subtractUnsigned128 is Go's subU.
    private static UnsignedInt128 subtractUnsigned128(UnsignedInt128 a, UnsignedInt128 b)
    {
        ulong c;
        ulong lo = sub64(a.lo, b.lo, 0, out c);
        ulong hi = sub64(a.hi, b.hi, c, out c);
        return makeUnsigned128(hi, lo);
    }

    /// multiplyUnsigned128 (Go's mulU) returns a * b and whether it fits in 128 bits.
    private static UnsignedInt128 multiplyUnsigned128(UnsignedInt128 a, UnsignedInt128 b, out bool fits)
    {
        if (a.hi != 0 && b.hi != 0)
        {
            fits = false;
            return makeUnsigned128(0, 0);
        }
        ulong lo, l1, l2, c1, c2;
        ulong hi = mul64(a.lo, b.lo, out lo);
        ulong h1 = mul64(a.hi, b.lo, out l1);
        ulong h2 = mul64(a.lo, b.hi, out l2);
        hi = add64(hi, l1, 0, out c1);
        hi = add64(hi, l2, 0, out c2);
        fits = (h1 | h2 | c1 | c2) == 0;
        return makeUnsigned128(hi, lo);
    }

    /// divideUnsigned128ByWord (Go's divWordU) returns the quotient and remainder of a by d.
    private static UnsignedInt128 divideUnsigned128ByWord(UnsignedInt128 a, ulong d, out ulong rem)
    {
        ulong hi = a.hi / d;
        ulong r = a.hi - hi * d;
        ulong lo = divide128By64(r, a.lo, d, out r);
        rem = r;
        return makeUnsigned128(hi, lo);
    }

    /// bitLengthUnsigned128 is Go's lenU.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static int bitLengthUnsigned128(UnsignedInt128 a)
    {
        if (a.hi != 0)
        {
            return 64 + bitLength64(a.hi);
        }
        return bitLength64(a.lo);
    }

    /// decimalDigitCount128 (Go's digitsU) returns the number of decimal digits of a, and 0
    /// for zero.
    private static int decimalDigitCount128(UnsignedInt128 a)
    {
        int d = (bitLengthUnsigned128(a) * 1233) >> 12;
        if (d < 39 && compareUnsigned128(a, powerOfTen128(d)) >= 0)
        {
            d++;
        }
        return d;
    }

    /// stripTrailingZeros128 (Go's stripU) returns a nonzero a without its trailing decimal
    /// zeros, and how many there were.
    private static UnsignedInt128 stripTrailingZeros128(UnsignedInt128 a, out int n)
    {
        n = 0;
        while ((a.lo & 1) == 0)
        {
            ulong r;
            UnsignedInt128 q = divideUnsigned128ByWord(a, 10, out r);
            if (r != 0)
            {
                break;
            }
            a = q;
            n++;
        }
        return a;
    }

    /// powerUnsigned128 (Go's powU) returns a^n and whether it fits in 128 bits.
    private static UnsignedInt128 powerUnsigned128(UnsignedInt128 a, uint n, out bool ok)
    {
        uint l = (uint)bitLengthUnsigned128(a);
        if (l > 1 && (n >= 128 || (l - 1) * n >= 128))
        {
            ok = false;
            return makeUnsigned128(0, 0);
        }
        UnsignedInt128 r = makeUnsigned128(0, 1);
        for (int i = bitLength64(n) - 1; i >= 0; i--)
        {
            bool fits;
            r = multiplyUnsigned128(r, r, out fits);
            if (!fits)
            {
                ok = false;
                return r;
            }
            if (((n >> i) & 1) != 0)
            {
                r = multiplyUnsigned128(r, a, out fits);
                if (!fits)
                {
                    ok = false;
                    return r;
                }
            }
        }
        ok = true;
        return r;
    }

    // MARK: - Decimals

    /// FAR_EXPONENT is an exponent beyond every format's range in either direction (Go's farExp).
    private const int FAR_EXPONENT = 1 << 24;

    /// clampExponent is Go's clampExp.
    private static int clampExponent(long e)
    {
        return (int)minInt64(maxInt64(e, -FAR_EXPONENT), FAR_EXPONENT);
    }

    /// multiplyExponent (Go's mulExp) returns e * n, limited to +-2*farExp.
    private static long multiplyExponent(int e, long n)
    {
        if (e == 0 || n == 0)
        {
            return 0;
        }
        if (n > FAR_EXPONENT || n < -FAR_EXPONENT)
        {
            if ((e < 0) != (n < 0))
            {
                return -2 * (long)FAR_EXPONENT;
            }
            return 2 * (long)FAR_EXPONENT;
        }
        return (long)e * n;
    }

    private const int DECIMAL128_DIGITS = 34; // decimal128's digits

    /// nanResult is Go's resNaN.
    private static UnroundedResult nanResult()
    {
        return new UnroundedResult(new UnpackedDecimal(UnpackedKind.UNPACKED_NAN, false, default, 0), false);
    }

    /// infinityResult is Go's resInf.
    private static UnroundedResult infinityResult(bool neg)
    {
        return new UnroundedResult(new UnpackedDecimal(UnpackedKind.UNPACKED_INFINITY, neg, default, 0), false);
    }

    /// zeroResult is Go's resZero.
    private static UnroundedResult zeroResult(bool neg, long e)
    {
        return new UnroundedResult(new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, neg, default, clampExponent(e)), false);
    }

    /// oneResult is Go's resOne.
    private static UnroundedResult oneResult()
    {
        return new UnroundedResult(new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, false, makeUnsigned128(0, 1), 0), false);
    }

    /// exactResult (Go's exact) returns the result for the exact value (-1)^neg * c * 10^e,
    /// written with the exponent nearest to pref that the precision allows.
    private static UnroundedResult exactResult(bool neg, UnsignedInt128 c, long e, long pref)
    {
        if (isZeroUnsigned128(c))
        {
            return zeroResult(neg, pref);
        }
        long k = minInt64(e - pref, (long)(DECIMAL128_DIGITS - decimalDigitCount128(c)));
        if (k > 0)
        {
            c = multiplyUnsigned128(c, powerOfTen128((int)k), out _);
            e -= k;
        }
        return new UnroundedResult(new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, neg, c, clampExponent(e)), false);
    }

    /// stripOperandTrailingZeros (Go's strip) returns x, finite and not zero, with no
    /// trailing zeros.
    private static UnsignedInt128 stripOperandTrailingZeros(UnpackedDecimal x, out int e)
    {
        int n;
        UnsignedInt128 c = stripTrailingZeros128(x.coefficient, out n);
        e = x.exponent + n;
        return c;
    }

    /// isExactlyOne is Go's isOne.
    private static bool isExactlyOne(UnsignedInt128 c, int e)
    {
        return isOneUnsigned128(c) && e == 0;
    }

    /// isBelowOne is Go's belowOne.
    private static bool isBelowOne(UnsignedInt128 c, int e)
    {
        return decimalDigitCount128(c) + e <= 0;
    }

    /// isZeroOperand is Go's decIsZero.
    private static bool isZeroOperand(UnpackedDecimal x)
    {
        return x.kind == UnpackedKind.UNPACKED_FINITE && isZeroUnsigned128(x.coefficient);
    }

    /// exactPower (Go's powExact) returns (c * 10^e)^n as N * 10^exp when that is a decimal
    /// of at most 38 digits; c has no trailing zeros and n is not 0.
    private static bool exactPower(UnsignedInt128 c, int e, long n, out UnsignedInt128 N, out long exp)
    {
        exp = multiplyExponent(e, n);
        N = default;
        if (isOneUnsigned128(c))
        {
            N = c;
            return true;
        }
        if (n > 127 || n < -127)
        {
            return false;
        }
        bool ok;
        if (n > 0)
        {
            N = powerUnsigned128(c, (uint)n, out ok);
            return ok;
        }
        long m = -n;
        if ((c.hi == 0 && (c.lo & (c.lo - 1)) == 0) || (c.lo == 0 && (c.hi & (c.hi - 1)) == 0))
        {
            // 1/2^a = 5^a / 10^a
            long a = (long)(bitLengthUnsigned128(c) - 1) * m;
            if (a > 55)
            {
                return false;
            }
            N = powerUnsigned128(makeUnsigned128(0, 5), (uint)a, out ok);
            exp -= a;
            return ok;
        }
        // 1/5^b = 2^b / 10^b
        long b = 0;
        while (true)
        {
            ulong r;
            UnsignedInt128 q = divideUnsigned128ByWord(c, 5, out r);
            if (r != 0)
            {
                break;
            }
            c = q;
            b++;
        }
        if (!isOneUnsigned128(c) || b * m > 127)
        {
            return false;
        }
        b *= m;
        N = (b >= 64) ? makeUnsigned128(1UL << (int)(b - 64), 0) : makeUnsigned128(0, 1UL << (int)b);
        exp -= b;
        return true;
    }

    /// onePlusOperand (Go's onePlus) returns 1 + x as c * 10^e with c below 10^38 and no
    /// trailing zeros, if it can be written so. x is finite, not zero and above -1.
    private static bool onePlusOperand(UnpackedDecimal x, out UnsignedInt128 cOut, out int eOut)
    {
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        cOut = c;
        eOut = e;
        int n;
        if (e >= 0)
        {
            if (x.negative || e > 37)
            {
                return false;
            }
            bool fits;
            UnsignedInt128 v = multiplyUnsigned128(c, powerOfTen128(e), out fits);
            if (!fits || compareUnsigned128(v, powerOfTen128(38)) >= 0)
            {
                return false;
            }
            v = addUnsigned128(v, makeUnsigned128(0, 1));
            v = stripTrailingZeros128(v, out n);
            cOut = v;
            eOut = n;
            return compareUnsigned128(v, powerOfTen128(38)) < 0;
        }
        if (-e > 37)
        {
            return false;
        }
        UnsignedInt128 one = powerOfTen128(-e);
        c = x.negative ? subtractUnsigned128(one, c) : addUnsigned128(one, c);
        c = stripTrailingZeros128(c, out n);
        cOut = c;
        eOut = e + n;
        return true;
    }

    // MARK: - Constants

    private const int LN2_BINARY_EXPONENT = -576;
    private const int LN10_BINARY_EXPONENT = -574;
    private const int LOG_CONSTANT_WORDS = 9;

    private const int MAX_POWER_OF_TEN_RECIPROCAL = 38;

    // The functions below never write the words of an operand, so the constant tables can
    // be operands (ElementaryTables: POWER_OF_TEN_RECIPROCALS, MULTI_PRECISION_LN2_WORDS,
    // MULTI_PRECISION_LN10_WORDS).
    private static MultiWordFloat powerOfTenReciprocal(int k)
    {
        return new MultiWordFloat(POWER_OF_TEN_RECIPROCALS + 3 * (k - 1), 3,
                                  -(bitLengthUnsigned128(powerOfTen128(k)) + 191), false);
    }

    // MARK: - Powers of ten

    /// powerOfTenFloat is Go's mpPow10.
    private static MultiWordFloat powerOfTenFloat(ref WordArena a, int n, int e)
    {
        uint u = (e < 0) ? (uint)(-e) : (uint)e;
        int m0 = arenaCurrentMark(ref a);
        if (u < 20)
        {
            if (e < 0)
            {
                return arenaReleaseKeeping(
                    ref a, m0, divideFloatByWord(ref a, n, floatFromWord(ref a, n, 1), pow10_64((int)u)));
            }
            return floatFromWord(ref a, n, pow10_64((int)u));
        }
        ulong* slot = arenaTakeWords(ref a, n + 1);
        ulong one = 1;
        MultiWordFloat r = normalizeIntoWords(slot, n + 1, &one, 1, 0, false);
        MultiWordFloat p = floatFromWord(ref a, n + 1, 10);
        for (int i = bitLength64(u) - 1; i >= 0; i--)
        {
            int m = arenaCurrentMark(ref a);
            MultiWordFloat t = multiplyFloats(ref a, n + 1, r, r);
            if (((u >> i) & 1) != 0)
            {
                t = multiplyFloats(ref a, n + 1, t, p);
            }
            r = copyIntoSlot(slot, t);
            arenaReleaseToMark(ref a, m);
        }
        if (e < 0)
        {
            return arenaReleaseKeeping(ref a, m0, divideFloats(ref a, n, floatFromWord(ref a, n + 1, 1), r));
        }
        return arenaReleaseKeeping(ref a, m0, normalizeInArena(ref a, n, r.words, r.wordCount, r.binaryExponent, false));
    }

    private const int MAX_EXACT_POWER_OF_TEN = 76;

    /// exactPowerOfTenFloat is Go's mpPow10Exact.
    private static MultiWordFloat exactPowerOfTenFloat(ref WordArena a, int k)
    {
        if (k <= 38)
        {
            UnsignedInt128 p = powerOfTen128(k);
            if (p.hi == 0)
            {
                return floatFromWord(ref a, 1, p.lo);
            }
            return floatFromUnsigned128(ref a, 2, p.hi, p.lo);
        }
        UnsignedInt128 x = powerOfTen128(38), y = powerOfTen128(k - 38);
        ulong* w = stackalloc ulong[4];
        ulong c, hi, lo, w0;
        w[1] = mul64(x.lo, y.lo, out w0);
        w[0] = w0;
        hi = mul64(x.hi, y.lo, out lo);
        w[1] = add64(w[1], lo, 0, out c);
        w[2] = hi + c;
        hi = mul64(x.lo, y.hi, out lo);
        w[1] = add64(w[1], lo, 0, out c);
        w[2] = add64(w[2], hi, c, out c);
        w[3] = c;
        hi = mul64(x.hi, y.hi, out lo);
        w[2] = add64(w[2], lo, 0, out c);
        w[3] += hi + c;
        int l = 4;
        while (w[l - 1] == 0)
        {
            l--;
        }
        return normalizeIntoWords(arenaTakeWords(ref a, l), l, w, l, 0, false);
    }

    /// floatFromDecimal (Go's mpDec) returns (-1)^neg * c * 10^e to within four units in the
    /// last of n words.
    private static MultiWordFloat floatFromDecimal(ref WordArena a, int n, bool neg, UnsignedInt128 c, int e)
    {
        MultiWordFloat v;
        if (e < 0 && -e <= MAX_POWER_OF_TEN_RECIPROCAL && n == 3)
        {
            ulong* store = stackalloc ulong[3];
            WordArena t = new WordArena(store, 3);
            v = multiplyFloats(ref a, n, floatFromUnsigned128(ref t, n, c.hi, c.lo), powerOfTenReciprocal(-e));
            v.negative = neg;
            return v;
        }
        int m = arenaCurrentMark(ref a);
        v = floatFromUnsigned128(ref a, n, c.hi, c.lo);
        if (e > 0 && e < 20)
        {
            v = multiplyFloatByWord(ref a, n, v, pow10_64(e));
        }
        else if (e < 0 && -e < 20)
        {
            v = divideFloatByWord(ref a, n, v, pow10_64(-e));
        }
        else if (e > 0 && e <= MAX_EXACT_POWER_OF_TEN)
        {
            v = multiplyFloats(ref a, n, v, exactPowerOfTenFloat(ref a, e));
        }
        else if (e < 0 && -e <= MAX_EXACT_POWER_OF_TEN)
        {
            v = divideFloats(ref a, n, v, exactPowerOfTenFloat(ref a, -e));
        }
        else if (e != 0)
        {
            v = multiplyFloats(ref a, n, v, powerOfTenFloat(ref a, n, e));
        }
        v.negative = neg;
        return arenaReleaseKeeping(ref a, m, v);
    }

    /// scaleByPowerOfTen (Go's mpScale10) returns v * 10^-q to within four units in the last
    /// of n words.
    private static MultiWordFloat scaleByPowerOfTen(ref WordArena a, int n, MultiWordFloat v, int q)
    {
        if (q == 0)
        {
            return normalizeInArena(ref a, n, v.words, v.wordCount, v.binaryExponent, v.negative);
        }
        if (q > 0 && q <= MAX_POWER_OF_TEN_RECIPROCAL && n == 3)
        {
            return multiplyFloats(ref a, n, v, powerOfTenReciprocal(q));
        }
        ulong* store = stackalloc ulong[4];
        WordArena t = new WordArena(store, 4);
        if (q < 0 && q >= -MAX_EXACT_POWER_OF_TEN)
        {
            return multiplyFloats(ref a, n, v, exactPowerOfTenFloat(ref t, -q));
        }
        if (q > 0 && q <= MAX_EXACT_POWER_OF_TEN)
        {
            return divideFloats(ref a, n, v, exactPowerOfTenFloat(ref t, q));
        }
        int m = arenaCurrentMark(ref a);
        return arenaReleaseKeeping(ref a, m, multiplyFloats(ref a, n, v, powerOfTenFloat(ref a, n, -q)));
    }

    // MARK: - Powers, logarithms, the exponential

    // The outcomes of an evaluation other than a value (Go's ev* constants).
    private const int EVALUATION_VALUE = 0;
    private const int EVALUATION_JUST_ABOVE = 1;
    private const int EVALUATION_JUST_BELOW = 2;
    private const int EVALUATION_OVERFLOW = 3;
    private const int EVALUATION_UNDERFLOW = 4;

    private const long MAX_POWER_BY_SQUARING = 1 << 20;

    /// integerPower (Go's mpPowInt) returns b^k for a positive b and |k| <= 2^20, by repeated
    /// squaring.
    private static MultiWordFloat integerPower(ref WordArena a, int n, MultiWordFloat b, long k, out int ev)
    {
        ulong u = (k < 0) ? (ulong)(-k) : (ulong)k;
        bool huge = false, tiny = false;
        long t = binaryExponentAbove(b);
        if (t > 1)
        {
            huge = u * (ulong)(t - 1) > (1UL << 24);
        }
        else if (t < 0)
        {
            tiny = u * (ulong)(-t) > (1UL << 24);
        }
        if ((huge && k > 0) || (tiny && k < 0))
        {
            ev = EVALUATION_OVERFLOW;
            return MULTI_WORD_FLOAT_ZERO;
        }
        if (huge || tiny)
        {
            ev = EVALUATION_UNDERFLOW;
            return MULTI_WORD_FLOAT_ZERO;
        }
        ev = EVALUATION_VALUE;
        int m0 = arenaCurrentMark(ref a);
        ulong* slot = arenaTakeWords(ref a, n);
        if (u == 0)
        {
            ulong one = 1;
            return normalizeIntoWords(slot, n, &one, 1, 0, false);
        }
        MultiWordFloat r;
        if (n == 3 && b.wordCount == 3)
        {
            int exp = powerOfThreeWords(slot, b.words, b.binaryExponent, u);
            r = new MultiWordFloat(slot, 3, exp, false);
        }
        else
        {
            r = normalizeIntoWords(slot, n, b.words, b.wordCount, b.binaryExponent, b.negative);
            for (int i = bitLength64(u) - 2; i >= 0 && !a.overflowed; i--)
            {
                int m = arenaCurrentMark(ref a);
                MultiWordFloat tt = multiplyFloats(ref a, n, r, r);
                if (((u >> i) & 1) != 0)
                {
                    tt = multiplyFloats(ref a, n, tt, b);
                }
                r = copyIntoSlot(slot, tt);
                arenaReleaseToMark(ref a, m);
            }
        }
        if (k < 0)
        {
            r = divideFloats(ref a, n, floatFromWord(ref a, n, 1), r);
        }
        return arenaReleaseKeeping(ref a, m0, r);
    }

    /// seriesTermWords is Go's termWords.
    private static int seriesTermWords(int n, int top)
    {
        return minInt(maxInt((64 * n + top + 8 + bitLength64((ulong)n) + 63) / 64, 1), n);
    }

    /// truncateToTopWords (Go's mpTop) returns x truncated to its first k words, if it has
    /// more.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static MultiWordFloat truncateToTopWords(MultiWordFloat x, int k)
    {
        int d = x.wordCount - k;
        if (d > 0)
        {
            x.words += d;
            x.wordCount = k;
            x.binaryExponent += 64 * d;
        }
        return x;
    }

    /// multiplyFloatByInteger is Go's mpMulInt.
    private static MultiWordFloat multiplyFloatByInteger(ref WordArena a, int n, MultiWordFloat x, long k)
    {
        if (k < 0)
        {
            return negateFloat(multiplyFloatByWord(ref a, n, x, (ulong)(-k)));
        }
        return multiplyFloatByWord(ref a, n, x, (ulong)k);
    }

    /// twiceAtanh (Go's mpAtanh2) returns 2 atanh(z) = ln((1+z)/(1-z)), for |z| <= 1/2.
    private static MultiWordFloat twiceAtanh(ref WordArena a, int n, MultiWordFloat z)
    {
        if (z.wordCount == 0)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        int m0 = arenaCurrentMark(ref a);
        MultiWordFloat w = multiplyFloats(ref a, n, z, z);
        ulong* sumSlot = arenaTakeWords(ref a, n);
        ulong* pSlot = arenaTakeWords(ref a, n);
        ulong one = 1;
        MultiWordFloat sum = normalizeIntoWords(sumSlot, n, &one, 1, 0, false);
        MultiWordFloat p = copyIntoSlot(pSlot, sum);
        for (ulong k = 3; !a.overflowed; k += 2)
        {
            int m = arenaCurrentMark(ref a);
            int nk = seriesTermWords(n, binaryExponentAbove(p) + binaryExponentAbove(w));
            p = copyIntoSlot(pSlot, multiplyFloats(ref a, nk, truncateToTopWords(p, nk), truncateToTopWords(w, nk)));
            if (p.wordCount == 0 || binaryExponentAbove(p) < -(64 * n + 2))
            {
                break;
            }
            sum = copyIntoSlot(sumSlot, addFloats(ref a, n, sum, divideFloatByWord(ref a, nk, p, k)));
            arenaReleaseToMark(ref a, m);
        }
        return arenaReleaseKeeping(ref a, m0, scaleByPowerOfTwo(multiplyFloats(ref a, n, z, sum), 1));
    }

    /// ln2BySeries is Go's mpLn2Series.
    private static MultiWordFloat ln2BySeries(ref WordArena a, int n)
    {
        int m = arenaCurrentMark(ref a);
        return arenaReleaseKeeping(ref a, m, twiceAtanh(ref a, n, divideFloatByWord(ref a, n, floatFromWord(ref a, n, 1), 3)));
    }

    /// ln2Float is Go's mpLn2.
    private static MultiWordFloat ln2Float(ref WordArena a, int n)
    {
        if (n <= LOG_CONSTANT_WORDS)
        {
            return new MultiWordFloat(MULTI_PRECISION_LN2_WORDS + (LOG_CONSTANT_WORDS - n), n,
                                      LN2_BINARY_EXPONENT + 64 * (LOG_CONSTANT_WORDS - n), false);
        }
        return ln2BySeries(ref a, n);
    }

    /// ln10Float is Go's mpLn10.
    private static MultiWordFloat ln10Float(ref WordArena a, int n)
    {
        if (n <= LOG_CONSTANT_WORDS)
        {
            return new MultiWordFloat(MULTI_PRECISION_LN10_WORDS + (LOG_CONSTANT_WORDS - n), n,
                                      LN10_BINARY_EXPONENT + 64 * (LOG_CONSTANT_WORDS - n), false);
        }
        int m = arenaCurrentMark(ref a);
        MultiWordFloat threeLn2 = multiplyFloatByWord(ref a, n, ln2BySeries(ref a, n), 3);
        MultiWordFloat atanhNinth = twiceAtanh(ref a, n, divideFloatByWord(ref a, n, floatFromWord(ref a, n, 1), 9));
        return arenaReleaseKeeping(ref a, m, addFloats(ref a, n, threeLn2, atanhNinth));
    }

    /// multiplyWordsTo128 is Go's mulWordU.
    private static UnsignedInt128 multiplyWordsTo128(ulong a, ulong b)
    {
        ulong lo;
        ulong hi = mul64(a, b, out lo);
        return makeUnsigned128(hi, lo);
    }

    /// naturalLog (Go's mpLn) returns ln(c * 10^e), for 0 < c < 10^38. The value must not be 1.
    private static MultiWordFloat naturalLog(ref WordArena a, int n, UnsignedInt128 c, int e)
    {
        int d = decimalDigitCount128(c) - 1;
        UnsignedInt128 p = powerOfTen128(d);
        if (compareUnsigned128(c, addUnsigned128(p, addUnsigned128(p, p))) >= 0)
        {
            d++;
        }
        p = powerOfTen128(d);
        int b = bitLengthUnsigned128(c) - bitLengthUnsigned128(p);
        int m0 = arenaCurrentMark(ref a);
        ulong tc = floatFromUnsigned128(ref a, 1, c.hi, c.lo).words[0];
        ulong tp = floatFromUnsigned128(ref a, 1, p.hi, p.lo).words[0];
        if (compareUnsigned128(multiplyWordsTo128(tc, 70), multiplyWordsTo128(tp, 99)) >= 0)
        {
            b++;
        }
        else if (compareUnsigned128(multiplyWordsTo128(tc, 99), multiplyWordsTo128(tp, 70)) < 0)
        {
            b--;
        }
        MultiWordFloat num = floatFromUnsigned128(ref a, n, c.hi, c.lo);
        MultiWordFloat den = floatFromUnsigned128(ref a, n, p.hi, p.lo);
        if (b < 0)
        {
            num = scaleByPowerOfTwo(num, -b);
        }
        else
        {
            den = scaleByPowerOfTwo(den, b);
        }
        MultiWordFloat difference = subtractFloats(ref a, n, num, den);
        MultiWordFloat sum = addFloats(ref a, n, num, den);
        MultiWordFloat z = divideFloats(ref a, n, difference, sum);
        MultiWordFloat v = twiceAtanh(ref a, n, z);
        if (b != 0)
        {
            v = addFloats(ref a, n, v, multiplyFloatByInteger(ref a, n, ln2Float(ref a, n), (long)b));
        }
        if (e + d != 0)
        {
            v = addFloats(ref a, n, v, multiplyFloatByInteger(ref a, n, ln10Float(ref a, n), (long)(e + d)));
        }
        return arenaReleaseKeeping(ref a, m0, v);
    }

    /// naturalLogOnePlus (Go's mpLn1p) returns ln(1+x) for a finite x above -1 and not zero.
    private static MultiWordFloat naturalLogOnePlus(ref WordArena a, int n, UnpackedDecimal x)
    {
        UnsignedInt128 c;
        int e;
        if (onePlusOperand(x, out c, out e))
        {
            return naturalLog(ref a, n, c, e);
        }
        int m = arenaCurrentMark(ref a);
        c = stripOperandTrailingZeros(x, out e);
        MultiWordFloat xf = floatFromDecimal(ref a, n, x.negative, c, e);
        MultiWordFloat two = floatFromWord(ref a, n, 2);
        if (e < 0)
        {
            MultiWordFloat twoPlusX = addFloats(ref a, n, two, xf);
            return arenaReleaseKeeping(ref a, m, twiceAtanh(ref a, n, divideFloats(ref a, n, xf, twoPlusX)));
        }
        MultiWordFloat inv = divideFloats(ref a, n, floatFromWord(ref a, n, 1), xf);
        MultiWordFloat lnX = naturalLog(ref a, n, c, e);
        MultiWordFloat twoPlusInv = addFloats(ref a, n, two, inv);
        MultiWordFloat lnOnePlusInv = twiceAtanh(ref a, n, divideFloats(ref a, n, inv, twoPlusInv));
        return arenaReleaseKeeping(ref a, m, addFloats(ref a, n, lnX, lnOnePlusInv));
    }

    /// wordAtBit returns the 64 bits of x's words from bit p up (zeros past the top).
    private static ulong wordAtBit(MultiWordFloat x, int p)
    {
        int i = p >> 6;
        int s = p & 63;
        ulong w = 0;
        if (i < x.wordCount)
        {
            w = x.words[i] >> s;
        }
        if (s != 0 && i + 1 < x.wordCount)
        {
            w |= x.words[i + 1] << (64 - s);
        }
        return w;
    }

    /// integerPartAndNearness (Go's mpFloor) returns the integer part of |x| as a 128-bit
    /// integer; near reports that the fraction is within 2^guard units of x's last bit of 0
    /// or of 1. It returns false if the integer part does not fit or x has too few fraction
    /// bits.
    private static bool integerPartAndNearness(MultiWordFloat x, int guard, out ulong hi, out ulong lo, out bool near)
    {
        int fracBits = -x.binaryExponent;
        if (x.wordCount == 0 || fracBits < guard + 2 || binaryExponentAbove(x) > 128)
        {
            hi = 0;
            lo = 0;
            near = false;
            return false;
        }
        bool zeros = true, ones = true;
        for (int p = guard; p < fracBits; p += 64)
        {
            ulong w = wordAtBit(x, p);
            int k = fracBits - p;
            if (k < 64)
            {
                w |= ~0UL << k;
                if (w != ~0UL)
                {
                    ones = false;
                }
                w &= ~(~0UL << k);
                if (w != 0)
                {
                    zeros = false;
                }
                break;
            }
            if (w != 0)
            {
                zeros = false;
            }
            if (w != ~0UL)
            {
                ones = false;
            }
        }
        hi = wordAtBit(x, fracBits + 64);
        lo = wordAtBit(x, fracBits);
        near = zeros || ones;
        return true;
    }

    /// exponentialOfSmall is Go's mpExpSmall.
    private static MultiWordFloat exponentialOfSmall(ref WordArena a, int n, MultiWordFloat r)
    {
        const int j = 12;
        int m0 = arenaCurrentMark(ref a);
        ulong* sumSlot = arenaTakeWords(ref a, n);
        ulong* termSlot = arenaTakeWords(ref a, n);
        ulong one = 1;
        MultiWordFloat sum = normalizeIntoWords(sumSlot, n, &one, 1, 0, false);
        int m;
        if (r.wordCount != 0)
        {
            r = scaleByPowerOfTwo(r, -j);
            m = arenaCurrentMark(ref a);
            sum = copyIntoSlot(sumSlot, addFloats(ref a, n, sum, r));
            arenaReleaseToMark(ref a, m);
            MultiWordFloat term = r;
            for (ulong i = 2; !a.overflowed; i++)
            {
                m = arenaCurrentMark(ref a);
                int ni = seriesTermWords(n, binaryExponentAbove(term) + binaryExponentAbove(r));
                MultiWordFloat product = multiplyFloats(ref a, ni, truncateToTopWords(term, ni), truncateToTopWords(r, ni));
                term = copyIntoSlot(termSlot, divideFloatByWord(ref a, ni, product, i));
                if (term.wordCount == 0 || binaryExponentAbove(term) < -(64 * n + 2))
                {
                    break;
                }
                sum = copyIntoSlot(sumSlot, addFloats(ref a, n, sum, term));
                arenaReleaseToMark(ref a, m);
            }
        }
        for (int i = 0; i < j; i++)
        {
            m = arenaCurrentMark(ref a);
            sum = copyIntoSlot(sumSlot, multiplyFloats(ref a, n, sum, sum));
            arenaReleaseToMark(ref a, m);
        }
        return arenaReleaseKeeping(ref a, m0, sum);
    }

    /// exponential (Go's mpExp) returns e^t, t not zero.
    private static MultiWordFloat exponential(ref WordArena a, int n, MultiWordFloat t, out int ev)
    {
        ev = EVALUATION_VALUE;
        if (binaryExponentAbove(t) > 15)
        {
            ev = t.negative ? EVALUATION_UNDERFLOW : EVALUATION_OVERFLOW;
            return MULTI_WORD_FLOAT_ZERO;
        }
        if (binaryExponentAbove(t) < -(64 * n - 50))
        {
            ev = t.negative ? EVALUATION_JUST_BELOW : EVALUATION_JUST_ABOVE;
            return MULTI_WORD_FLOAT_ZERO;
        }
        if (binaryExponentAbove(t) < -1)
        {
            return exponentialOfSmall(ref a, n, t);
        }
        int m = arenaCurrentMark(ref a);
        MultiWordFloat ln2 = ln2Float(ref a, n + 1);
        ulong halfWord = 1UL << 63;
        MultiWordFloat half = new MultiWordFloat(&halfWord, 1, -64, t.negative);
        ulong hi, lo;
        bool near;
        integerPartAndNearness(addFloats(ref a, 2, divideFloats(ref a, 2, t, ln2), half), 0, out hi, out lo, out near);
        long k = (long)lo;
        if (t.negative)
        {
            k = -k;
        }
        MultiWordFloat r = subtractFloats(ref a, n + 1, t, multiplyFloatByInteger(ref a, n + 1, ln2, k));
        MultiWordFloat rn = normalizeInArena(ref a, n, r.words, r.wordCount, r.binaryExponent, r.negative);
        return arenaReleaseKeeping(ref a, m, scaleByPowerOfTwo(exponentialOfSmall(ref a, n, rn), (int)k));
    }

    // MARK: - The digits

    private const int GUARD_BITS = 44;
    private const long LOG10_TWO = 330985980541L; // log10(2) * 2^40, truncated

    /// leadingDecimalDigits (Go's mpDigits) returns the first k digits of v, which is
    /// positive: c with 10^(k-1) <= c < 10^k and c <= v/10^q < c+1. It returns false if an
    /// error of up to 2^GUARD_BITS units in the last place of v could change c.
    private static bool leadingDecimalDigits(ref WordArena a, int n, MultiWordFloat v, int k, out UnsignedInt128 c, out int qOut)
    {
        int q = (int)(((long)(binaryExponentAbove(v) - 1) * LOG10_TWO) >> 40) - (k - 1);
        c = default;
        for (int attempt = 0; attempt < 4; attempt++)
        {
            int m = arenaCurrentMark(ref a);
            ulong hi, lo;
            bool near;
            bool fits = integerPartAndNearness(scaleByPowerOfTen(ref a, n, v, q), GUARD_BITS, out hi, out lo, out near);
            arenaReleaseToMark(ref a, m);
            c = makeUnsigned128(hi, lo);
            qOut = q;
            if (!fits || compareUnsigned128(c, powerOfTen128(k)) >= 0)
            {
                q++;
            }
            else if (compareUnsigned128(c, powerOfTen128(k - 1)) < 0)
            {
                q--;
            }
            else
            {
                return !near;
            }
        }
        qOut = q;
        return false;
    }

    // MARK: - Evaluation

    private enum EvaluationKind
    {
        EVALUATE_POWER_BY_SQUARING,
        EVALUATE_COMPOUND_OF_HUGE,
        EVALUATE_POWER_BY_LOG,
        EVALUATE_COMPOUND_BY_LOG,
        EVALUATE_EXP,                // Go's evalExp: e^(+-c * 10^e)
        EVALUATE_LOG,                // Go's evalLog: |ln(c * 10^e)|
        EVALUATE_LOG10,              // Go's evalLog10: |log10(c * 10^e)|
        EVALUATE_ROOTN,              // Go's evalRootn: the nth root of c * 10^e
        EVALUATE_POW,                // Go's evalPow: (c * 10^e)^(+-c2 * 10^e2)
        EVALUATE_EXP10,              // not in Go: 10^(+-c * 10^e), as e^(x ln 10)
        EVALUATE_LOG_ONE_PLUS,       // not in Go: |ln(1 + x)|, |log2(1 + x)| or |log10(1 + x)|
        EVALUATE_EXP_MINUS_ONE       // not in Go: |e^x - 1| or |10^x - 1|
    }

    /// A value for evaluateWithRisingPrecision to compute (Go's eval).
    private struct Evaluation
    {
        public EvaluationKind kind;
        public UnsignedInt128 baseCoefficient;  // the base of a power, the operand of exp, log or rootn:
        public int baseExponent;                // baseCoefficient * 10^baseExponent, without trailing zeros
        public long power;                      // the count of a power or a root
        public UnpackedDecimal compoundOperand; // the operand of a compound or of ln(1 + x)
        public int farBit;    // EVALUATE_COMPOUND_OF_HUGE (Go's evalCompoundFar): 2|n|/x is below 2^farBit
        public bool farExact; // EVALUATE_COMPOUND_OF_HUGE: x^n is a short decimal
        public bool negative; // the sign of exp's argument or of pow's y
        public UnsignedInt128 exponentCoefficient; // pow's |y| = exponentCoefficient * 10^exponentExponent
        public int exponentExponent;
        public int logBase;   // EVALUATE_LOG_ONE_PLUS: 0 (e), 2 or 10; EVALUATE_EXP_MINUS_ONE: 0 (e) or 10
        public int operandBitsAbove; // EVALUATE_LOG_ONE_PLUS, EVALUATE_EXP_MINUS_ONE: |x| < 2^operandBitsAbove
        public long tenPower;        // EVALUATE_LOG_ONE_PLUS, base 10: k > 0 when x = 10^k, else 0
    }

    /// approximateFloat returns x as a double, from its top word: within a part in 2^52.
    private static double approximateFloat(MultiWordFloat x)
    {
        if (x.wordCount == 0)
        {
            return 0;
        }
        double v = Math.ScaleB((double)x.words[x.wordCount - 1], x.binaryExponent + 64 * (x.wordCount - 1));
        return x.negative ? -v : v;
    }

    /// expMinusOneValue returns |b^x - 1| (b is e, or 10 when base10) for the decimal x =
    /// (-1)^neg * c * 10^e, to within a relative 2^-(64n-30), or reports the outcomes that
    /// are not a value. The subtraction loses as many bits as |b^x - 1| is below b^x, and |x|
    /// is at least 2^-(64n-50) here, so the exponential runs at up to n + 1 more words.
    private static MultiWordFloat expMinusOneValue(ref WordArena a, int n, in Evaluation v, out int ev)
    {
        ev = EVALUATION_VALUE;
        MultiWordFloat t = floatFromDecimal(ref a, n, v.negative, v.baseCoefficient, v.baseExponent);
        if (v.logBase == 10)
        {
            t = multiplyFloats(ref a, n, t, ln10Float(ref a, n));
        }
        int top = binaryExponentAbove(t);
        if (top > 15)
        {
            if (t.negative)
            { // b^x < 2^-40000: 1 less a little
                ev = EVALUATION_JUST_BELOW;
                return MULTI_WORD_FLOAT_ZERO;
            }
            ev = EVALUATION_OVERFLOW;
            return MULTI_WORD_FLOAT_ZERO;
        }
        if (t.negative && -approximateFloat(t) > 0.6932 * (64 * n - 50) + 1)
        {
            // b^x = e^t is below 2^-(64n-50): |b^x - 1| is 1 less a little.
            ev = EVALUATION_JUST_BELOW;
            return MULTI_WORD_FLOAT_ZERO;
        }
        if (top < -(64 * n - 31))
        {
            // e^t - 1 = t (1 + t/2 + ...): t is within a relative 2^-(64n-31) of it (only
            // 10^x - 1 comes here; a tiny e^x - 1 is reported as x and a bit).
            t.negative = false;
            return t;
        }
        int m = n + ((top < 0) ? (-top + 2 + 63) / 64 : 0);
        if (m != n)
        {
            t = floatFromDecimal(ref a, m, v.negative, v.baseCoefficient, v.baseExponent);
            if (v.logBase == 10)
            {
                t = multiplyFloats(ref a, m, t, ln10Float(ref a, m));
            }
        }
        MultiWordFloat bx = exponential(ref a, m, t, out ev);
        if (ev == EVALUATION_UNDERFLOW)
        {
            ev = EVALUATION_JUST_BELOW;
        }
        if (ev != EVALUATION_VALUE)
        {
            return MULTI_WORD_FLOAT_ZERO;
        }
        MultiWordFloat r = subtractFloats(ref a, m, bx, floatFromWord(ref a, m, 1));
        return normalizeInArena(ref a, n, r.words, r.wordCount, r.binaryExponent, false);
    }

    /// runEvaluation is Go's evalRun.
    private static MultiWordFloat runEvaluation(in Evaluation v, ref WordArena a, int n, out int ev)
    {
        ev = EVALUATION_VALUE;
        MultiWordFloat t;
        switch (v.kind)
        {
            case EvaluationKind.EVALUATE_POWER_BY_SQUARING:
                return integerPower(ref a, n, floatFromDecimal(ref a, n, false, v.baseCoefficient, v.baseExponent),
                                    v.power, out ev);
            case EvaluationKind.EVALUATE_COMPOUND_OF_HUGE:
                if (v.farBit >= -(64 * n - 50))
                {
                    t = multiplyFloatByInteger(ref a, n, naturalLogOnePlus(ref a, n, v.compoundOperand), v.power);
                }
                else if (!v.farExact)
                {
                    t = multiplyFloatByInteger(ref a, n, naturalLog(ref a, n, v.baseCoefficient, v.baseExponent), v.power);
                }
                else
                {
                    ev = (v.power < 0) ? EVALUATION_JUST_BELOW : EVALUATION_JUST_ABOVE;
                    return MULTI_WORD_FLOAT_ZERO;
                }
                break;
            case EvaluationKind.EVALUATE_POWER_BY_LOG:
                t = multiplyFloatByInteger(ref a, n, naturalLog(ref a, n, v.baseCoefficient, v.baseExponent), v.power);
                break;
            case EvaluationKind.EVALUATE_COMPOUND_BY_LOG:
                t = multiplyFloatByInteger(ref a, n, naturalLogOnePlus(ref a, n, v.compoundOperand), v.power);
                break;
            case EvaluationKind.EVALUATE_EXP:
                t = floatFromDecimal(ref a, n, v.negative, v.baseCoefficient, v.baseExponent);
                break;
            case EvaluationKind.EVALUATE_EXP10:
                {
                    MultiWordFloat x10 = floatFromDecimal(ref a, n, v.negative, v.baseCoefficient, v.baseExponent);
                    t = multiplyFloats(ref a, n, x10, ln10Float(ref a, n));
                    break;
                }
            case EvaluationKind.EVALUATE_LOG:
            case EvaluationKind.EVALUATE_LOG10:
                {
                    MultiWordFloat r = naturalLog(ref a, n, v.baseCoefficient, v.baseExponent);
                    if (v.kind == EvaluationKind.EVALUATE_LOG10)
                    {
                        r = divideFloats(ref a, n, r, ln10Float(ref a, n));
                    }
                    r.negative = false;
                    return r;
                }
            case EvaluationKind.EVALUATE_ROOTN:
                {
                    ulong u = (v.power < 0) ? 0UL - (ulong)v.power : (ulong)v.power;
                    t = divideFloatByWord(ref a, n, naturalLog(ref a, n, v.baseCoefficient, v.baseExponent), u);
                    t.negative = t.negative != (v.power < 0);
                    break;
                }
            case EvaluationKind.EVALUATE_POW:
                {
                    MultiWordFloat y = floatFromDecimal(ref a, n, v.negative, v.exponentCoefficient, v.exponentExponent);
                    t = multiplyFloats(ref a, n, y, naturalLog(ref a, n, v.baseCoefficient, v.baseExponent));
                    break;
                }
            case EvaluationKind.EVALUATE_LOG_ONE_PLUS:
                {
                    if (v.logBase == 0 && v.operandBitsAbove < -(64 * n - 50))
                    {
                        // ln(1 + x) = x - x^2/2 + ...: |x| and a little less for x > 0, a
                        // little more for x < 0.
                        ev = v.compoundOperand.negative ? EVALUATION_JUST_ABOVE : EVALUATION_JUST_BELOW;
                        return MULTI_WORD_FLOAT_ZERO;
                    }
                    if (v.tenPower * 3321 / 1000 > 64 * n - 50)
                    {
                        // log10(1 + 10^k) = k + log10(1 + 10^-k): k and a little more, the
                        // little being below what n words show.
                        ev = EVALUATION_JUST_ABOVE;
                        return MULTI_WORD_FLOAT_ZERO;
                    }
                    MultiWordFloat r = naturalLogOnePlus(ref a, n, v.compoundOperand);
                    if (v.logBase == 2)
                    {
                        r = divideFloats(ref a, n, r, ln2Float(ref a, n));
                    }
                    else if (v.logBase == 10)
                    {
                        r = divideFloats(ref a, n, r, ln10Float(ref a, n));
                    }
                    r.negative = false;
                    return r;
                }
            default: // EVALUATE_EXP_MINUS_ONE
                if (v.logBase == 0 && v.operandBitsAbove < -(64 * n - 50))
                {
                    // e^x - 1 = x + x^2/2 + ...: |x| and a little more for x > 0, a little
                    // less for x < 0.
                    ev = v.negative ? EVALUATION_JUST_BELOW : EVALUATION_JUST_ABOVE;
                    return MULTI_WORD_FLOAT_ZERO;
                }
                return expMinusOneValue(ref a, n, v, out ev);
        }
        return exponential(ref a, n, t, out ev);
    }

    private const int FAR_BINARY_EXPONENT = 1 << 17;

    // The store of an evaluation. Go's first evaluation, at 3 words, uses up to 53 words of
    // it and a second, at 6, up to 101; each doubling about doubles that. An evaluation runs
    // at n words only if STORE_WORDS_PER_PRECISION_WORD * n + STORE_SLACK_WORDS fit, which
    // allows 3, 6, ..., 96 words: beyond Go's first two attempts (one value in 2^24 needs a
    // second) by four doublings.
    private const int EVALUATION_STORE_WORDS = 4096;
    private const int STORE_WORDS_PER_PRECISION_WORD = 24;
    private const int STORE_SLACK_WORDS = 128;

    // The small store an evaluation starts in, on the stack: every pass in the test inputs
    // needs at most 78 words (at 3 and 6 words of precision). A pass that needs more spills
    // into the full store and is run again there (evaluateWithRisingPrecision).
    private const int SMALL_STORE_WORDS = 128;

    /// evaluateWithRisingPrecision (Go's ziv) returns the result for the positive, inexact
    /// value that v computes, with the sign neg (with scale 0): the first 37 digits of the
    /// value and sticky, once an evaluation is close enough to be sure of them.
    private static UnroundedResult evaluateWithRisingPrecision(bool neg, UnpackedDecimal near, in Evaluation v)
    {
        ulong* store = stackalloc ulong[SMALL_STORE_WORDS];
        WordArena a = new WordArena(store, SMALL_STORE_WORDS);
        UnroundedResult r = evaluateInArena(neg, near, v, ref a);
        GC.KeepAlive(a.fullStoreArray);
        return r;
    }

    /// moveToFullStore makes a an arena over the full store: the one its spill allocated, or
    /// a new one.
    private static void moveToFullStore(ref WordArena a)
    {
        ulong[]? array = a.fullStoreArray;
        ulong* words = a.fullStore;
        if (array == null)
        {
            array = GC.AllocateUninitializedArray<ulong>(EVALUATION_STORE_WORDS, pinned: true);
            words = (ulong*)Unsafe.AsPointer(ref MemoryMarshal.GetArrayDataReference(array));
        }
        a = new WordArena(words, EVALUATION_STORE_WORDS);
        a.fullStoreArray = array; // kept alive with the arena
    }

    /// evaluateInArena is evaluateWithRisingPrecision's loop, starting in the arena a.
    private static UnroundedResult evaluateInArena(bool neg, UnpackedDecimal near, in Evaluation v, ref WordArena a)
    {
        const int k = DECIMAL128_DIGITS + 3;
        if (isZeroUnsigned128(near.coefficient))
        {
            near.coefficient.lo = 1;
        }
        UnroundedResult last = new UnroundedResult(
            new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, neg, makeUnsigned128(0, 1), 0), true);
        int n = 3;
        while (true)
        {
            if (STORE_WORDS_PER_PRECISION_WORD * n + STORE_SLACK_WORDS > EVALUATION_STORE_WORDS)
            {
                // Go doubles on to 4096 words. A value that 96 words (6144 bits) cannot
                // separate from a number of 37 digits is one in about 2^6000; the last digits
                // found are used.
                return last;
            }
            arenaReleaseToMark(ref a, 0);
            a.overflowed = false;
            int ev;
            MultiWordFloat x = runEvaluation(v, ref a, n, out ev);
            if (a.overflowed)
            {
                if (a.capacity < EVALUATION_STORE_WORDS)
                {
                    moveToFullStore(ref a); // the same precision, in the full store
                }
                else
                {
                    n *= 2; // the value is not used: try a precision that fits
                }
                continue;
            }
            if (ev == EVALUATION_VALUE)
            {
                int t = binaryExponentAbove(x);
                if (t > FAR_BINARY_EXPONENT)
                {
                    ev = EVALUATION_OVERFLOW;
                }
                else if (t < -FAR_BINARY_EXPONENT)
                {
                    ev = EVALUATION_UNDERFLOW;
                }
            }
            UnroundedResult r = new UnroundedResult(
                new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, neg, default, 0), true);
            switch (ev)
            {
                case EVALUATION_JUST_ABOVE:
                case EVALUATION_JUST_BELOW:
                    {
                        r.value.coefficient = near.coefficient;
                        r.value.exponent = near.exponent;
                        int j = k - decimalDigitCount128(r.value.coefficient);
                        if (j > 0)
                        {
                            r.value.coefficient = multiplyUnsigned128(r.value.coefficient, powerOfTen128(j), out _);
                            r.value.exponent -= j;
                        }
                        if (ev == EVALUATION_JUST_BELOW)
                        {
                            r.value.coefficient = subtractUnsigned128(r.value.coefficient, makeUnsigned128(0, 1));
                        }
                        break;
                    }
                case EVALUATION_OVERFLOW:
                    r.value.coefficient = makeUnsigned128(0, 1);
                    r.value.exponent = FAR_EXPONENT;
                    break;
                case EVALUATION_UNDERFLOW:
                    r.value.coefficient = makeUnsigned128(0, 1);
                    r.value.exponent = -FAR_EXPONENT;
                    break;
                default:
                    {
                        UnsignedInt128 c;
                        int q;
                        bool ok = leadingDecimalDigits(ref a, n, x, k, out c, out q);
                        if (a.overflowed)
                        {
                            if (a.capacity < EVALUATION_STORE_WORDS)
                            {
                                moveToFullStore(ref a);
                            }
                            else
                            {
                                n *= 2;
                            }
                            continue;
                        }
                        last.value.coefficient = c;
                        last.value.exponent = clampExponent(q);
                        if (!ok)
                        {
                            n *= 2;
                            continue;
                        }
                        r.value.coefficient = c;
                        r.value.exponent = q;
                        break;
                    }
            }
            r.value.exponent = clampExponent(r.value.exponent);
            return r;
        }
    }

    // MARK: - pown and compound

    private static readonly UnpackedDecimal NO_NEAR = new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, false, default, 0);

    /// multiPrecisionPown128 is Go's mp_pown128: pown(x, n) = x^n for decimal128, x the
    /// unpacked operand, not a NaN unless n is 0.
    internal static UnroundedResult multiPrecisionPown128(UnpackedDecimal x, long n)
    {
        bool neg = x.negative && (n & 1) != 0;
        if (n == 0)
        {
            return oneResult();
        }
        if (isZeroOperand(x))
        {
            if (n < 0)
            {
                return infinityResult(neg);
            }
            return zeroResult(neg, multiplyExponent(x.exponent, n));
        }
        if (x.kind == UnpackedKind.UNPACKED_INFINITY)
        {
            if (n < 0)
            {
                return zeroResult(neg, 0);
            }
            return infinityResult(neg);
        }
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        UnsignedInt128 N;
        long exp;
        if (exactPower(c, e, n, out N, out exp))
        {
            return exactResult(neg, N, exp, multiplyExponent(x.exponent, n));
        }
        EvaluationKind op = (n <= MAX_POWER_BY_SQUARING && n >= -MAX_POWER_BY_SQUARING)
                                ? EvaluationKind.EVALUATE_POWER_BY_SQUARING
                                : EvaluationKind.EVALUATE_POWER_BY_LOG;
        Evaluation v = default;
        v.kind = op;
        v.baseCoefficient = c;
        v.baseExponent = e;
        v.power = n;
        return evaluateWithRisingPrecision(neg, NO_NEAR, v);
    }

    /// multiPrecisionCompound128 is Go's mp_compound128: compound(x, n) = (1+x)^n for
    /// decimal128, x the unpacked operand, not a NaN unless n is 0.
    internal static UnroundedResult multiPrecisionCompound128(UnpackedDecimal x, long n)
    {
        if (x.kind == UnpackedKind.UNPACKED_NAN)
        {
            return oneResult(); // n is 0
        }
        if (x.kind == UnpackedKind.UNPACKED_INFINITY)
        {
            if (x.negative)
            {
                return nanResult();
            }
            if (n == 0)
            {
                return oneResult();
            }
            if (n < 0)
            {
                return zeroResult(false, 0);
            }
            return infinityResult(false);
        }
        int e;
        UnsignedInt128 c;
        if (isZeroOperand(x) || n == 0)
        {
            if (x.negative && !isZeroOperand(x))
            {
                c = stripOperandTrailingZeros(x, out e);
                if (!isBelowOne(c, e) && !isExactlyOne(c, e))
                {
                    return nanResult(); // x < -1, even for n = 0
                }
            }
            return oneResult();
        }
        c = stripOperandTrailingZeros(x, out e);
        if (x.negative && !isBelowOne(c, e))
        {
            if (!isExactlyOne(c, e))
            {
                return nanResult(); // x < -1
            }
            if (n < 0)
            {
                return infinityResult(false); // 0^n, a division by zero
            }
            // An exact zero: the preferred exponent floor(n * min(0, Q(x))) (IEEE 754-2019
            // 9.2.2). Go returns +0E+0 here; fixed there too.
            return zeroResult(false, multiplyExponent(minInt(x.exponent, 0), n));
        }
        UnsignedInt128 b;
        int eb;
        bool shortB = onePlusOperand(x, out b, out eb);
        UnsignedInt128 N;
        long exp;
        if (shortB)
        {
            if (exactPower(b, eb, n, out N, out exp))
            {
                return exactResult(false, N, exp, multiplyExponent(minInt(x.exponent, 0), n));
            }
        }
        Evaluation v = default;
        if (shortB && n <= MAX_POWER_BY_SQUARING && n >= -MAX_POWER_BY_SQUARING)
        {
            v.kind = EvaluationKind.EVALUATE_POWER_BY_SQUARING;
            v.baseCoefficient = b;
            v.baseExponent = eb;
            v.power = n;
            return evaluateWithRisingPrecision(false, NO_NEAR, v);
        }
        if (shortB || e < 0)
        {
            v.kind = EvaluationKind.EVALUATE_COMPOUND_BY_LOG;
            v.power = n;
            v.compoundOperand = x;
            return evaluateWithRisingPrecision(false, NO_NEAR, v);
        }
        // x is 10^37 or more: the result is x^n, a little more or less of it.
        bool exact = exactPower(c, e, n, out N, out exp); // N, exp as exactPower leaves them, as in the C
        ulong an = (n < 0) ? (ulong)(-n) : (ulong)n;
        int bit = bitLength64(an) + 1 - 3 * (decimalDigitCount128(c) - 1 + e);
        UnpackedDecimal nearValue = new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, false, N, clampExponent(exp));
        v.kind = EvaluationKind.EVALUATE_COMPOUND_OF_HUGE;
        v.baseCoefficient = c;
        v.baseExponent = e;
        v.power = n;
        v.compoundOperand = x;
        v.farBit = bit;
        v.farExact = exact;
        return evaluateWithRisingPrecision(false, nearValue, v);
    }

    // MARK: - exp, exp10, log, log10, rootn and pow

    /// rootUnsigned128 (Go's rootU) returns the integer u with u^n == a, if there is one,
    /// for n >= 1.
    private static bool rootUnsigned128(UnsignedInt128 a, uint n, out UnsignedInt128 root)
    {
        if (n == 1 || isOneUnsigned128(a))
        {
            root = a;
            return true;
        }
        root = default;
        if (n >= 128)
        {
            return false; // 2^128 is too large already
        }
        // The root has at most ceil(128/n) bits; find it a bit at a time.
        UnsignedInt128 u = default;
        bool ok;
        UnsignedInt128 p;
        for (int b = (127 / (int)n + 1) - 1; b >= 0; b--)
        {
            UnsignedInt128 t = u;
            if (b >= 64)
            {
                t.hi |= 1UL << (b - 64);
            }
            else
            {
                t.lo |= 1UL << b;
            }
            p = powerUnsigned128(t, n, out ok);
            if (ok && compareUnsigned128(p, a) <= 0)
            {
                u = t;
            }
        }
        p = powerUnsigned128(u, n, out ok);
        root = u;
        return ok && compareUnsigned128(p, a) == 0;
    }

    /// divideUnsigned128ByPowerOfTen (Go's divPow10U) returns a / 10^k truncated, for k in
    /// [0, 38], and whether the division is exact.
    private static UnsignedInt128 divideUnsigned128ByPowerOfTen(UnsignedInt128 a, int k, out bool exact)
    {
        exact = true;
        while (k > 0)
        {
            int j = minInt(k, 19);
            ulong r;
            a = divideUnsigned128ByWord(a, pow10_64(j), out r);
            exact = exact && r == 0;
            k -= j;
        }
        return a;
    }

    /// floorDivide (Go's floorDiv) returns the floor of a/b.
    private static long floorDivide(long a, long b)
    {
        long q = a / b;
        if (a % b != 0 && (a < 0) != (b < 0))
        {
            q--;
        }
        return q;
    }

    /// operandBitsAbove returns a b with |c * 10^e| < 2^b for c not zero: for |x| below 1 it
    /// is at most a few bits above log2|x|.
    private static int operandBitsAbove(UnsignedInt128 c, int e)
    {
        long s = (long)decimalDigitCount128(c) + e; // |x| < 10^s
        if (s > 0)
        {
            return (int)minInt64(s * 4, FAR_EXPONENT);
        }
        return (int)maxInt64(s * 332 / 100, -4 * (long)FAR_EXPONENT) + 1; // 332/100 < log2(10)
    }

    /// multiPrecisionExp128 is Go's expDec: exp(x) = e^x, for a finite x other than zero.
    internal static UnroundedResult multiPrecisionExp128(UnpackedDecimal x)
    {
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        Evaluation v = default;
        v.kind = EvaluationKind.EVALUATE_EXP;
        v.baseCoefficient = c;
        v.baseExponent = e;
        v.negative = x.negative;
        return evaluateWithRisingPrecision(false, NO_NEAR, v);
    }

    /// multiPrecisionExp10_128 returns 10^x, for a finite x other than zero with |x| < 10^6.
    /// Not in Go: an integer x gives 1 * 10^x exactly; any other x an irrational value.
    internal static UnroundedResult multiPrecisionExp10_128(UnpackedDecimal x)
    {
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        if (e >= 0)
        {
            long k = (long)c.lo * (long)powerOfTen128(e).lo; // below 10^6
            return exactResult(false, makeUnsigned128(0, 1), x.negative ? -k : k, x.negative ? -k : k);
        }
        Evaluation v = default;
        v.kind = EvaluationKind.EVALUATE_EXP10;
        v.baseCoefficient = c;
        v.baseExponent = e;
        v.negative = x.negative;
        return evaluateWithRisingPrecision(false, NO_NEAR, v);
    }

    /// multiPrecisionLog128 is Go's logDec: ln(x), or log10(x) when base10, for a finite x
    /// above zero.
    internal static UnroundedResult multiPrecisionLog128(UnpackedDecimal x, bool base10)
    {
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        if (isOneUnsigned128(c) && (base10 || e == 0))
        {
            // The logarithm of 1 is 0, and log10 of 10^e is e. No other logarithm is rational.
            long a = (e < 0) ? -(long)e : e;
            return exactResult(e < 0, makeUnsigned128(0, (ulong)a), 0, 0);
        }
        Evaluation v = default;
        v.kind = base10 ? EvaluationKind.EVALUATE_LOG10 : EvaluationKind.EVALUATE_LOG;
        v.baseCoefficient = c;
        v.baseExponent = e;
        return evaluateWithRisingPrecision(isBelowOne(c, e), NO_NEAR, v);
    }

    /// multiPrecisionLogOnePlus128 returns ln(1 + x), log2(1 + x) or log10(1 + x) (base 0, 2
    /// or 10), for a finite x above -1 and not zero. Not in Go. Only 1 + x = 2^k or 10^k
    /// gives a rational result, k; and 1 + x is then a short decimal.
    internal static UnroundedResult multiPrecisionLogOnePlus128(UnpackedDecimal x, int logBase)
    {
        UnsignedInt128 b;
        int eb;
        if (logBase != 0 && onePlusOperand(x, out b, out eb))
        {
            long k = 0;
            bool exact = false;
            if (logBase == 10)
            {
                exact = isOneUnsigned128(b); // 10^eb, eb not 0 as x is not 0
                k = eb;
            }
            else if (eb == 0 && !isOneUnsigned128(b) && (b.hi & (b.hi - ((b.lo == 0) ? 1UL : 0UL))) == 0 &&
                     ((b.hi == 0) ? (b.lo & (b.lo - 1)) == 0 : b.lo == 0))
            {
                exact = true; // 2^k, k > 0
                k = bitLengthUnsigned128(b) - 1;
            }
            else if (eb < 0 && -eb <= 55)
            {
                bool ok;
                UnsignedInt128 p = powerUnsigned128(makeUnsigned128(0, 5), (uint)(-eb), out ok);
                exact = ok && compareUnsigned128(p, b) == 0; // 5^-eb * 10^eb = 2^eb
                k = eb;
            }
            if (exact)
            {
                return exactResult(k < 0, makeUnsigned128(0, (ulong)((k < 0) ? -k : k)), 0, 0);
            }
        }
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        // The number a result just above or below is: x for a tiny x (base e), k for x = 10^k
        // (base 10).
        UnpackedDecimal nearValue = new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, false, c, e);
        long tenPower = 0;
        if (logBase == 10 && !x.negative && isOneUnsigned128(c) && e > 0)
        {
            tenPower = e;
            nearValue = new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, false, makeUnsigned128(0, (ulong)e), 0);
        }
        Evaluation v = default;
        v.kind = EvaluationKind.EVALUATE_LOG_ONE_PLUS;
        v.compoundOperand = x;
        v.logBase = logBase;
        v.operandBitsAbove = operandBitsAbove(c, e);
        v.tenPower = tenPower;
        return evaluateWithRisingPrecision(x.negative, nearValue, v);
    }

    /// multiPrecisionExpMinusOne128 returns e^x - 1, or 10^x - 1 when base10, for a finite x
    /// other than zero with |x| < 10^6. Not in Go. Only 10^k - 1 for an integer k is
    /// rational.
    internal static UnroundedResult multiPrecisionExpMinusOne128(UnpackedDecimal x, bool base10)
    {
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        if (base10 && e >= 0)
        {
            long k = (long)c.lo * (long)powerOfTen128(e).lo; // 0 < |k| < 10^6
            UnsignedInt128 nines = subtractUnsigned128(powerOfTen128((int)minInt64(k, 37)), makeUnsigned128(0, 1));
            if (x.negative)
            {
                // 10^-|k| - 1 = -(0.99...9, |k| nines)
                if (k <= 37)
                {
                    return exactResult(true, nines, -k, -k);
                }
                nines = subtractUnsigned128(powerOfTen128(37), makeUnsigned128(0, 1));
                return new UnroundedResult(new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, true, nines, -37), true);
            }
            if (k <= 37)
            {
                return exactResult(false, nines, 0, 0); // 99...9, k nines
            }
            return new UnroundedResult(new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, false, nines, clampExponent(k - 37)), true);
        }
        // The number a result just above or below is: x for a tiny x (base e), else 1 (b^x -
        // 1 for a large negative x is -1 and a little).
        UnpackedDecimal nearValue = NO_NEAR;
        if (!base10 && isBelowOne(c, e))
        {
            nearValue = new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, false, c, e);
        }
        Evaluation v = default;
        v.kind = EvaluationKind.EVALUATE_EXP_MINUS_ONE;
        v.baseCoefficient = c;
        v.baseExponent = e;
        v.negative = x.negative;
        v.logBase = base10 ? 10 : 0;
        v.operandBitsAbove = operandBitsAbove(c, e);
        return evaluateWithRisingPrecision(x.negative, nearValue, v);
    }

    /// multiPrecisionRootn128 is Go's rootnDec: rootn(x, n), the nth root, for a finite x
    /// other than zero, n not zero, and x above zero unless n is odd.
    internal static UnroundedResult multiPrecisionRootn128(UnpackedDecimal x, long n)
    {
        bool neg = x.negative && (n & 1) != 0;
        int e;
        UnsignedInt128 c = stripOperandTrailingZeros(x, out e);
        ulong a = (n < 0) ? 0UL - (ulong)n : (ulong)n;
        if (e == 0 || (a <= FAR_EXPONENT && (long)e % (long)a == 0))
        {
            // The root is rational only if c is an nth power and the exponent a multiple of
            // n: c has no trailing zeros, so neither has an nth power it might be.
            UnsignedInt128 u;
            if (rootUnsigned128(c, (a > 128) ? 128u : (uint)a, out u))
            {
                long sgn = (n < 0) ? -1 : 1;
                int q = (e != 0) ? e / (int)a : 0;
                UnsignedInt128 N;
                long exp;
                if (exactPower(u, q, sgn, out N, out exp))
                {
                    return exactResult(neg, N, exp, floorDivide(x.exponent, n));
                }
            }
        }
        Evaluation v = default;
        v.kind = EvaluationKind.EVALUATE_ROOTN;
        v.baseCoefficient = c;
        v.baseExponent = e;
        v.power = n;
        return evaluateWithRisingPrecision(neg, NO_NEAR, v);
    }

    /// preferredPowerExponent (Go's prefPow) returns floor(y * q), the preferred exponent of
    /// an exact x^y where q is the exponent of x, limited to +-farExp.
    private static long preferredPowerExponent(UnpackedDecimal y, int q)
    {
        long a = q;
        bool neg = y.negative != (a < 0);
        if (a < 0)
        {
            a = -a;
        }
        bool ok;
        UnsignedInt128 m = multiplyUnsigned128(y.coefficient, makeUnsigned128(0, (ulong)a), out ok);
        bool exact = true;
        if (ok && isZeroUnsigned128(m))
        {
            // 0
        }
        else if (!ok || (y.exponent > 0 && !isZeroUnsigned128(m) &&
                         (y.exponent > 7 || m.hi != 0 || m.lo >= FAR_EXPONENT)))
        {
            m = makeUnsigned128(0, FAR_EXPONENT);
        }
        else if (y.exponent > 0)
        {
            m = multiplyUnsigned128(m, powerOfTen128(y.exponent), out ok);
        }
        else if (y.exponent < -38)
        {
            exact = isZeroUnsigned128(m);
            m = makeUnsigned128(0, 0);
        }
        else if (y.exponent < 0)
        {
            m = divideUnsigned128ByPowerOfTen(m, -y.exponent, out exact);
        }
        long v = FAR_EXPONENT;
        if (m.hi == 0 && m.lo < FAR_EXPONENT)
        {
            v = (long)m.lo;
        }
        if (neg)
        {
            v = -v;
            if (!exact)
            {
                v--;
            }
        }
        return v;
    }

    /// multiPrecisionPow128 is Go's powDec, from the point where x is finite and not zero,
    /// positive unless y is an integer, and y is finite, not zero, and not an integer within
    /// +-2^62 (those go to pown, as in Go).
    internal static UnroundedResult multiPrecisionPow128(UnpackedDecimal x, UnpackedDecimal y)
    {
        int ex, ey;
        UnsignedInt128 cx = stripOperandTrailingZeros(x, out ex);
        UnsignedInt128 cy = stripOperandTrailingZeros(y, out ey);
        bool yInt = ey >= 0, yOdd = ey == 0 && (cy.lo & 1) != 0;
        if (yInt && ey <= 18)
        {
            bool fits;
            UnsignedInt128 yv = multiplyUnsigned128(cy, powerOfTen128(ey), out fits);
            if (fits && yv.hi == 0 && yv.lo < (1UL << 62))
            {
                long yn = (long)yv.lo;
                return multiPrecisionPown128(x, y.negative ? -yn : yn);
            }
        }
        bool neg = x.negative && yOdd;
        long pref = preferredPowerExponent(y, x.exponent);
        if (isOneUnsigned128(cx))
        {
            // x is 10^ex, and x^y is 10^(ex * y): exact if that exponent is an integer, and
            // irrational if not.
            long a = (ex < 0) ? -(long)ex : ex;
            if (a == 0)
            {
                return exactResult(neg, makeUnsigned128(0, 1), 0, pref); // |x| is 1
            }
            bool ok;
            UnsignedInt128 m = multiplyUnsigned128(cy, makeUnsigned128(0, (ulong)a), out ok);
            if (ey > 0)
            {
                m = makeUnsigned128(0, FAR_EXPONENT);
                ok = true;
            }
            else if (ey < 0)
            {
                ok = ok && -ey <= 38;
                if (ok)
                {
                    m = divideUnsigned128ByPowerOfTen(m, -ey, out ok);
                }
            }
            if (ok)
            {
                long exp = FAR_EXPONENT;
                if (m.hi == 0 && m.lo < FAR_EXPONENT)
                {
                    exp = (long)m.lo;
                }
                if ((ex < 0) != y.negative)
                {
                    exp = -exp;
                }
                return exactResult(neg, makeUnsigned128(0, 1), exp, pref);
            }
        }
        else if (!yInt)
        {
            // y is p/q in lowest terms with q > 1 a divisor of 10^-ey, and x^y is rational
            // only if x is the qth power of a rational: cx = u^q and q divides ex. Then x^y =
            // (u * 10^(ex/q))^p.
            int v2 = 0, v5 = 0;
            for (UnsignedInt128 t = cy; ; v5++)
            {
                ulong r;
                UnsignedInt128 q5 = divideUnsigned128ByWord(t, 5, out r);
                if (r != 0)
                {
                    break;
                }
                t = q5;
            }
            v2 = (cy.lo != 0) ? BitOperations.TrailingZeroCount(cy.lo) : 64 + BitOperations.TrailingZeroCount(cy.hi);
            int a = (int)maxInt64(-ey - v2, 0), b = (int)maxInt64(-ey - v5, 0);
            if (a <= 6 && b <= 2)
            {
                long q = 1L << a;
                for (int i = 0; i < b; i++)
                {
                    q *= 5;
                }
                UnsignedInt128 u;
                if (q <= 127 && (long)ex % q == 0 && rootUnsigned128(cx, (uint)q, out u))
                {
                    // p = cy / (2^(-ey-a) * 5^(-ey-b)), an exact division.
                    UnsignedInt128 p = cy;
                    int s = -ey - a;
                    if (s >= 64)
                    {
                        p = makeUnsigned128(0, p.hi >> (s - 64));
                    }
                    else if (s > 0)
                    {
                        p = makeUnsigned128(p.hi >> s, (p.lo >> s) | (p.hi << (64 - s)));
                    }
                    for (int i = -ey - b; i > 0; i--)
                    {
                        p = divideUnsigned128ByWord(p, 5, out _);
                    }
                    if (p.hi == 0 && p.lo <= (1UL << 31))
                    {
                        long pn = (long)p.lo;
                        if (y.negative)
                        {
                            pn = -pn;
                        }
                        UnsignedInt128 N;
                        long exp;
                        if (exactPower(u, (int)((long)ex / q), pn, out N, out exp))
                        {
                            return exactResult(false, N, exp, pref);
                        }
                    }
                }
            }
        }
        Evaluation v = default;
        v.kind = EvaluationKind.EVALUATE_POW;
        v.baseCoefficient = cx;
        v.baseExponent = ex;
        v.negative = y.negative;
        v.exponentCoefficient = cy;
        v.exponentExponent = ey;
        return evaluateWithRisingPrecision(neg, NO_NEAR, v);
    }

    // MARK: - To and from decimal128

    /// unpackedFromD128 returns the finite or infinite x unpacked.
    internal static UnpackedDecimal unpackedFromD128(d128 x)
    {
        UnpackedDecimal d = new UnpackedDecimal(UnpackedKind.UNPACKED_FINITE, d128.d128_signFlag(x), default, 0);
        if (d128.d128_isINF(x))
        {
            d.kind = UnpackedKind.UNPACKED_INFINITY;
            return d;
        }
        U128 c = d128.d128_u128(x);
        d.coefficient.lo = (ulong)c.dw0;
        d.coefficient.hi = (ulong)c.dw1;
        d.exponent = d128.d128_qExp(x);
        return d;
    }

    /// roundUnroundedResult_ctxnull rounds a finite r into decimal128 with the rounding
    /// direction, raising inexact, overflow and underflow as they apply. r carries 37 digits
    /// and sticky when inexact, so the rounding drops at least three digits and the
    /// fraction below the last only breaks a tie among them.
    internal static d128 roundUnroundedResult_ctxnull(UnroundedResult r, Round rounding, context? ctxnull)
    {
        U128 c = U128Arith.fromLoHi_128_64x64((long)r.value.coefficient.lo, (long)r.value.coefficient.hi);
        return finalize_128_ctxnull(r.value.negative, r.value.exponent, c,
                                             r.sticky ? Residue.LT_HALF : Residue.EXACT, rounding, ctxnull);
    }
}
