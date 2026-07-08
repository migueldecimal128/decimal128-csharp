// Extension methods for the public Rounding enum to support modifier-as-receiver arithmetic.

using Decimal128.Internal;

namespace Decimal128;

public static class RoundingExtensions
{
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.AggressiveInlining)]
    internal static Round Core(this Rounding r) => (Round)r;

    /// <summary>
    /// Returns a + b rounded in this direction.
    /// </summary>
    public static Decimal128 Add(this Rounding r, Decimal128 a, Decimal128 b)
    {
        return new Decimal128(d128.d128_add_rnd(a.core, b.core, r.Core()));
    }

    /// <summary>
    /// Returns a - b rounded in this direction.
    /// </summary>
    public static Decimal128 Sub(this Rounding r, Decimal128 a, Decimal128 b)
    {
        return new Decimal128(d128.d128_subtract_rnd(a.core, b.core, r.Core()));
    }

    /// <summary>
    /// Returns a * b rounded in this direction.
    /// </summary>
    public static Decimal128 Mul(this Rounding r, Decimal128 a, Decimal128 b)
    {
        return new Decimal128(d128.d128_multiply_rnd(a.core, b.core, r.Core()));
    }

    /// <summary>
    /// Returns a / b rounded in this direction.
    /// </summary>
    public static Decimal128 Quo(this Rounding r, Decimal128 a, Decimal128 b)
    {
        return new Decimal128(d128.d128_divide_rnd(a.core, b.core, r.Core()));
    }

    /// <summary>
    /// Returns x quantized to the quantum of other, rounded in this direction.
    /// </summary>
    public static Decimal128 Quantize(this Rounding r, Decimal128 x, Decimal128 other)
    {
        return new Decimal128(D128Quantize.d128_quantize_rnd(x.core, other.core, r.Core()));
    }
}
