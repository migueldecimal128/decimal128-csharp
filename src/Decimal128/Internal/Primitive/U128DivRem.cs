// The 128-bit divRem family (PrimitiveLayer.md §4.2).
// In C# we use native UInt128 division and remainder operations.

using System;
using System.Runtime.CompilerServices;

namespace Decimal128.Internal;

internal static class U128DivRem
{
    // divRem_q128r64_128x64 returns (x / y, x % y) for a 64-bit divisor; y nonzero.
    // Fast/slow split: the one-word dividend arm is a single hardware divide with no
    // tuple construction, so it inlines cheaply everywhere; the two-word arm compiles
    // standalone instead of half-inlining into a budget-exhausted caller.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static quot128Rem64 divRem_q128r64_128x64(long xDw0, long xDw1, long y)
    {
        Verify.demand("division by zero", y != 0);
        if (xDw1 == 0)
        {
            ulong lo = (ulong)xDw0;
            ulong d0 = (ulong)y;
            return new quot128Rem64((long)(lo / d0), 0, (long)(lo % d0));
        }
        return divRem_q128r64_128x64_wide(xDw0, xDw1, y);
    }

    private static quot128Rem64 divRem_q128r64_128x64_wide(long xDw0, long xDw1, long y)
    {
        UInt128 x = U128.fromLoHi_128_64x64(xDw0, xDw1).Value;
        ulong d = (ulong)y;
        (UInt128 q, UInt128 r) = UInt128.DivRem(x, (UInt128)d);
        return new quot128Rem64((long)(ulong)q, (long)(ulong)(q >> 64), (long)(ulong)r);
    }

    // divRem_q128r128_128x128 returns (x / y, x % y); y nonzero.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static quot128Rem128 divRem_q128r128_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        UInt128 x = U128.fromLoHi_128_64x64(xDw0, xDw1).Value;
        UInt128 y = U128.fromLoHi_128_64x64(yDw0, yDw1).Value;
        Verify.demand("division by zero", y != 0);
        (UInt128 q, UInt128 r) = UInt128.DivRem(x, y);
        return new quot128Rem128((long)(ulong)q, (long)(ulong)(q >> 64), (long)(ulong)r, (long)(ulong)(r >> 64));
    }
}
