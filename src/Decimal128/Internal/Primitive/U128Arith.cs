// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// The U128 core vocabulary (PrimitiveLayer.md Section 5, D5): the uniformly named
// operations through which core code expresses all 128-bit arithmetic. The limb forms
// (xDw0, xDw1, ... -- operand-major, ascending per D23) are the uniform-API
// implementations. Arithmetic is wrapping (bit-bucket semantics), matching the native
// &+ / &- / &* expressions these calls replace in core.
//
// In C#: the bodies work on the ulong words, with Math.BigMul for the 64x64
// products. RyuJIT does not reliably inline System.UInt128's operators (see U128).

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.U128;

namespace Decimal128.Internal;

internal static class U128Arith
{
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 add_128_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        ulong lo = (ulong)xDw0 + (ulong)yDw0;
        ulong carry = (lo < (ulong)xDw0) ? 1UL : 0UL;
        return new U128(lo, (ulong)xDw1 + (ulong)yDw1 + carry);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 sub_128_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        ulong borrow = ((ulong)xDw0 < (ulong)yDw0) ? 1UL : 0UL;
        return new U128((ulong)xDw0 - (ulong)yDw0, (ulong)xDw1 - (ulong)yDw1 - borrow);
    }

    // Wrapping 128x128 -> low 128 bits: the full low product plus the two cross
    // products' low words into the high word.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 mul_128_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        ulong hi = Math.BigMul((ulong)xDw0, (ulong)yDw0, out ulong lo);
        hi += (ulong)xDw0 * (ulong)yDw1 + (ulong)xDw1 * (ulong)yDw0;
        return new U128(lo, hi);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 shl_128_128(long xDw0, long xDw1, int n)
    {
        Verify.verify("", n >= 0 && n < 128);
        return shlWords(xDw0, xDw1, n);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 shr_128_128(long xDw0, long xDw1, int n)
    {
        Verify.verify("", n >= 0 && n < 128);
        return shrWords(xDw0, xDw1, n);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 and_128_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        return new U128((ulong)(xDw0 & yDw0), (ulong)(xDw1 & yDw1));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 or_128_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        return new U128((ulong)(xDw0 | yDw0), (ulong)(xDw1 | yDw1));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 not_128_128(long xDw0, long xDw1)
    {
        return new U128((ulong)~xDw0, (ulong)~xDw1);
    }

    // -1/0/+1 unsigned 128-bit compare: high limb first, the low limb to break a
    // tie.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static int cmp_int_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        if (xDw1 != yDw1)
        {
            return ((ulong)xDw1 < (ulong)yDw1) ? -1 : 1;
        }
        if (xDw0 != yDw0)
        {
            return ((ulong)xDw0 < (ulong)yDw0) ? -1 : 1;
        }
        return 0;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static bool isZero_bool_128(long xDw0, long xDw1)
    {
        return (xDw0 | xDw1) == 0;
    }

    // Composes a U128 from its low and high dwords (signed dwords, read as
    // unsigned).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 fromLoHi_128_64x64(long dw0, long dw1)
    {
        return new U128((ulong)dw0, (ulong)dw1);
    }

    // Full-width 64*64->128 product (PrimitiveLayer.md Section 4.2).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 mul_128_64x64(long x, long y)
    {
        ulong hi = Math.BigMul((ulong)x, (ulong)y, out ulong lo);
        return new U128(lo, hi);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 shlU128(U128 x, int n)
    {
        return shlWords(x.dw0, x.dw1, n & 127);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 shrU128(U128 x, int n)
    {
        return shrWords(x.dw0, x.dw1, n & 127);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 orU128(U128 a, U128 b)
    {
        return new U128((ulong)(a.dw0 | b.dw0), (ulong)(a.dw1 | b.dw1));
    }

    // The 128-bit difference and its borrow out (1 exactly when y > x).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static (U128, ulong) sub128Borrow(U128 x, U128 y)
    {
        ulong x0 = (ulong)x.dw0, x1 = (ulong)x.dw1, y0 = (ulong)y.dw0, y1 = (ulong)y.dw1;
        ulong b0 = (x0 < y0) ? 1UL : 0UL;
        ulong hi = x1 - y1 - b0;
        ulong borrow = ((x1 < y1) || (x1 == y1 && b0 != 0)) ? 1UL : 0UL;
        return (new U128(x0 - y0, hi), borrow);
    }

    // Left shift by n in [0, 128) (UInt128's << masks the count the same way).
    // C#'s 64-bit shifts mask their count to 6 bits, so n == 0 and n >= 64 take
    // their own arms.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static U128 shlWords(long xDw0, long xDw1, int n)
    {
        ulong x0 = (ulong)xDw0, x1 = (ulong)xDw1;
        if (n == 0)
        {
            return new U128(x0, x1);
        }
        if (n < 64)
        {
            return new U128(x0 << n, (x1 << n) | (x0 >> (64 - n)));
        }
        return new U128(0, x0 << (n - 64));
    }

    // Logical right shift by n in [0, 128).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    private static U128 shrWords(long xDw0, long xDw1, int n)
    {
        ulong x0 = (ulong)xDw0, x1 = (ulong)xDw1;
        if (n == 0)
        {
            return new U128(x0, x1);
        }
        if (n < 64)
        {
            return new U128((x0 >> n) | (x1 << (64 - n)), x1 >> n);
        }
        return new U128(x1 >> (n - 64), 0);
    }
}
