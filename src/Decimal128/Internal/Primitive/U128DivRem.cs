// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// The 128-bit divRem family (PrimitiveLayer.md Section 4.2, D15).
//
// In C#: native UInt128 division and remainder; the operands and results cross
// through U128's reinterpreting view, not UInt128's shift operators.

using System;
using System.Runtime.CompilerServices;

namespace Decimal128.Internal;

internal static class U128DivRem
{
    // Returns `(x / y, x % y)` for a 64-bit divisor; `y` nonzero.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static quot128Rem64 divRem_q128r64_128x64(long xDw0, long xDw1, long y)
    {
        // Fast/slow split: the one-word dividend arm is a single hardware divide with no
        // tuple construction, so it inlines cheaply everywhere; the two-word arm compiles
        // standalone instead of half-inlining into a budget-exhausted caller.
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
        UInt128 x = U128Arith.fromLoHi_128_64x64(xDw0, xDw1).Value;
        ulong d = (ulong)y;
        (UInt128 q, UInt128 r) = UInt128.DivRem(x, new U128(d, 0).Value);
        U128 qw = new U128(q);
        return new quot128Rem64(qw.dw0, qw.dw1, new U128(r).dw0);
    }

    // Returns `(x / y, x % y)` for a 192-bit dividend `(xDw2:xDw1:xDw0)` and a 64-bit
    // divisor, when the quotient fits 128 bits (PrimitiveLayer.md D54). Precondition:
    // `xDw2 <u y`, which is exactly that bound and also excludes `y == 0`. Two quotient
    // words, high first: one M&G reciprocal build + two DIV2BY1 steps.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static quot128Rem64 divRem_q128r64_192x64(long xDw0, long xDw1, long xDw2, long y)
    {
        // Two chained UInt128.DivRem measured slower.
        Verify.verify("quotient exceeds 128 bits", (ulong)xDw2 < (ulong)y);
        ulong d = (ulong)y;
        ulong x0 = (ulong)xDw0, x1 = (ulong)xDw1, x2 = (ulong)xDw2;
        int shift = System.Numerics.BitOperations.LeadingZeroCount(d);
        ulong dn = d << shift;
        long v = ReciprocalDivMg.vReciprocal_64_64_mg((long)dn);
        ulong u2 = x2, u1 = x1, u0 = x0;
        if (shift != 0)
        {
            u2 = (x2 << shift) | (x1 >> (64 - shift));
            u1 = (x1 << shift) | (x0 >> (64 - shift));
            u0 = x0 << shift;
        }
        quot64Rem64 s1 = ReciprocalDivMg.divRem_q64r64_128x64x64_v_mg((long)u2, (long)u1, (long)dn, v);
        quot64Rem64 s0 = ReciprocalDivMg.divRem_q64r64_128x64x64_v_mg(s1.remDw0, (long)u0, (long)dn, v);
        return new quot128Rem64(s0.quotDw0, s1.quotDw0, (long)((ulong)s0.remDw0 >> shift));
    }

    // Returns `(x / y, x % y)`; `y` nonzero (D15).
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static quot128Rem128 divRem_q128r128_128x128(long xDw0, long xDw1, long yDw0, long yDw1)
    {
        UInt128 x = U128Arith.fromLoHi_128_64x64(xDw0, xDw1).Value;
        UInt128 y = U128Arith.fromLoHi_128_64x64(yDw0, yDw1).Value;
        Verify.demand("division by zero", (yDw0 | yDw1) != 0);
        (UInt128 q, UInt128 r) = UInt128.DivRem(x, y);
        U128 qw = new U128(q);
        U128 rw = new U128(r);
        return new quot128Rem128(qw.dw0, qw.dw1, rw.dw0, rw.dw1);
    }
}
