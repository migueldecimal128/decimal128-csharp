// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// U128 -- a pure 128-bit arithmetic magnitude (PrimitiveLayer.md Section 4.2). No
// role-specific meaning: coefficient, quotient and intermediate are roles layered on by
// usage, not subtypes. Core sees only the signed dword surface dw0/dw1, dw0 least
// significant (D23); the arithmetic vocabulary over this type lives in U128Arith.
//
// In C#: two ulong fields, low word first, which is System.UInt128's own layout on
// the little-endian targets .NET runs on; the UInt128 view (Value, the UInt128
// constructor) is a reinterpretation, not a conversion. The arithmetic runs on the
// ulong words: RyuJIT does not reliably inline UInt128's operators (none is marked
// AggressiveInlining), and in large callers it left even the one-line ones as calls.

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using static Decimal128.Internal.U128Arith;

namespace Decimal128.Internal;

[StructLayout(LayoutKind.Sequential)]
internal readonly struct U128 : IEquatable<U128>
{
    private readonly ulong lo;
    private readonly ulong hi;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal U128(ulong lo, ulong hi)
    {
        this.lo = lo;
        this.hi = hi;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal U128(UInt128 value)
    {
        this = Unsafe.As<UInt128, U128>(ref value);
    }

    // The native UInt128 view, for the callers that compute with UInt128.
    internal UInt128 Value
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => Unsafe.As<U128, UInt128>(ref Unsafe.AsRef(in this));
    }

    internal long dw0
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => (long)lo;
    }

    internal long dw1
    {
        [MethodImpl(MethodImplOptions.AggressiveInlining)]
        get => (long)hi;
    }

    // The high dword of a UInt128, read through the reinterpreting view instead of
    // UInt128's >> operator.
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static long dw1Of(UInt128 value)
    {
        return Unsafe.As<UInt128, U128>(ref value).dw1;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static U128 u128FromU64(ulong dw0, ulong dw1)
    {
        return new U128(dw0, dw1);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public bool Equals(U128 other)
    {
        return ((lo ^ other.lo) | (hi ^ other.hi)) == 0;
    }

    public override bool Equals(object? obj)
    {
        return obj is U128 other && Equals(other);
    }

    public override int GetHashCode()
    {
        return HashCode.Combine(lo, hi);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool operator ==(U128 left, U128 right)
    {
        return left.Equals(right);
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    public static bool operator !=(U128 left, U128 right)
    {
        return !left.Equals(right);
    }
}
