// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// IEEE 754-2019 Section 5.5.1 non-computational sign operations: negate, abs, copy and
// copySign. Pure bit manipulation of the sign bit; no rounding, no flags.

using System;
using System.Runtime.CompilerServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.U128Arith;
using static Decimal128.Internal.CalcBitLenDigitLen;
using static Decimal128.Internal.PrimitiveTables;
using static Decimal128.Internal.d128;

namespace Decimal128.Internal;

internal static class D128NonComputational
{
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_negate(d128 x)
    {
        return new d128(x.ubdLo64, x.ubdHi64 ^ (1L << 49));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_abs(d128 x)
    {
        return new d128(x.ubdLo64, x.ubdHi64 & ~(1L << 49));
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_copy(d128 x)
    {
        return x;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static d128 d128_copySign(d128 x, d128 signDonor)
    {
        const long signBit = 1L << 49;
        return new d128(x.ubdLo64, (x.ubdHi64 & ~signBit) | (signDonor.ubdHi64 & signBit));
    }
}
