// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

// Integer-to-ASCII rendering for the print routines: 64- and 128-bit magnitudes via
// reciprocal-multiply division, 8 digits at a time, then the tail; the digits come from
// ASCII_4_DIGIT_TABLE, four at a time. Print-only,
// despite the name. The magic constants divide by powers of 10; dwords are signed
// long, and sign-bit-set constants are written from the unsigned value they
// represent.
//
// In C#: the renderers write through a reference, without bounds checks: UTF-16
// characters into a string, or ASCII bytes into d128_formatInto's destination. They are
// generic over the element, char or byte (Ascii4Digits.putAscii); the JIT compiles each
// separately.

using System;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using static Decimal128.Internal.Verify;
using static Decimal128.Internal.Tier0;
using static Decimal128.Internal.D128Constants;
using static Decimal128.Internal.Ascii4Digits;

namespace Decimal128.Internal;

internal static class IntegerParsePrint
{
    // Reciprocal-multiply magic constants for division by powers of 10.
    private const long mU64Div1e4 = 0x346DC5D63886594BL;
    private const int sU64Div1e4Hi = 11;
    private const long mU64Div1e8 = -0x543388EE7B9E3103L;
    private const int sU64Div1e8Hi = 26;
    private const long divisor1e8 = 100_000_000L;

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static void writeByte(Span<char> p, int off, byte b)
    {
        p[off] = (char)b;
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static byte readByte(ReadOnlySpan<char> p, int off)
    {
        return (byte)p[off];
    }

    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    internal static void uIntToASCII<T>(ref T ascii, int off, int digitPrintCount, int u) where T : unmanaged
    {
        verify("", u >= 0);
        u64ToASCII(ref ascii, off, digitPrintCount, (long)u);
    }

    // Render the low `digitPrintCount` decimal digits of `value` into `ascii`
    // starting at `off`. Returns `digitPrintCount`.
    internal static void u64ToASCII<T>(ref T ascii, int off, int digitPrintCount, long value) where T : unmanaged
    {
        int digitsRemaining = digitPrintCount;
        int ich = off + digitsRemaining;
        long t = value;
        while (digitsRemaining >= 8)
        {
            long q = ushr_64_64(umulHi_64_64x64(t, mU64Div1e8), sU64Div1e8Hi);
            long r = t - (q * divisor1e8);
            t = q;
            render8DigitsBeforeIndex(ref ascii, ich, r);
            ich -= 8;
            digitsRemaining -= 8;
        }
        if (digitsRemaining > 0)
        {
            renderTailDigitsBeforeIndex(ref ascii, ich, digitsRemaining, t);
        }
    }

    // Render the low `digitPrintCount` decimal digits of `value` into `ascii`
    // starting at `off`. Returns `digitPrintCount`.
    internal static void renderU128<T>(ref T ascii, int off, int digitPrintCount, U128 value) where T : unmanaged
    {
        long hi = value.dw1;
        long lo = value.dw0;
        int ich = off + digitPrintCount;
        int remainingDigitCount = digitPrintCount;

        const long mask32 = 0xFFFF_FFFFL;

        while (hi != 0)
        {
            long q2 = ushr_64_64(umulHi_64_64x64(hi, mU64Div1e8), sU64Div1e8Hi);
            long r2 = hi - (q2 * divisor1e8);
            long s2 = (r2 << 32) | hi32_64(lo);
            long q1 = ushr_64_64(umulHi_64_64x64(s2, mU64Div1e8), sU64Div1e8Hi);
            long r1 = s2 - (q1 * divisor1e8);
            long s1 = (r1 << 32) | (lo & mask32);
            long q0 = ushr_64_64(umulHi_64_64x64(s1, mU64Div1e8), sU64Div1e8Hi);
            long r0 = s1 - (q0 * divisor1e8);

            lo = (q1 << 32) + q0;
            hi = q2;
            render8DigitsBeforeIndex(ref ascii, ich, r0);
            ich -= 8;
            remainingDigitCount -= 8;
        }
        while (remainingDigitCount >= 8)
        {
            long q = ushr_64_64(umulHi_64_64x64(lo, mU64Div1e8), sU64Div1e8Hi);
            long r = lo - (q * divisor1e8);
            lo = q;
            render8DigitsBeforeIndex(ref ascii, ich, r);
            ich -= 8;
            remainingDigitCount -= 8;
        }
        if (remainingDigitCount > 0)
        {
            renderTailDigitsBeforeIndex(ref ascii, ich, remainingDigitCount, lo);
        }
    }

    // Writes the 8 digits of dw < 1e8 to ascii[offMaxx - 8 .. offMaxx - 1]: two
    // storeAscii4Digits stores.
    private static void render8DigitsBeforeIndex<T>(ref T ascii, int offMaxx, long dw) where T : unmanaged
    {
        verify("", offMaxx >= 8 && offMaxx <= 64);
        long abcd = ushr_64_64(umulHi_64_64x64(dw, mU64Div1e4), sU64Div1e4Hi);
        long efgh = dw - (abcd * 10000);
        ref T p = ref Unsafe.Add(ref ascii, offMaxx - 8);
        storeAscii4Digits(ref p, (ulong)abcd);
        storeAscii4Digits(ref Unsafe.Add(ref p, 4), (ulong)efgh);
    }

    internal static void renderTailDigitsBeforeIndex<T>(ref T ascii, int offMaxx, int renderDigitCount, long value) where T : unmanaged
    {
        long t = value;
        int remainingDigitCount = renderDigitCount;
        int ib = offMaxx;
        const byte zero = ascii_0;

        while (remainingDigitCount >= 4)
        {
            verify("", ib >= 4 && ib <= 64);
            long t0 = ushr_64_64(umulHi_64_64x64(t, mU64Div1e4), sU64Div1e4Hi);
            long abcd = t - (t0 * 10000L);
            t = t0;
            storeAscii4Digits(ref Unsafe.Add(ref ascii, ib - 4), (ulong)abcd);
            ib -= 4;
            remainingDigitCount -= 4;
        }
        while (remainingDigitCount > 0)
        {
            long divTen = ushr_64_64(t * 0xCCCCCCCDL, 35);
            byte digit = (byte)(t - (divTen * 10L));
            ib -= 1;
            putAscii(ref Unsafe.Add(ref ascii, ib), (byte)(zero + digit));
            t = divTen;
            remainingDigitCount -= 1;
        }
    }
}
