// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

using System;
using Decimal128.Internal;
using Xunit;

namespace Decimal128.Tests;

// The 8-digit path of d128_format and d128_formatInto (coefficient below 10^8, qExp -6
// to 0, auto and engineering styles) against the general writer stringifyDecimalFull: the
// same text and length for every coefficient below 200000, the coefficients at each power
// of ten up to 10^9, and qExp -8 to 1 (the edges of the range included), both signs.
public class EightDigitPathFormatTests
{
    private static d128 Make(bool sign, int qExp, long c) =>
        new d128(c, ((long)qExp << 50) | ((sign ? 1L : 0L) << 49));

    private static void Check(long c, byte[] buf)
    {
        for (int qExp = -8; qExp <= 1; qExp++)
        {
            for (int sign = 0; sign < 2; sign++)
            {
                d128 x = Make(sign == 1, qExp, c);
                foreach (int style in new[] { D128Print.FORMAT_AUTO, D128Print.FORMAT_ENGINEERING })
                {
                    string want = D128Print.stringifyDecimalFull(x, style);
                    string got = D128Print.d128_format(x, style);
                    if (got != want)
                    {
                        Assert.Fail($"d128_format c={c} qExp={qExp} sign={sign} style={style}: got \"{got}\" want \"{want}\"");
                    }
                    int n = D128Print.d128_formatInto(buf, x, style);
                    if (n != want.Length)
                    {
                        Assert.Fail($"d128_formatInto c={c} qExp={qExp} sign={sign} style={style}: length {n} want {want.Length}");
                    }
                    for (int i = 0; i < n; i++)
                    {
                        if (buf[i] != (byte)want[i])
                        {
                            Assert.Fail($"d128_formatInto c={c} qExp={qExp} sign={sign} style={style}: got \"{System.Text.Encoding.ASCII.GetString(buf, 0, n)}\" want \"{want}\"");
                        }
                    }
                }
            }
        }
    }

    [Fact]
    public void everyCoefficientBelow200000()
    {
        byte[] buf = new byte[D128Print.FORMAT_INTO_ROOM];
        for (long c = 0; c < 200000; c++)
        {
            Check(c, buf);
        }
    }

    [Fact]
    public void powersOfTenEdges()
    {
        byte[] buf = new byte[D128Print.FORMAT_INTO_ROOM];
        long p = 1;
        for (int k = 0; k <= 9; k++)
        {
            for (long d = -2; d <= 2; d++)
            {
                if (p + d >= 0)
                {
                    Check(p + d, buf);
                }
            }
            p *= 10;
        }
        Check(99999999, buf);
        Check(100000000, buf);
    }
}
