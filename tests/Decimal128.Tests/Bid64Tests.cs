// Decode tests for the decimal64 (BID) decoder d128_from_bid64.
//
// decimal64 is a strict subset of decimal128, so decoding a 64-bit BID word is
// exact: the resulting d128 must be bitwise-equal to the same value built from
// the Core factories. There is no decimal64 ENCODER (decode-only scope), so each
// hand case pairs a 64-bit BID pattern with its expected d128 rather than
// round-tripping. The Intel oracle checks the reference bid64_to_bid128 vectors.

using System;
using System.Collections.Generic;
using System.IO;
using System.Runtime.CompilerServices;
using Xunit;
using Decimal128.Internal;
using static Decimal128.Internal.BidSerde;

namespace Decimal128.Tests;

public class Bid64Tests
{
    private readonly record struct Tc(string Name, ulong Bid64, d128 Expected);

    [Fact]
    public void Bid64Decode_HandVectors()
    {
        var cases = new List<Tc>
        {
            // Case A finite (leading digit 0..7)
            new("one", 0x31C0_0000_0000_0001UL, d128.decimalFNZ_64x64(false, 0, 1, 0)),
            new("negOne", 0xB1C0_0000_0000_0001UL, d128.decimalFNZ_64x64(true, 0, 1, 0)),
            new("hundred_q0", 0x31C0_0000_0000_0064UL, d128.decimalFNZ_64x64(false, 0, 100, 0)),
            new("oneDotZeroZero", 0x3180_0000_0000_0064UL, d128.decimalFNZ_64x64(false, -2, 100, 0)),
            new("seven", 0x31C0_0000_0000_0007UL, d128.decimalFNZ_64x64(false, 0, 7, 0)),

            // Case B finite (leading digit 8, 9): combination 6940 -> prefix 8, coeff = 8*2^50 + 5.
            new("caseB_prefix8", (6940UL << 50) | 5UL, d128.decimalFNZ_64x64(false, 0, (8L << 50) | 5L, 0)),

            // non-canonical finite: prefix 9 (coeff >= 9*2^50 > 10^16-1) -> zero
            new("caseB_prefix9_noncanonical", 6941UL << 50, d128.d128_zero(false, 0)),

            // zero preserves sign and quantum
            new("posZero_q0", 0x31C0_0000_0000_0000UL, d128.d128_zero(false, 0)),

            // specials
            new("posInfinity", 0x7800_0000_0000_0000UL, d128.d128_infinity(false)),
            new("negInfinity", 0xF800_0000_0000_0000UL, d128.d128_infinity(true)),
            new("posQNaN", 0x7C00_0000_0000_0000UL, d128.d128_nan_64x64(false, false, 0, 0)),
            new("posSNaN", 0x7E00_0000_0000_0000UL, d128.d128_nan_64x64(false, true, 0, 0)),
            new("negQNaN", 0xFC00_0000_0000_0000UL, d128.d128_nan_64x64(true, false, 0, 0)),

            // NaN payloads
            new("qnan_payload_12345", 0x7C00_0000_0000_3039UL, d128.d128_nan_64x64(false, false, 12345, 0)),
            new("snan_payload_12345", 0x7E00_0000_0000_3039UL, d128.d128_nan_64x64(false, true, 12345, 0)),
            // 15-digit max canonical payload (10^15 - 1)
            new("qnan_payload_max15", 0x7C00_0000_0000_0000UL | 999_999_999_999_999UL,
                d128.d128_nan_64x64(false, false, 999_999_999_999_999L, 0)),
            // non-canonical payload (10^15) canonicalizes to zero
            new("qnan_payload_noncanonical", 0x7C00_0000_0000_0000UL | 1_000_000_000_000_000UL,
                d128.d128_nan_64x64(false, false, 0, 0)),
        };

        foreach (var tc in cases)
        {
            d128 decoded = d128_from_bid64(tc.Bid64);
            Assert.True(d128.d128_bitwiseEQ(decoded, tc.Expected), $"bid64 decode mismatch for {tc.Name}");
            Assert.Equal(d128.d128_isNAN(tc.Expected), d128.d128_isNAN(decoded));
            Assert.Equal(d128.d128_isSNAN(tc.Expected), d128.d128_isSNAN(decoded));
            Assert.Equal(d128.d128_isINF(tc.Expected), d128.d128_isINF(decoded));
            Assert.Equal(d128.d128_isZER(tc.Expected), d128.d128_isZER(decoded));
            Assert.Equal(d128.d128_signFlag(tc.Expected), d128.d128_signFlag(decoded));
            if (d128.d128_isFNZ(tc.Expected))
            {
                Assert.Equal(d128.d128_qExp(tc.Expected), d128.d128_qExp(decoded));
            }
        }
    }

    // bid64_to_bid128 operands whose expected result left-justifies the NaN payload
    // (a suspected libbid bug: convertFormat multiplies the payload by 10^18 when
    // widening). We preserve the raw payload per the codebase's BID convention.
    private static readonly HashSet<string> Bid64SkipCases = new()
    {
        "[7c00000000000001]",
        "[7c00000100000000]",
        "[7c00003b9aca0000]",
        "[7cf0000000000001]",
        "[fc00000000000001]",
        "[fc00000100000000]",
        "[fcf0000000000001]",
    };

    [Fact]
    public void Bid64ToBid128_IntelOracle()
    {
        string path = Path.Combine(ResolveResourcesPath(), "intel", "readtest.in");
        int checkedCount = 0;
        foreach (string raw in File.ReadLines(path))
        {
            string line = raw;
            int dash = line.IndexOf("--", StringComparison.Ordinal);
            if (dash >= 0) line = line.Substring(0, dash);
            line = line.Trim();
            if (line.Length == 0) continue;

            string[] tok = line.Split(new char[] { ' ', '\t' }, StringSplitOptions.RemoveEmptyEntries);
            if (tok.Length < 5 || tok[0] != "bid64_to_bid128") continue;

            string opHex = tok[2];
            string resHex = tok[3];
            int flagRegister = Convert.ToInt32(tok[4], 16);

            // (1) convertFormat signaled (sNaN -> qNaN + invalid): raw decode differs.
            if (flagRegister != 0) continue;
            // (2) libbid NaN-payload left-justify bug: preserve raw payload instead.
            if (Bid64SkipCases.Contains(opHex)) continue;

            var (bid64, ok1) = bid64ParseIntelHex(opHex);
            if (!ok1) continue;
            var (expectedBits, ok2) = bid128ParseIntelHex(resHex);
            if (!ok2) continue;

            d128 expected = d128_from_bid128(expectedBits);
            d128 decoded = d128_from_bid64(bid64);
            Assert.True(d128.d128_bitwiseEQ(decoded, expected), $"bid64_to_bid128 mismatch:\n  {line}");
            checkedCount++;
        }
        // 173 bid64_to_bid128 lines minus 14 sNaN (flag 01) minus 7 skipCases
        // leaves 152 exact widening vectors. Guard against silently checking none.
        Assert.True(checkedCount >= 150, $"expected ~152 bid64_to_bid128 vectors, only checked {checkedCount}");
    }

    // Resolve <repo>/resources/rosetta the same way RosettaTests does: honor the
    // DECIMAL128_TEST_RESOURCES override, else derive from this source file path.
    private static string ResolveResourcesPath([CallerFilePath] string thisFile = "")
    {
        string? env = Environment.GetEnvironmentVariable("DECIMAL128_TEST_RESOURCES");
        if (!string.IsNullOrEmpty(env)) return env;
        string testsDir = Path.GetDirectoryName(thisFile)!;
        return Path.GetFullPath(Path.Combine(testsDir, "..", "..", "resources", "rosetta"));
    }
}
