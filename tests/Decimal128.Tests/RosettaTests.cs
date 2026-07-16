using System;
using System.IO;
using System.Text;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Xunit;
using Xunit.Abstractions;
using Decimal128.Internal;

namespace Decimal128.Tests;

public enum Source
{
    Dectest,
    Fptest,
    Intel,
    Native
}

public class RosettaCase
{
    public Source Src { get; set; }
    public string Text { get; set; } = "";
    public string Operation { get; set; } = "";
    public List<string> Operands { get; set; } = new();
    public string Result { get; set; } = "";
    public string ExpectedFlags { get; set; } = ""; // canonical xuozi
    public string Rounding { get; set; } = ""; // canonical rounding token
    public string Traps { get; set; } = "";
}

public enum Outcome
{
    Pass,
    Fail,
    Unsupported
}

public class RosettaResult
{
    public int Total { get; set; }
    public int Passed { get; set; }
    public int Failed { get; set; }
    public int Unsupported { get; set; }
    public List<string> Failures { get; set; } = new();
}

public class RosettaTests
{
    private readonly ITestOutputHelper output;

    // The Rosetta corpora live once in the shared decimal128-resources submodule,
    // mounted at <repo>/resources (resources/rosetta), rather than duplicated per
    // port. Resolve them without hardcoding a machine path: honor the
    // DECIMAL128_TEST_RESOURCES env override (used by CI / relocated checkouts),
    // else derive the repo root from this source file — the .NET analog of rust's
    // CARGO_MANIFEST_DIR (captured at compile time via [CallerFilePath]).
    internal static readonly string ResourcesPath = ResolveResourcesPath();

    private static string ResolveResourcesPath([CallerFilePath] string thisFile = "")
    {
        string? env = Environment.GetEnvironmentVariable("DECIMAL128_TEST_RESOURCES");
        if (!string.IsNullOrEmpty(env))
        {
            return env;
        }
        // thisFile = <repo>/tests/Decimal128.Tests/RosettaTests.cs
        string testsDir = Path.GetDirectoryName(thisFile)!;
        return Path.GetFullPath(Path.Combine(testsDir, "..", "..", "resources", "rosetta"));
    }

    public RosettaTests(ITestOutputHelper output)
    {
        this.output = output;
    }

    private static string flagLettersCanonical(string s)
    {
        bool x = false, u = false, o = false, z = false, i = false;
        foreach (char ch in s)
        {
            switch (ch)
            {
                case 'x': x = true; break;
                case 'u': u = true; break;
                case 'o': o = true; break;
                case 'z': z = true; break;
                case 'i': i = true; break;
            }
        }
        var sb = new StringBuilder();
        if (x) sb.Append('x');
        if (u) sb.Append('u');
        if (o) sb.Append('o');
        if (z) sb.Append('z');
        if (i) sb.Append('i');
        return sb.ToString();
    }

    private static d128 decodeOperand(string s)
    {
        if (s == "#" || s == "S")
        {
            return d128.D128_SNAN0;
        }
        if (s == "Q")
        {
            return d128.D128_QNAN0;
        }
        if (s.Length > 0)
        {
            if (s[0] == '#')
            {
                var (u, ok) = SerdeHexParse.dpd128ParseDecTestHex(s);
                if (ok)
                {
                    return DpdSerde.d128_from_dpd128(u);
                }
            }
            else if (s[0] == '[')
            {
                var (u, ok) = SerdeHexParse.bid128ParseIntelHex(s);
                if (ok)
                {
                    return BidSerde.d128_from_bid128(u);
                }
            }
        }
        return D128Parse.d128_parseOrNaN(s);
    }

    private static Round roundingFromToken(string tok)
    {
        return tok switch
        {
            "TIES_TO_EVEN" => Round.ROUND_TIES_TO_EVEN,
            "TIES_TO_AWAY" => Round.ROUND_TIES_TO_AWAY,
            "TOWARD_ZERO" => Round.ROUND_TOWARD_ZERO,
            "TOWARD_POSITIVE" => Round.ROUND_TOWARD_POSITIVE,
            "TOWARD_NEGATIVE" => Round.ROUND_TOWARD_NEGATIVE,
            _ => Round.ROUND_TIES_TO_EVEN
        };
    }

    private static (Outcome, string) dispatch(RosettaCase c)
    {
        switch (c.Operation)
        {
            case "d128_toString":
                return checkFormat(c, D128Print.FORMAT_AUTO);
            case "d128_toExpString":
                return checkFormat(c, D128Print.FORMAT_EXPONENTIAL);
            case "d128_toEngString":
                return checkFormat(c, D128Print.FORMAT_ENGINEERING);
            case "d128_toRawString":
                return checkFormat(c, D128Print.FORMAT_COEFFICIENT_QEXP);
            case "d128_isSigned":
                return checkPredicate(c, d128.d128_signFlag);
            case "d128_isInf":
                return checkPredicate(c, d128.d128_isINF);
            case "d128_isFinite":
                return checkPredicate(c, d128.d128_isFIN);
            case "d128_isNaN":
                return checkPredicate(c, d128.d128_isNAN);
            case "d128_isSignaling":
                return checkPredicate(c, d128.d128_isSNAN);
            case "d128_isQNaN":
                return checkPredicate(c, d128.d128_isQNAN);
            case "d128_isNormal":
                return checkPredicate(c, d128.d128_isNormal);
            case "d128_isSubnormal":
                return checkPredicate(c, d128.d128_isSubnormal);
            case "d128_isZero":
                return checkPredicate(c, d128.d128_isZER);
            case "d128_fitsInt64":
                return checkPredicate(c, D128ToIntegral.d128_fitsInt64);
            case "d128_fitsUInt64":
                return checkPredicate(c, D128ToIntegral.d128_fitsUInt64);
            case "d128_add_ctx":
            case "add":
                return checkBinaryCtx(c, d128.d128_add_ctx);
            case "d128_subtract_ctx":
            case "subtract":
                return checkBinaryCtx(c, d128.d128_subtract_ctx);
            case "d128_multiply_ctx":
            case "multiply":
                return checkBinaryCtx(c, d128.d128_multiply_ctx);
            case "d128_divide_ctx":
            case "divide":
                return checkBinaryCtx(c, d128.d128_divide_ctx);
            case "d128_compare_ctx":
            case "compare":
                return checkCompareCtx(c, false);
            case "d128_compareSignaling_ctx":
            case "comparesig":
                return checkCompareCtx(c, true);
            case "d128_isEqual_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isEqual_ctx);
            case "d128_isLess_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isLess_ctx);
            case "d128_isGreater_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isGreater_ctx);
            case "d128_isGreaterEqual_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isGreaterEqual_ctx);
            case "d128_isGreaterUnordered_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isGreaterUnordered_ctx);
            case "d128_isLessEqual_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isLessEqual_ctx);
            case "d128_isLessUnordered_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isLessUnordered_ctx);
            case "d128_isNotEqual_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isNotEqual_ctx);
            case "d128_isNotGreater_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isNotGreater_ctx);
            case "d128_isNotLess_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isNotLess_ctx);
            case "d128_isOrdered_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isOrdered_ctx);
            case "d128_isUnordered_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isUnordered_ctx);
            case "d128_isGreaterSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isGreaterSignaling_ctx);
            case "d128_isGreaterEqualSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isGreaterEqualSignaling_ctx);
            case "d128_isGreaterUnorderedSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isGreaterUnorderedSignaling_ctx);
            case "d128_isLessSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isLessSignaling_ctx);
            case "d128_isLessEqualSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isLessEqualSignaling_ctx);
            case "d128_isLessUnorderedSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isLessUnorderedSignaling_ctx);
            case "d128_isNotGreaterSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isNotGreaterSignaling_ctx);
            case "d128_isNotLessSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isNotLessSignaling_ctx);
            case "d128_isEqualSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isEqualSignaling_ctx);
            case "d128_isNotEqualSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isNotEqualSignaling_ctx);
            case "d128_isOrderedSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isOrderedSignaling_ctx);
            case "d128_isUnorderedSignaling_ctx":
                return checkBinaryBoolCtx(c, D128ArithCompare.d128_isUnorderedSignaling_ctx);
            case "d128_divideInteger_ctx":
            case "divideint":
                return checkBinaryCtx(c, D128ArithDiv.d128_divideInteger_ctx);
            case "d128_fma_ctx":
            case "fma":
                return checkTernaryCtx(c, D128ArithFma.d128_fma_ctx);
            case "d128_remainder_ctx":
            case "remainder":
                return checkBinaryCtx(c, D128ArithDiv.d128_remainderTrunc_ctx);
            case "d128_remainderNear_ctx":
            case "remaindernear":
                return checkBinaryCtx(c, D128ArithDiv.d128_remainderNear_ctx);
            case "d128_roundToIntegralSignalInexact":
            case "tointegralx":
                return checkUnaryCtx(c, D128ToIntegral.d128_roundToIntegralSignalInexact);
            case "d128_round_integral_nearest_even":
                return checkUnaryCtx(c, D128ToIntegral.d128_roundToIntegralTiesToEven_ctx);
            case "d128_round_integral_nearest_away":
                return checkUnaryCtx(c, D128ToIntegral.d128_roundToIntegralTiesToAway_ctx);
            case "d128_round_integral_zero":
                return checkUnaryCtx(c, D128ToIntegral.d128_roundToIntegralTowardZero_ctx);
            case "d128_round_integral_positive":
                return checkUnaryCtx(c, D128ToIntegral.d128_roundToIntegralTowardPositive_ctx);
            case "d128_round_integral_negative":
                return checkUnaryCtx(c, D128ToIntegral.d128_roundToIntegralTowardNegative_ctx);
            case "d128_sqrt_ctx":
            case "squareroot":
                return checkUnaryCtx(c, D128Sqrt.d128_sqrt_ctx);
            case "d128_square_ctx":
                return checkUnaryCtx(c, D128ArithMul.d128_square_ctx);
            case "d128_pow_ctx":
                return checkBinaryCtx(c, D128Pow.d128_pow_ctx);
            case "d128_pown_ctx":
                return checkIntExpCtx(c, D128Pown.d128_pown_ctx);
            case "d128_rootn_ctx":
                return checkIntExpCtx(c, D128Rootn.d128_rootn_ctx);
            case "d128_compound_ctx":
                return checkIntExpCtx(c, D128Compound.d128_compound_ctx);
            case "d128_exp_ctx":
                return checkUnaryCtx(c, D128Exp.d128_exp_ctx);
            case "d128_exp10_ctx":
                return checkUnaryCtx(c, D128Exp.d128_exp10_ctx);
            case "d128_ln_ctx":
                return checkUnaryCtx(c, D128Log.d128_ln_ctx);
            case "d128_log10_ctx":
                return checkUnaryCtx(c, D128Log.d128_log10_ctx);
            case "d128_stripTrailingZeros":
            case "reduce":
                return checkUnaryCtx(c, (x, ctx) => D128StripTrailingZeros.d128_stripTrailingZeros_ctx(x, 6176, ctx));
            case "d128_quantize_ctxnull":
            case "quantize":
                return checkBinaryCtx(c, D128Quantize.d128_quantize_ctx);
            case "d128_logB_ctxnull":
            case "logb":
                return checkUnaryCtx(c, D128LogBScaleB.d128_logB_ctxnull);
            case "d128_scaleB_ctxnull":
            case "scaleb":
                return checkScaleB(c);
            case "d128_isSameQuantum":
            case "samequantum":
                return checkBinaryBoolCtx(c, (x, y, _) => D128LogBScaleB.d128_isSameQuantum(x, y));
            case "d128_minimum_ctx":
                return checkBinaryCtx(c, D128MinMax.d128_minimum_ctx);
            case "d128_maximum_ctx":
                return checkBinaryCtx(c, D128MinMax.d128_maximum_ctx);
            case "d128_minimumMagnitude_ctx":
                return checkBinaryCtx(c, D128MinMax.d128_minimumMagnitude_ctx);
            case "d128_maximumMagnitude_ctx":
                return checkBinaryCtx(c, D128MinMax.d128_maximumMagnitude_ctx);
            case "d128_minimumNumber_ctx":
            case "min":
                return checkMinMaxNumber(c, D128MinMax.d128_minimumNumber_ctx);
            case "d128_maximumNumber_ctx":
            case "max":
                return checkMinMaxNumber(c, D128MinMax.d128_maximumNumber_ctx);
            case "d128_minimumMagnitudeNumber_ctx":
            case "minmag":
                return checkMinMaxNumber(c, D128MinMax.d128_minimumMagnitudeNumber_ctx);
            case "d128_maximumMagnitudeNumber_ctx":
            case "maxmag":
                return checkMinMaxNumber(c, D128MinMax.d128_maximumMagnitudeNumber_ctx);
            case "d128_totalOrder":
                return checkBinaryBoolCtx(c, (x, y, _) => D128TotalOrder.d128_isTotallyOrdered(x, y));
            case "d128_totalOrderMag":
                return checkBinaryBoolCtx(c, (x, y, _) => D128TotalOrder.d128_isTotallyOrderedMag(x, y));
            case "comparetotal":
                return checkCompareInt(c, D128TotalOrder.d128_compareTotal);
            case "comparetotmag":
                return checkCompareInt(c, D128TotalOrder.d128_compareTotalMag);
            case "d128_nextUp_ctxnull":
            case "nextplus":
                return checkUnaryCtx(c, D128NextUpDown.d128_nextUp_ctxnull);
            case "d128_nextDown_ctxnull":
            case "nextminus":
                return checkUnaryCtx(c, D128NextUpDown.d128_nextDown_ctxnull);
            case "d128_copy":
            case "copy":
                return checkUnaryQuiet(c, d128.d128_copy);
            case "d128_abs":
            case "copyabs":
                return checkUnaryQuiet(c, d128.d128_abs);
            case "d128_negate":
            case "copynegate":
                return checkUnaryQuiet(c, d128.d128_negate);
            case "d128_copySign":
            case "copysign":
                return checkBinaryQuiet(c, d128.d128_copySign);
            case "d128_ieeeClass":
            case "class":
                return checkClass(c);
            case "d128_canonical":
            case "canonical":
                return checkUnaryQuiet(c, d128.d128_copy);
            case "apply":
                return dispatchApply(c);
            case "d128_quantexp":
                return checkQuantExp(c);
            case "d128_to_int64_rnint":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TiesToEven_ctxnull);
            case "d128_to_int64_rninta":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TiesToAway_ctxnull);
            case "d128_to_int64_ceil":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TowardPositive_ctxnull);
            case "d128_to_int64_floor":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TowardNegative_ctxnull);
            case "d128_to_int64_int":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TowardZero_ctxnull);
            case "d128_to_int64_xrnint":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TiesToEvenSignalInexact_ctxnull);
            case "d128_to_int64_xrninta":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TiesToAwaySignalInexact_ctxnull);
            case "d128_to_int64_xceil":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TowardPositiveSignalInexact_ctxnull);
            case "d128_to_int64_xfloor":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TowardNegativeSignalInexact_ctxnull);
            case "d128_to_int64_xint":
                return checkToInt64(c, D128ToIntegral.d128_toInt64TowardZeroSignalInexact_ctxnull);
            case "d128_to_uint64_rnint":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TiesToEven_ctxnull);
            case "d128_to_uint64_rninta":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TiesToAway_ctxnull);
            case "d128_to_uint64_ceil":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TowardPositive_ctxnull);
            case "d128_to_uint64_floor":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TowardNegative_ctxnull);
            case "d128_to_uint64_int":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TowardZero_ctxnull);
            case "d128_to_uint64_xrnint":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TiesToEvenSignalInexact_ctxnull);
            case "d128_to_uint64_xrninta":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TiesToAwaySignalInexact_ctxnull);
            case "d128_to_uint64_xceil":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TowardPositiveSignalInexact_ctxnull);
            case "d128_to_uint64_xfloor":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TowardNegativeSignalInexact_ctxnull);
            case "d128_to_uint64_xint":
                return checkToUInt64(c, D128ToIntegral.d128_toUInt64TowardZeroSignalInexact_ctxnull);
            // decimal64 -> decimal128 widening decode (exact). The operand is a
            // 16-hex bid64/dpd64 word in brackets, parsed op-specifically (not the
            // generic decodeOperand, which expects 32-hex bid128 / #dpd128 /
            // decimal); the exact widening subset never rounds or signals.
            case "d128_from_bid64":
                return checkFromDecimal64(c, BidSerde.d128_from_bid64);
            case "d128_from_dpd64":
                return checkFromDecimal64(c, DpdSerde.d128_from_dpd64);
            // decimal character sequence -> decimal128 (strict parse). Native-only.
            // The operand is the RAW string, taken verbatim (NOT the generic
            // decodeOperand, whose failure case is deliberately un-parseable). A
            // FAIL result asserts the strict parser rejects it; otherwise the parsed
            // value is compared bitwise against the decoded expected.
            case "d128_parse":
                return checkParse(c);
            default:
                return (Outcome.Unsupported, "no dispatch arm for " + c.Operation);
        }
    }

    private static (Outcome, string) checkFormat(RosettaCase c, int style)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        string got = D128Print.d128_format(decodeOperand(c.Operands[0]), style);
        if (got == c.Result && c.ExpectedFlags == "")
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} want {c.Result}");
    }

    private static (Outcome, string) checkPredicate(RosettaCase c, Func<d128, bool> pred)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        string got = pred(decodeOperand(c.Operands[0])) ? "1" : "0";
        if (got == c.Result)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} want {c.Result}");
    }

    private static (Outcome, string) checkBinaryCtx(RosettaCase c, Func<d128, d128, context, d128> op)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        d128 z = op(decodeOperand(c.Operands[0]), decodeOperand(c.Operands[1]), ctx);

        if (c.Src == Source.Fptest)
        {
            if (c.Result == "#")
            {
                return verifyFptestFlags(ctx.exceptionLetters(), c.ExpectedFlags);
            }
            d128 expected = decodeOperand(c.Result);
            if (d128.d128_bitwiseEQ(z, expected))
            {
                return verifyFptestFlags(ctx.exceptionLetters(), c.ExpectedFlags);
            }
            int? delta = trapWrapDelta(c, z, ctx);
            if (delta.HasValue)
            {
                d128 unwrapped = D128LogBScaleB.d128_scaleB_ctxnull(expected, delta.Value, ctx);
                if (d128.d128_bitwiseEQ(unwrapped, z))
                {
                    return (Outcome.Pass, "");
                }
                return (Outcome.Fail, $"trap-unwrap mismatch: unwrapped {D128Print.d128_format(unwrapped, D128Print.FORMAT_COEFFICIENT_QEXP)} vs obs {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)}");
            }
            return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)}");
        }
        else
        {
            d128 expected = decodeOperand(c.Result);
            if (c.Src == Source.Intel)
            {
                expected = intelNanBinary(decodeOperand(c.Operands[0]), decodeOperand(c.Operands[1]), expected);
            }
            if (d128.d128_bitwiseEQ(z, expected) && ctx.exceptionLetters() == c.ExpectedFlags)
            {
                return (Outcome.Pass, "");
            }
            return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={ctx.exceptionLetters()} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
        }
    }

    private static (Outcome, string) verifyFptestFlags(string obsFlags, string expFlags)
    {
        string obsSinU = removingChar(obsFlags, 'u');
        string expSinU = removingChar(expFlags, 'u');
        if (obsFlags.Contains('u') && !expFlags.Contains('u'))
        {
            return (Outcome.Fail, $"reported underflow but fptest did not: obs '{obsFlags}' exp '{expFlags}'");
        }
        if (obsSinU != expSinU)
        {
            return (Outcome.Fail, $"flags obs: '{obsFlags}' exp: '{expFlags}' (u-stripped)");
        }
        return (Outcome.Pass, "");
    }

    private static string removingChar(string s, char c)
    {
        var sb = new StringBuilder();
        foreach (char ch in s)
        {
            if (ch != c) sb.Append(ch);
        }
        return sb.ToString();
    }

    private const int trapWrapBias = 9216;

    private static int? trapWrapDelta(RosettaCase tc, d128 observed, context ctx)
    {
        string traps = tc.Traps;
        if (traps.Contains('o') && tc.ExpectedFlags.Contains('o') && ctx.isOverflow())
        {
            return trapWrapBias;
        }
        if (traps.Contains('u') && tc.ExpectedFlags.Contains('u')
            && d128.d128_isFinite(observed) && !d128.d128_isNormal(observed))
        {
            return -trapWrapBias;
        }
        return null;
    }

    private static (Outcome, string) checkBinaryQuiet(RosettaCase c, Func<d128, d128, d128> op)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        d128 z = op(decodeOperand(c.Operands[0]), decodeOperand(c.Operands[1]));
        d128 expected = decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(z, expected) && c.ExpectedFlags == "")
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags=\"\" want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
    }

    private static readonly string[] classStrings = new string[]
    {
        "sNaN", "NaN", "-Infinity", "-Normal", "-Subnormal", "-Zero", "+Zero", "+Subnormal", "+Normal", "+Infinity"
    };

    private static (Outcome, string) checkClass(RosettaCase c)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        int cls = d128.d128_ieeeClass(decodeOperand(c.Operands[0]));
        string got;
        bool match;
        if (c.Src == Source.Intel)
        {
            got = cls.ToString();
            match = got == c.Result;
        }
        else
        {
            got = classStrings[cls];
            match = got == c.Result;
        }
        if (match && c.ExpectedFlags == "")
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} want {c.Result}");
    }

    private static (Outcome, string) checkTernaryCtx(RosettaCase c, Func<d128, d128, d128, context, d128> op)
    {
        if (c.Operands.Count != 3) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        d128 z = op(decodeOperand(c.Operands[0]), decodeOperand(c.Operands[1]), decodeOperand(c.Operands[2]), ctx);
        d128 expected = decodeOperand(c.Result);
        if (c.Src == Source.Intel)
        {
            expected = intelNanTernary(decodeOperand(c.Operands[0]), decodeOperand(c.Operands[1]), decodeOperand(c.Operands[2]), expected);
        }
        if (d128.d128_bitwiseEQ(z, expected) && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={ctx.exceptionLetters()} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
    }

    private static (Outcome, string) checkUnaryCtx(RosettaCase c, Func<d128, context, d128> op)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        d128 z = op(decodeOperand(c.Operands[0]), ctx);
        d128 expected = decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(z, expected) && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={ctx.exceptionLetters()} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
    }

    // Shared driver for the (base, int exponent) ctx ops: pown, rootn, compound.
    private static (Outcome, string) checkIntExpCtx(RosettaCase c, System.Func<d128, int, context, d128> op)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        if (!int.TryParse(c.Operands[1], out int n)) return (Outcome.Unsupported, "non-integer exponent");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        d128 z = op(decodeOperand(c.Operands[0]), n, ctx);
        d128 expected = decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(z, expected) && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={ctx.exceptionLetters()} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
    }

    private static (Outcome, string) checkCompareCtx(RosettaCase c, bool signaling)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        d128 x = decodeOperand(c.Operands[0]);
        d128 y = decodeOperand(c.Operands[1]);
        int code = signaling ? D128ArithCompare.d128_comparePartialSignaling_ctx(x, y, ctx) : D128ArithCompare.d128_comparePartial_ctx(x, y, ctx);
        bool match;
        string got;
        if (code == D128ArithCompare.CMP754_UNORDERED)
        {
            d128 gotNaN = context.ctxNanOperand2_ctxnull(null, x, y);
            match = d128.d128_bitwiseEQ(gotNaN, decodeOperand(c.Result));
            got = D128Print.d128_format(gotNaN, D128Print.FORMAT_AUTO);
        }
        else
        {
            int n = code - 1;
            if (c.Result.Length > 0 && (c.Result[0] == '#' || c.Result[0] == '['))
            {
                got = D128Print.d128_format(d128.d128_fromInt64(n), D128Print.FORMAT_COEFFICIENT_QEXP);
                match = d128.d128_bitwiseEQ(d128.d128_fromInt64(n), decodeOperand(c.Result));
            }
            else
            {
                got = n.ToString();
                match = got == c.Result;
            }
        }
        if (match && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} flags={ctx.exceptionLetters()} want {c.Result} flags={c.ExpectedFlags}");
    }

    private static (Outcome, string) checkBinaryBoolCtx(RosettaCase c, Func<d128, d128, context, bool> op)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        string got = op(decodeOperand(c.Operands[0]), decodeOperand(c.Operands[1]), ctx) ? "1" : "0";
        if (got == c.Result && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} flags={ctx.exceptionLetters()} want {c.Result} flags={c.ExpectedFlags}");
    }

    private static (Outcome, string) dispatchApply(RosettaCase c)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        d128 val = decodeOperand(c.Operands[0]);
        if (c.Result.StartsWith("#"))
        {
            U128 dpd = DpdSerde.d128_to_dpd128(val);
            string got = $"#{dpd.dw1:X16}{dpd.dw0:X16}";
            if (string.Equals(got, c.Result, StringComparison.OrdinalIgnoreCase))
            {
                return (Outcome.Pass, "");
            }
            return (Outcome.Fail, $"encode got {got} want {c.Result}");
        }
        else
        {
            string got = D128Print.d128_format(val, D128Print.FORMAT_AUTO);
            if (got == c.Result)
            {
                return (Outcome.Pass, "");
            }
            return (Outcome.Fail, $"decode got {got} want {c.Result}");
        }
    }

    private static (Outcome, string) checkQuantExp(RosettaCase c)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        int got = D128LogBScaleB.d128_quantumInt_ctxnull(decodeOperand(c.Operands[0]), ctx);
        long expected = long.Parse(c.Result);
        if (got == expected && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} flags={ctx.exceptionLetters()} want {expected} flags={c.ExpectedFlags}");
    }

    private static (Outcome, string) checkToInt64(RosettaCase c, Func<d128, context, long> op)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        long got = op(decodeOperand(c.Operands[0]), ctx);
        long expected;
        if (!long.TryParse(c.Result, out expected))
        {
            expected = long.MinValue;
        }
        if (got == expected && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} flags={ctx.exceptionLetters()} want {expected} flags={c.ExpectedFlags}");
    }

    // Convert-to-UInt64 (directed, 5 directions x {quiet, signal-inexact}). The
    // expected result can exceed Int64.MaxValue (e.g. Intel's 2^63 invalid
    // sentinel), so parse it as ulong. On an invalid conversion the value is an
    // implementation-defined sentinel -- our core returns 0, Intel returns 2^63 --
    // so once the 'i' flag is raised only the flag is checked.
    private static (Outcome, string) checkToUInt64(RosettaCase c, Func<d128, context, ulong> op)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        ulong got = op(decodeOperand(c.Operands[0]), ctx);
        ulong expected;
        if (!ulong.TryParse(c.Result, out expected))
        {
            expected = 0;
        }
        bool invalid = ctx.exceptionLetters().Contains('i');
        bool valueOK = (got == expected) || (invalid && got == 0);
        if (valueOK && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} flags={ctx.exceptionLetters()} want {expected} flags={c.ExpectedFlags}");
    }

    // Parse a decimal64 operand written as a 16-hex word (optionally bracketed,
    // "[XXXXXXXXXXXXXXXX]") to its raw ulong bits. Op-specific: the from_bid64 /
    // from_dpd64 arms carry a 16-hex decimal64 word that the generic
    // decodeOperand (32-hex bid128 / #dpd128 / decimal) would misparse.
    internal static ulong decode64Hex(string s)
    {
        string t = s;
        if (t.Length > 0 && t[0] == '[') t = t.Substring(1);
        if (t.Length > 0 && t[t.Length - 1] == ']') t = t.Substring(0, t.Length - 1);
        return Convert.ToUInt64(t, 16);
    }

    private static (Outcome, string) checkFromDecimal64(RosettaCase c, Func<ulong, d128> op)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        d128 z = op(decode64Hex(c.Operands[0]));
        d128 expected = decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(z, expected) && c.ExpectedFlags == "")
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)}");
    }

    // Strict decimal-string -> decimal128 parse. The operand is the RAW input,
    // passed verbatim to the strict (failable) core entry d128_parse, which returns
    // (value, ok). A FAIL result asserts the parser rejects the input (ok==false);
    // otherwise the parsed value is compared bitwise to the decoded expected.
    private static (Outcome, string) checkParse(RosettaCase c)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        var (v, ok) = D128Parse.d128_parse(c.Operands[0]);
        if (c.Result == "FAIL")
        {
            // Reject expected: observed did-parse-succeed must be false.
            if (!ok)
            {
                return (Outcome.Pass, "");
            }
            return (Outcome.Fail, $"expected FAIL but parsed {D128Print.d128_format(v, D128Print.FORMAT_COEFFICIENT_QEXP)}");
        }
        // Success expected: poison sNaN0 on an impossible failure so it mismatches.
        d128 got = ok ? v : d128.D128_SNAN0;
        d128 expected = decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(got, expected) && c.ExpectedFlags == "")
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(got, D128Print.FORMAT_COEFFICIENT_QEXP)} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)}");
    }

    private static (Outcome, string) checkScaleB(RosettaCase c)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        d128 val = decodeOperand(c.Operands[0]);
        int n;
        if (!int.TryParse(c.Operands[1], out n))
        {
            return (Outcome.Unsupported, "non-integer exponent");
        }
        d128 z = D128LogBScaleB.d128_scaleB_ctxnull(val, n, ctx);
        d128 expected = decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(z, expected) && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={ctx.exceptionLetters()} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
    }

    private static (Outcome, string) checkCompareInt(RosettaCase c, Func<d128, d128, int> op)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        if (c.Operands[0] == "#" || c.Operands[1] == "#")
        {
            return (Outcome.Unsupported, "conversion-syntax operand outside totalOrder domain");
        }
        int got = op(decodeOperand(c.Operands[0]), decodeOperand(c.Operands[1]));
        int expected;
        if (c.Result == "-1" || c.Result == "0" || c.Result == "1")
        {
            expected = int.Parse(c.Result);
        }
        else
        {
            d128 expVal = decodeOperand(c.Result);
            if (d128.d128_isNegative(expVal)) expected = -1;
            else if (d128.d128_isZER(expVal)) expected = 0;
            else expected = 1;
        }
        if (got == expected)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {got} want {expected}");
    }

    private static (Outcome, string) checkUnaryQuiet(RosettaCase c, Func<d128, d128> op)
    {
        if (c.Operands.Count != 1) return (Outcome.Unsupported, "bad operand count");
        d128 z = op(decodeOperand(c.Operands[0]));
        d128 expected = decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(z, expected) && c.ExpectedFlags == "")
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags=\"\" want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
    }

    private static (Outcome, string) checkMinMaxNumber(RosettaCase c, Func<d128, d128, context, d128> op)
    {
        if (c.Operands.Count != 2) return (Outcome.Unsupported, "bad operand count");
        if (c.Rounding == "UNSUPPORTED_ROUNDING") return (Outcome.Unsupported, "unsupported rounding");
        d128 x = decodeOperand(c.Operands[0]);
        d128 y = decodeOperand(c.Operands[1]);
        if ((d128.d128_isSNAN(x) && !d128.d128_isNAN(y)) || (d128.d128_isSNAN(y) && !d128.d128_isNAN(x)))
        {
            return (Outcome.Unsupported, "sNaN handling diverges: 754-2019 minimumNumber vs decNumber minNum");
        }
        var ctx = context.newContextRound(roundingFromToken(c.Rounding));
        d128 z = op(x, y, ctx);
        d128 expected = decodeOperand(c.Result);
        if (c.Src == Source.Intel)
        {
            bool isMax = c.Operation.Contains("max");
            expected = intelNanBinary(x, y, expected);
            expected = intelNumber(x, y, expected, isMax);
        }
        if (d128.d128_bitwiseEQ(z, expected) && ctx.exceptionLetters() == c.ExpectedFlags)
        {
            return (Outcome.Pass, "");
        }
        return (Outcome.Fail, $"got {D128Print.d128_format(z, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={ctx.exceptionLetters()} want {D128Print.d128_format(expected, D128Print.FORMAT_COEFFICIENT_QEXP)} flags={c.ExpectedFlags}");
    }

    private static d128 intelNanBinary(d128 op1, d128 op2, d128 expected)
    {
        if (!(d128.d128_isNAN(expected) && d128.d128_isNAN(op1) && d128.d128_isNAN(op2))) return expected;

        d128 intelChoice = d128.d128_quieted(op1);
        if (d128.d128_bitwiseEQ(expected, intelChoice))
        {
            if (d128.d128_isSNAN(op1)) return d128.d128_quieted(op1);
            if (d128.d128_isSNAN(op2)) return d128.d128_quieted(op2);
            return d128.d128_quieted(op1);
        }
        return expected;
    }

    private static d128 intelNanTernary(d128 op1, d128 op2, d128 op3, d128 expected)
    {
        if (!d128.d128_isNAN(expected)) return expected;
        bool anyNaN = d128.d128_isNAN(op1) || d128.d128_isNAN(op2) || d128.d128_isNAN(op3);
        if (!anyNaN) return expected;

        d128 src = op3;
        if (d128.d128_isNAN(op2)) src = op2;
        if (d128.d128_isNAN(op1)) src = op1;
        d128 intelChoice = d128.d128_quieted(src);
        if (!d128.d128_bitwiseEQ(expected, intelChoice)) return expected;

        if (d128.d128_isSNAN(op1)) return d128.d128_quieted(op1);
        if (d128.d128_isSNAN(op2)) return d128.d128_quieted(op2);
        if (d128.d128_isSNAN(op3)) return d128.d128_quieted(op3);
        if (d128.d128_isNAN(op1)) return d128.d128_quieted(op1);
        if (d128.d128_isNAN(op2)) return d128.d128_quieted(op2);
        return d128.d128_quieted(op3);
    }

    private static readonly d128 zero = d128.d128_fromInt64(0);

    private static d128 intelNumber(d128 op1, d128 op2, d128 expected, bool isMax)
    {
        bool xNaN = d128.d128_isNAN(op1);
        bool yNaN = d128.d128_isNAN(op2);

        if (xNaN != yNaN && d128.d128_isNAN(expected))
        {
            if (xNaN && d128.d128_isSNAN(op1)) return op2;
            if (yNaN && d128.d128_isSNAN(op2)) return op1;
        }

        if (!xNaN && !yNaN &&
            D128ArithCompare.comparePartialQuiet754(op1, op2) == D128ArithCompare.CMP754_EQ &&
            D128ArithCompare.comparePartialQuiet754(op1, zero) != D128ArithCompare.CMP754_EQ &&
            !d128.d128_bitwiseEQ(op1, op2))
        {
            bool negative = D128ArithCompare.comparePartialQuiet754(op1, zero) == D128ArithCompare.CMP754_LT;
            bool wantLargerExponent = isMax ? !negative : negative;
            int e1 = D128LogBScaleB.d128_quantumInt_ctxnull(op1, null);
            int e2 = D128LogBScaleB.d128_quantumInt_ctxnull(op2, null);
            bool keepFirst = wantLargerExponent ? (e1 >= e2) : (e1 <= e2);
            return keepFirst ? op1 : op2;
        }

        return expected;
    }

    private static RosettaCase parseNativeLine(string line)
    {
        line = line.Trim();
        if (line == "" || line.StartsWith("//"))
        {
            return null!;
        }
        int arrow = line.IndexOf("->");
        if (arrow < 0) return null!;
        string leftPart = line.Substring(0, arrow).Trim();
        string rightPart = line.Substring(arrow + 2).Trim();
        string[] left = leftPart.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries);
        string[] right = rightPart.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries);
        if (left.Length < 2 || right.Length < 1) return null!;
        var c = new RosettaCase
        {
            Src = Source.Native,
            Text = line,
            Operation = left[0],
            Rounding = left[1],
            Result = right[0]
        };
        for (int i = 2; i < left.Length; i++) c.Operands.Add(left[i]);
        if (right.Length > 1)
        {
            c.ExpectedFlags = flagLettersCanonical(string.Join("", right, 1, right.Length - 1));
        }
        return c;
    }

    internal static List<RosettaCase> loadNativeFile(string path)
    {
        var list = new List<RosettaCase>();
        foreach (var line in File.ReadLines(path))
        {
            var c = parseNativeLine(line);
            if (c != null)
            {
                list.Add(c);
            }
        }
        return list;
    }

    private static string dectestConditionsToFlags(string[] words, int startIndex)
    {
        var sb = new StringBuilder();
        for (int i = startIndex; i < words.Length; i++)
        {
            switch (words[i].ToLower())
            {
                case "inexact": sb.Append('x'); break;
                case "underflow": sb.Append('u'); break;
                case "overflow": sb.Append('o'); break;
                case "division_by_zero": sb.Append('z'); break;
                case "invalid_operation":
                case "division_undefined":
                case "division_impossible":
                case "conversion_syntax":
                    sb.Append('i');
                    break;
            }
        }
        return flagLettersCanonical(sb.ToString());
    }

    private static string unquoteDectest(string s)
    {
        if (s.Length >= 2 && s[0] == '\'' && s[s.Length - 1] == '\'')
        {
            return s.Substring(1, s.Length - 2);
        }
        return s;
    }

    private static RosettaCase parseDectestLine(string line, string rounding)
    {
        line = line.Trim();
        if (line == "" || line.StartsWith("--")) return null!;
        int arrow = line.IndexOf("->");
        if (arrow < 0) return null!;
        string leftPart = line.Substring(0, arrow).Trim();
        string rightPart = line.Substring(arrow + 2).Trim();
        string[] left = leftPart.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries);
        string[] right = rightPart.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries);
        if (left.Length < 3 || right.Length < 1) return null!;
        var c = new RosettaCase
        {
            Src = Source.Dectest,
            Text = line,
            Operation = left[1],
            Result = unquoteDectest(right[0]),
            Rounding = rounding
        };
        for (int i = 2; i < left.Length; i++)
        {
            c.Operands.Add(unquoteDectest(left[i]));
        }
        if (right.Length > 1)
        {
            c.ExpectedFlags = dectestConditionsToFlags(right, 1);
        }
        return c;
    }

    private static (string, bool) parseDectestRounding(string line)
    {
        string l = line.Trim().ToLower();
        if (!l.StartsWith("rounding:")) return ("", false);
        string mode = l.Substring("rounding:".Length).Trim();
        return mode switch
        {
            "half_even" => ("TIES_TO_EVEN", true),
            "half_up" => ("TIES_TO_AWAY", true),
            "down" => ("TOWARD_ZERO", true),
            "ceiling" => ("TOWARD_POSITIVE", true),
            "floor" => ("TOWARD_NEGATIVE", true),
            _ => (roundingUnsupported, true)
        };
    }

    private static (int, bool) parseDectestPrecision(string line)
    {
        string l = line.Trim().ToLower();
        if (!l.StartsWith("precision:")) return (0, false);
        string precStr = l.Substring("precision:".Length).Trim();
        return (int.Parse(precStr), true);
    }

    private const string roundingUnsupported = "UNSUPPORTED_ROUNDING";

    internal static List<RosettaCase> loadDectestFile(string path)
    {
        var list = new List<RosettaCase>();
        string rounding = "TIES_TO_EVEN";
        int precision = 34; // default
        foreach (var line in File.ReadLines(path))
        {
            var (r, okRnd) = parseDectestRounding(line);
            if (okRnd)
            {
                rounding = r;
                continue;
            }
            var (p, okPrec) = parseDectestPrecision(line);
            if (okPrec)
            {
                precision = p;
                continue;
            }
            var c = parseDectestLine(line, rounding);
            if (c != null)
            {
                if (precision == 34)
                {
                    list.Add(c);
                }
            }
        }
        return list;
    }

    internal static RosettaCase? parseFptestLine(string line)
    {
        string trimmed = line.Trim();
        if (trimmed.Length == 0 || trimmed.StartsWith("--")) return null;
        string[] tokens = trimmed.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries);
        if (tokens.Length == 0) return null;
        string t0 = tokens[0];
        if (!t0.StartsWith("d128")) return null;
        string op = t0.Substring(4);
        string roundStr = tokens[1];
        string rounding = roundStr switch
        {
            "=0" => "TIES_TO_EVEN",
            "=^" => "TIES_TO_AWAY",
            ">" => "TOWARD_POSITIVE",
            "<" => "TOWARD_NEGATIVE",
            "0" => "TOWARD_ZERO",
            _ => throw new Exception($"unknown fptest rounding: {roundStr}")
        };
        int idx = 2;
        string traps = "";
        if (idx < tokens.Length && isFptestExceptionStr(tokens[idx]))
        {
            traps = tokens[idx];
            idx++;
        }
        var operands = new List<string>();
        while (idx < tokens.Length && tokens[idx] != "->")
        {
            operands.Add(tokens[idx]);
            idx++;
        }
        if (idx >= tokens.Length) return null;
        idx++; // skip "->"
        if (idx >= tokens.Length) return null;
        string result = tokens[idx];
        idx++;
        string exceptions = idx < tokens.Length ? tokens[idx] : "";

        string mappedOp = op switch
        {
            "+" => "add",
            "-" => "subtract",
            "*" => "multiply",
            "/" => "divide",
            _ => op
        };

        return new RosettaCase
        {
            Src = Source.Fptest,
            Text = line,
            Operation = mappedOp,
            Result = result,
            Rounding = rounding,
            ExpectedFlags = flagLettersCanonical(exceptions),
            Traps = traps,
            Operands = operands
        };
    }

    private static bool isFptestExceptionStr(string s)
    {
        if (s.Length == 0) return false;
        foreach (char c in s)
        {
            if (c != 'x' && c != 'u' && c != 'o' && c != 'z' && c != 'i') return false;
        }
        return true;
    }

    private static readonly HashSet<string> intelInclude = new()
    {
        "bid128_abs", "bid128_add", "bid128_class", "bid128_copySign", "bid128_div", "bid128_fma",
        "bid128_isFinite", "bid128_isInf", "bid128_isNaN", "bid128_isNormal", "bid128_isSignaling",
        "bid128_isSigned", "bid128_isSubnormal", "bid128_isZero", "bid128_maxnum", "bid128_maxnum_mag",
        "bid128_minnum", "bid128_minnum_mag", "bid128_mul", "bid128_nextdown", "bid128_nextup",
        "bid128_quantexp", "bid128_quantize", "bid128_quiet_equal", "bid128_quiet_greater",
        "bid128_quiet_greater_equal", "bid128_quiet_greater_unordered", "bid128_quiet_less",
        "bid128_quiet_less_equal", "bid128_quiet_less_unordered", "bid128_quiet_not_equal",
        "bid128_quiet_not_greater", "bid128_quiet_not_less", "bid128_quiet_ordered", "bid128_quiet_unordered",
        "bid128_rem", "bid128_round_integral_exact", "bid128_round_integral_nearest_away",
        "bid128_round_integral_nearest_even", "bid128_round_integral_negative", "bid128_round_integral_positive",
        "bid128_round_integral_zero", "bid128_sameQuantum", "bid128_scalbn", "bid128_signaling_greater",
        "bid128_signaling_greater_equal", "bid128_signaling_greater_unordered", "bid128_signaling_less",
        "bid128_signaling_less_equal", "bid128_signaling_less_unordered", "bid128_signaling_not_greater",
        "bid128_signaling_not_less", "bid128_sqrt", "bid128_sub", "bid128_to_int64_rnint",
        "bid128_to_int64_rninta", "bid128_to_int64_ceil", "bid128_to_int64_floor", "bid128_to_int64_int",
        "bid128_to_int64_xrnint", "bid128_to_int64_xrninta", "bid128_to_int64_xceil", "bid128_to_int64_xfloor",
        "bid128_to_int64_xint", "bid128_to_uint64_int", "bid128_to_uint64_rnint", "bid128_to_uint64_rninta",
        "bid128_to_uint64_ceil", "bid128_to_uint64_floor", "bid128_to_uint64_xrnint", "bid128_to_uint64_xrninta",
        "bid128_to_uint64_xceil", "bid128_to_uint64_xfloor", "bid128_to_uint64_xint",
        "bid128_totalOrder", "bid128_totalOrderMag"
    };

    private static string intelRoundingToToken(int r)
    {
        return r switch
        {
            0 => "TIES_TO_EVEN",
            1 => "TOWARD_NEGATIVE",
            2 => "TOWARD_POSITIVE",
            3 => "TOWARD_ZERO",
            4 => "TIES_TO_AWAY",
            _ => throw new Exception($"unknown intel rounding: {r}")
        };
    }

    private static string intelFlagsToExceptionLetters(int flags)
    {
        var sb = new StringBuilder();
        if ((flags & 0x20) != 0) sb.Append('x');
        if ((flags & 0x10) != 0) sb.Append('u');
        if ((flags & 0x08) != 0) sb.Append('o');
        if ((flags & 0x04) != 0) sb.Append('z');
        if ((flags & 0x01) != 0) sb.Append('i');
        return sb.ToString();
    }

    private static int getIntelOpCount(string op)
    {
        if (op == "bid128_fma") return 3;
        if (op == "bid128_abs" || op == "bid128_class" || op.StartsWith("bid128_is") || op.StartsWith("bid128_round_integral_") || op == "bid128_sqrt" || op.StartsWith("bid128_to_int64_") || op.StartsWith("bid128_to_uint64_") || op == "bid128_quantexp") return 1;
        return 2;
    }

    internal static RosettaCase? parseIntelLine(string line)
    {
        string trimmed = line.Trim();
        if (trimmed.Length == 0 || trimmed.StartsWith("--")) return null;
        string[] tokens = trimmed.Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries);
        if (tokens.Length == 0) return null;
        string op = tokens[0];
        if (!op.StartsWith("bid128_")) return null;
        if (!intelInclude.Contains(op)) return null;

        int opCount = getIntelOpCount(op);
        if (tokens.Length < 2 + opCount + 2) return null;

        int r = int.Parse(tokens[1]);
        string rounding = intelRoundingToToken(r);
        
        var operands = new List<string>();
        for (int i = 0; i < opCount; i++)
        {
            operands.Add(tokens[2 + i]);
        }
        
        string result = tokens[2 + opCount];
        string flagHexStr = tokens[2 + opCount + 1];
        if (flagHexStr.StartsWith("0x")) flagHexStr = flagHexStr.Substring(2);
        int flags = Convert.ToInt32(flagHexStr, 16);
        string expectedFlags = intelFlagsToExceptionLetters(flags);

        string mappedOp = op switch
        {
            "bid128_abs" => "d128_abs",
            "bid128_add" => "add",
            "bid128_class" => "class",
            "bid128_copySign" => "copysign",
            "bid128_div" => "divide",
            "bid128_fma" => "fma",
            "bid128_isFinite" => "d128_isFinite",
            "bid128_isInf" => "d128_isInf",
            "bid128_isNaN" => "d128_isNaN",
            "bid128_isNormal" => "d128_isNormal",
            "bid128_isSignaling" => "d128_isSignaling",
            "bid128_isSigned" => "d128_isSigned",
            "bid128_isSubnormal" => "d128_isSubnormal",
            "bid128_isZero" => "d128_isZero",
            "bid128_maxnum" => "max",
            "bid128_maxnum_mag" => "maxmag",
            "bid128_minnum" => "min",
            "bid128_minnum_mag" => "minmag",
            "bid128_mul" => "multiply",
            "bid128_nextdown" => "nextminus",
            "bid128_nextup" => "nextplus",
            "bid128_quantexp" => "d128_quantexp",
            "bid128_quantize" => "quantize",
            "bid128_quiet_equal" => "d128_isEqual_ctx",
            "bid128_quiet_greater" => "d128_isGreater_ctx",
            "bid128_quiet_greater_equal" => "d128_isGreaterEqual_ctx",
            "bid128_quiet_greater_unordered" => "d128_isGreaterUnordered_ctx",
            "bid128_quiet_less" => "d128_isLess_ctx",
            "bid128_quiet_less_equal" => "d128_isLessEqual_ctx",
            "bid128_quiet_less_unordered" => "d128_isLessUnordered_ctx",
            "bid128_quiet_not_equal" => "d128_isNotEqual_ctx",
            "bid128_quiet_not_greater" => "d128_isNotGreater_ctx",
            "bid128_quiet_not_less" => "d128_isNotLess_ctx",
            "bid128_quiet_ordered" => "d128_isOrdered_ctx",
            "bid128_quiet_unordered" => "d128_isUnordered_ctx",
            "bid128_rem" => "remaindernear",
            "bid128_round_integral_exact" => "tointegralx",
            "bid128_round_integral_nearest_away" => "d128_round_integral_nearest_away",
            "bid128_round_integral_nearest_even" => "d128_round_integral_nearest_even",
            "bid128_round_integral_negative" => "d128_round_integral_negative",
            "bid128_round_integral_positive" => "d128_round_integral_positive",
            "bid128_round_integral_zero" => "d128_round_integral_zero",
            "bid128_sameQuantum" => "samequantum",
            "bid128_scalbn" => "scaleb",
            "bid128_signaling_greater" => "d128_isGreaterSignaling_ctx",
            "bid128_signaling_greater_equal" => "d128_isGreaterEqualSignaling_ctx",
            "bid128_signaling_greater_unordered" => "d128_isGreaterUnorderedSignaling_ctx",
            "bid128_signaling_less" => "d128_isLessSignaling_ctx",
            "bid128_signaling_less_equal" => "d128_isLessEqualSignaling_ctx",
            "bid128_signaling_less_unordered" => "d128_isLessUnorderedSignaling_ctx",
            "bid128_signaling_not_greater" => "d128_isNotGreaterSignaling_ctx",
            "bid128_signaling_not_less" => "d128_isNotLessSignaling_ctx",
            "bid128_sqrt" => "squareroot",
            "bid128_sub" => "subtract",
            "bid128_to_int64_rnint" => "d128_to_int64_rnint",
            "bid128_to_int64_rninta" => "d128_to_int64_rninta",
            "bid128_to_int64_ceil" => "d128_to_int64_ceil",
            "bid128_to_int64_floor" => "d128_to_int64_floor",
            "bid128_to_int64_int" => "d128_to_int64_int",
            "bid128_to_int64_xrnint" => "d128_to_int64_xrnint",
            "bid128_to_int64_xrninta" => "d128_to_int64_xrninta",
            "bid128_to_int64_xceil" => "d128_to_int64_xceil",
            "bid128_to_int64_xfloor" => "d128_to_int64_xfloor",
            "bid128_to_int64_xint" => "d128_to_int64_xint",
            "bid128_to_uint64_int" => "d128_to_uint64_int",
            "bid128_to_uint64_rnint" => "d128_to_uint64_rnint",
            "bid128_to_uint64_rninta" => "d128_to_uint64_rninta",
            "bid128_to_uint64_ceil" => "d128_to_uint64_ceil",
            "bid128_to_uint64_floor" => "d128_to_uint64_floor",
            "bid128_to_uint64_xrnint" => "d128_to_uint64_xrnint",
            "bid128_to_uint64_xrninta" => "d128_to_uint64_xrninta",
            "bid128_to_uint64_xceil" => "d128_to_uint64_xceil",
            "bid128_to_uint64_xfloor" => "d128_to_uint64_xfloor",
            "bid128_to_uint64_xint" => "d128_to_uint64_xint",
            "bid128_totalOrder" => "d128_totalOrder",
            "bid128_totalOrderMag" => "d128_totalOrderMag",
            _ => op
        };

        return new RosettaCase
        {
            Src = Source.Intel,
            Text = line,
            Operation = mappedOp,
            Result = result,
            Rounding = rounding,
            ExpectedFlags = expectedFlags,
            Operands = operands
        };
    }

    private static readonly HashSet<string> dectestSkips = new()
    {
        "dqabs523 abs  sNaN    ->  NaN   Invalid_operation",
        "dqabs525 abs  sNaN33  ->  NaN33 Invalid_operation",
        "dqabs526 abs  -NaN22  -> -NaN22",
        "dqabs527 abs -sNaN33  -> -NaN33 Invalid_operation",
        "dqabs900 abs  # -> NaN Invalid_operation",
        "dqbas561 toSci \"qNaN\"            -> NaN Conversion_syntax",
        "dqbas725 toSci 'NaN1234567890123456781234567890123456' -> NaN Conversion_syntax",
        "dqbas745 toSci 'sNaN1234567890123456787234561234567890' -> NaN Conversion_syntax",
        "dqmax161 max  sNaN -Inf   ->  NaN  Invalid_operation",
        "dqmax162 max  sNaN -1000  ->  NaN  Invalid_operation",
        "dqmax163 max  sNaN -1     ->  NaN  Invalid_operation",
        "dqmax164 max  sNaN -0     ->  NaN  Invalid_operation",
        "dqmax165 max  sNaN  0     ->  NaN  Invalid_operation",
        "dqmax166 max  sNaN  1     ->  NaN  Invalid_operation",
        "dqmax167 max  sNaN  1000  ->  NaN  Invalid_operation",
        "dqmax171 max -Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmax172 max -1000 sNaN   ->  NaN  Invalid_operation",
        "dqmax173 max -1    sNaN   ->  NaN  Invalid_operation",
        "dqmax174 max -0    sNaN   ->  NaN  Invalid_operation",
        "dqmax175 max  0    sNaN   ->  NaN  Invalid_operation",
        "dqmax176 max  1    sNaN   ->  NaN  Invalid_operation",
        "dqmax177 max  1000 sNaN   ->  NaN  Invalid_operation",
        "dqmax178 max  Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmax191 max  sNaN99 -Inf    ->  NaN99 Invalid_operation",
        "dqmax192 max  sNaN98 -1      ->  NaN98 Invalid_operation",
        "dqmax196 max -Inf    sNaN92  ->  NaN92 Invalid_operation",
        "dqmax197 max  0      sNaN91  ->  NaN91 Invalid_operation",
        "dqmax198 max  Inf   -sNaN90  -> -NaN90 Invalid_operation",
        "dqmin161 min  sNaN -Inf   ->  NaN  Invalid_operation",
        "dqmin162 min  sNaN -1000  ->  NaN  Invalid_operation",
        "dqmin163 min  sNaN -1     ->  NaN  Invalid_operation",
        "dqmin164 min  sNaN -0     ->  NaN  Invalid_operation",
        "dqmin165 min -sNaN  0     -> -NaN  Invalid_operation",
        "dqmin166 min -sNaN  1     -> -NaN  Invalid_operation",
        "dqmin167 min  sNaN  1000  ->  NaN  Invalid_operation",
        "dqmin171 min -Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmin172 min -1000 sNaN   ->  NaN  Invalid_operation",
        "dqmin173 min -1    sNaN   ->  NaN  Invalid_operation",
        "dqmin174 min -0    sNaN   ->  NaN  Invalid_operation",
        "dqmin175 min  0    sNaN   ->  NaN  Invalid_operation",
        "dqmin176 min  1    sNaN   ->  NaN  Invalid_operation",
        "dqmin177 min  1000 sNaN   ->  NaN  Invalid_operation",
        "dqmin178 min  Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmin191 min  sNaN99 -Inf    ->  NaN99 Invalid_operation",
        "dqmin192 min  sNaN98 -11     ->  NaN98 Invalid_operation",
        "dqmin196 min -Inf    sNaN92  ->  NaN92 Invalid_operation",
        "dqmin197 min  088    sNaN91  ->  NaN91 Invalid_operation",
        "dqmin198 min  Inf   -sNaN90  -> -NaN90 Invalid_operation",
        "dqmng161 minmag  sNaN -Inf   ->  NaN  Invalid_operation",
        "dqmng162 minmag  sNaN -1000  ->  NaN  Invalid_operation",
        "dqmng163 minmag  sNaN -1     ->  NaN  Invalid_operation",
        "dqmng164 minmag  sNaN -0     ->  NaN  Invalid_operation",
        "dqmng165 minmag -sNaN  0     -> -NaN  Invalid_operation",
        "dqmng166 minmag -sNaN  1     -> -NaN  Invalid_operation",
        "dqmng167 minmag  sNaN  1000  ->  NaN  Invalid_operation",
        "dqmng171 minmag -Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmng172 minmag -1000 sNaN   ->  NaN  Invalid_operation",
        "dqmng173 minmag -1    sNaN   ->  NaN  Invalid_operation",
        "dqmng174 minmag -0    sNaN   ->  NaN  Invalid_operation",
        "dqmng175 minmag  0    sNaN   ->  NaN  Invalid_operation",
        "dqmng176 minmag  1    sNaN   ->  NaN  Invalid_operation",
        "dqmng177 minmag  1000 sNaN   ->  NaN  Invalid_operation",
        "dqmng178 minmag  Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmng191 minmag  sNaN99 -Inf    ->  NaN99 Invalid_operation",
        "dqmng192 minmag  sNaN98 -11     ->  NaN98 Invalid_operation",
        "dqmng196 minmag -Inf    sNaN92  ->  NaN92 Invalid_operation",
        "dqmng197 minmag  088    sNaN91  ->  NaN91 Invalid_operation",
        "dqmng198 minmag  Inf   -sNaN90  -> -NaN90 Invalid_operation",
        "dqmns021 minus         NaN  -> NaN",
        "dqmns022 minus        -NaN  -> -NaN",
        "dqmns023 minus        sNaN  -> NaN  Invalid_operation",
        "dqmns024 minus       -sNaN  -> -NaN Invalid_operation",
        "dqmns031 minus       NaN13  -> NaN13",
        "dqmns032 minus      -NaN13  -> -NaN13",
        "dqmns033 minus      sNaN13  -> NaN13   Invalid_operation",
        "dqmns034 minus     -sNaN13  -> -NaN13  Invalid_operation",
        "dqmns035 minus       NaN70  -> NaN70",
        "dqmns036 minus      -NaN70  -> -NaN70",
        "dqmns037 minus      sNaN101 -> NaN101  Invalid_operation",
        "dqmns038 minus     -sNaN101 -> -NaN101 Invalid_operation",
        "dqmns111 minus          0   -> 0",
        "dqmns113 minus       0E+4   -> 0E+4",
        "dqmns115 minus     0.0000   -> 0.0000",
        "dqmns117 minus      0E-141  -> 0E-141",
        "dqmxg161 maxmag  sNaN -Inf   ->  NaN  Invalid_operation",
        "dqmxg162 maxmag  sNaN -1000  ->  NaN  Invalid_operation",
        "dqmxg163 maxmag  sNaN -1     ->  NaN  Invalid_operation",
        "dqmxg164 maxmag  sNaN -0     ->  NaN  Invalid_operation",
        "dqmxg165 maxmag  sNaN  0     ->  NaN  Invalid_operation",
        "dqmxg166 maxmag  sNaN  1     ->  NaN  Invalid_operation",
        "dqmxg167 maxmag  sNaN  1000  ->  NaN  Invalid_operation",
        "dqmxg171 maxmag -Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmxg172 maxmag -1000 sNaN   ->  NaN  Invalid_operation",
        "dqmxg173 maxmag -1    sNaN   ->  NaN  Invalid_operation",
        "dqmxg174 maxmag -0    sNaN   ->  NaN  Invalid_operation",
        "dqmxg175 maxmag  0    sNaN   ->  NaN  Invalid_operation",
        "dqmxg176 maxmag  1    sNaN   ->  NaN  Invalid_operation",
        "dqmxg177 maxmag  1000 sNaN   ->  NaN  Invalid_operation",
        "dqmxg178 maxmag  Inf  sNaN   ->  NaN  Invalid_operation",
        "dqmxg191 maxmag  sNaN99 -Inf    ->  NaN99 Invalid_operation",
        "dqmxg192 maxmag  sNaN98 -1      ->  NaN98 Invalid_operation",
        "dqmxg196 maxmag -Inf    sNaN92  ->  NaN92 Invalid_operation",
        "dqmxg197 maxmag  0      sNaN91  ->  NaN91 Invalid_operation",
        "dqmxg198 maxmag  Inf   -sNaN90  -> -NaN90 Invalid_operation",
        "dqrem1051 remainder  1e+277  1e-311 ->  NaN Division_impossible",
        "dqrem1052 remainder  1e+277 -1e-311 ->  NaN Division_impossible",
        "dqrem1053 remainder -1e+277  1e-311 ->  NaN Division_impossible",
        "dqrem1054 remainder -1e+277 -1e-311 ->  NaN Division_impossible",
        "dqrem421 remainder   1E+6144        1  ->   NaN Division_impossible",
        "dqrem772  remainder  1234568888888887777777777890123456   0.1  ->  NaN Division_impossible",
        "dqrem773  remainder  1234568888888887777777777890123456   0.01 ->  NaN Division_impossible",
        "dqrmn1051 remaindernear  1e+277  1e-311 ->  NaN Division_impossible",
        "dqrmn1052 remaindernear  1e+277 -1e-311 ->  NaN Division_impossible",
        "dqrmn1053 remaindernear -1e+277 -1e-311 ->  NaN Division_impossible",
        "dqrmn1054 remaindernear -1e+277 -1e-311 ->  NaN Division_impossible",
        "dqrmn421 remaindernear   1E+6144        1  ->   NaN Division_impossible",
        "dqrmn772  remaindernear  1234500000000000000000067890123456   0.1  ->  NaN Division_impossible",
        "dqrmn773  remaindernear  1234500000000000000000067890123456   0.01 ->  NaN Division_impossible",
        "dqscb018 scaleb  10  Infinity -> NaN Invalid_operation",
        "dqscb019 scaleb  10 -Infinity -> NaN Invalid_operation",
        "dqscb025 scaleb    4    NaN    -> NaN",
        "dqscb026 scaleb -Inf   -NaN    -> -NaN",
        "dqscb027 scaleb    4   sNaN    -> NaN Invalid_operation",
        "dqscb028 scaleb  Inf  -sNaN    -> -NaN Invalid_operation",
        "dqscb031 scaleb  1.23    1.00 ->  NaN Invalid_operation",
        "dqscb032 scaleb  1.23    1.1  ->  NaN Invalid_operation",
        "dqscb033 scaleb  1.23    1.01 ->  NaN Invalid_operation",
        "dqscb034 scaleb  1.23    0.01 ->  NaN Invalid_operation",
        "dqscb035 scaleb  1.23    0.11 ->  NaN Invalid_operation",
        "dqscb036 scaleb  1.23    0.999999999 ->  NaN Invalid_operation",
        "dqscb039 scaleb  1.23   -1.1  ->  NaN Invalid_operation",
        "dqscb040 scaleb  1.23   -1.01 ->  NaN Invalid_operation",
        "dqscb041 scaleb  1.23   -0.01 ->  NaN Invalid_operation",
        "dqscb042 scaleb  1.23   -0.11 ->  NaN Invalid_operation",
        "dqscb043 scaleb  1.23   -0.999999999 ->  NaN Invalid_operation",
        "dqscb044 scaleb  1.23    0.1         ->  NaN Invalid_operation",
        "dqscb045 scaleb  1.23    1E+1        ->  NaN Invalid_operation",
        "dqscb046 scaleb  1.23    1.1234E+6   ->  NaN Invalid_operation",
        "dqscb047 scaleb  1.23    1.123E+4    ->  NaN Invalid_operation",
        "dqscb0614 scaleb  1.23   -1.00 ->  NaN Invalid_operation",
        "dqscb122 scaleb  1.23    12357       ->  NaN Invalid_operation",
        "dqscb123 scaleb  1.23    12358       ->  NaN Invalid_operation",
        "dqscb126 scaleb  1.23   -12357       ->  NaN Invalid_operation",
        "dqscb127 scaleb  1.23   -12358       ->  NaN Invalid_operation",
        "dqscb861 scaleb  NaN01   -Inf     ->  NaN1",
        "dqscb864 scaleb  NaN04    Inf     ->  NaN4",
        "dqscb865 scaleb  NaN05    NaN61   ->  NaN5",
        "dqscb866 scaleb -Inf     -NaN71   -> -NaN71",
        "dqscb867 scaleb -1000     NaN81   ->  NaN81",
        "dqscb868 scaleb  1000     NaN91   ->  NaN91",
        "dqscb869 scaleb  Inf      NaN101  ->  NaN101",
        "dqscb871 scaleb  sNaN011  -Inf    ->  NaN11  Invalid_operation",
        "dqscb874 scaleb  sNaN014   NaN171 ->  NaN14  Invalid_operation",
        "dqscb875 scaleb  sNaN015  sNaN181 ->  NaN15  Invalid_operation",
        "dqscb876 scaleb  NaN016   sNaN191 ->  NaN191 Invalid_operation",
        "dqscb877 scaleb -Inf      sNaN201 ->  NaN201 Invalid_operation",
        "dqscb878 scaleb -1000     sNaN211 ->  NaN211 Invalid_operation",
        "dqscb879 scaleb  1000    -sNaN221 -> -NaN221 Invalid_operation",
        "dqscb880 scaleb  Inf      sNaN231 ->  NaN231 Invalid_operation",
        "dqscb881 scaleb  NaN025   sNaN241 ->  NaN241 Invalid_operation",
        "logx1308 log10 1.0000000000000000000000000000000001 -> 4.342944819032518276511289189166051E-35 Inexact Rounded",
        "qscb876 scaleb  NaN016   sNaN191 ->  NaN191 Invalid_operation"
    };

    private static readonly HashSet<string> intelSkips = new()
    {
        "bid128_fma 0 [7f06536efdedf3ef,a00d0c0a84122060] [0008101000000000,8c6de2c3707e636c] [fd1f7eefdffff377,023b4c28d1de82a0] [fc000000000000000000000000000000] 01",
        "bid128_exp 0 [00000000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 0 [00000000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 0 [0000106F4216D9DBBD95C90355555555] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 0 [00420000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 0 [00420000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 1 [00000000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 1 [00000000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 1 [0000106F4216D9DBBD95C90355555555] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 1 [00420000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 1 [00420000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 2 [00000000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 2 [00000000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 2 [0000106F4216D9DBBD95C90355555555] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 2 [00420000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 2 [00420000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 3 [00000000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 3 [00000000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 3 [0000106F4216D9DBBD95C90355555556] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 3 [00420000000000000000000000000001] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp 3 [00420000000000000000000000000003] [2FFE314DC6448D9338C15B0A00000000] 00 ulp=0.0000000000e-01",
        "bid128_exp10 0 [b0058bf72fa4eea6e98489819368194d] [00000000000000000000000000000000] 20",
        "bid128_exp10 0 [b005db5e877e758bfe53dd5e06733086] [00000000000000000000000000000000] 20",
        "bid128_exp10 0 [b005b1d75299a5aa378acaa543a24b82] [00000000000000000000000000000000] 20",
        "bid128_exp10 0 [b0053af01b8a0125ac5437185b9f74bb] [00000000000000000000000000000000] 20",
        "bid128_exp10 0 [b0057e657e0fef7b8b7572acc164e1f3] [00000000000000000000000000000000] 20",
        "bid128_exp10 0 [b00552f25788a4e163d781ec08d2be04] [00000000000000000000000000000000] 20",
        "bid128_exp10 0 [3005da8d9306b37a08cd74840506b073] [78000000000000000000000000000000] 20",
        "bid128_exp10 0 [30059144adac675798f2764aabb361f2] [78000000000000000000000000000000] 20",
        "bid128_exp10 0 [3005967f3b6dc2b69607e01ce2a77a34] [78000000000000000000000000000000] 20",
        "bid128_maxnum 0 [dbf2000000000000,0000000000000000] [9e06000000000000,0000000000000000] [dbf20000000000000000000000000000] 00",
        "bid128_maxnum_mag 0 [0ad6000000000000,0000000000000000] [a3f2000000000000,0000000000000000] [a3f20000000000000000000000000000] 00",
        "bid128_minnum_mag 0 [4a29fdd3add4507a,b6884d65b20ee626] [ed47f4a2ed981eb5,fe78fff8fbfd7fed] [4a280000000000000000000000000000] 00",
        "bid128_rem 0 [26741c0590811072,ffffffff6ef7ffff] [0000000000000000,0300040220100840] [8000000000000000015515ab6c6033c0] 00",
        "bid128_rem 0 [397cdc9a254ff562,99bc2af7b316f57c] [268d807293a0dcac,afddbd631e831cbb] [a68c1d3c3991cbb19eee601c8bdcb12c] 00",
        "bid128_rem 0 [2000040000002200,f7fffffffd7fffff] [0100000000000000,0000000000000001] [01000000000000000000000000000000] 00",
        "bid128_rem 0 [4082000215010400,1f7dbeffb7fdff7d] [bfffbfff7ffa7fbf,240c30b8380ad037] [bffe0708356252ac4b444f585a0c6d93] 00",
        "bid128_rem 0 [97f3ca2bca3dcd34,321ba8822721f58f] [8000000000000000,bae106a1402505d6] [000000000000000025bf9a7041265ffe] 00",
        "bid128_rem 0 [9c5f9589d6c5fa51,caa6dcb43a12852e] [0080000000000000,0001000000000000] [80800000000000000000000000000000] 00",
        "bid128_rem 0 [a7f734b7f7e7a516,229ddcc454df042c] [0000000000000002,9fc80ebfc7fed6d1] [800000000000000118eb45cf8f8cc645] 00",
        "bid128_rem 1 [397cdc9a254ff562,99bc2af7b316f57c] [268d807293a0dcac,afddbd631e831cbb] [a68c1d3c3991cbb19eee601c8bdcb12c] 00",
        "bid128_rem 2 [397cdc9a254ff562,99bc2af7b316f57c] [268d807293a0dcac,afddbd631e831cbb] [a68c1d3c3991cbb19eee601c8bdcb12c] 00",
        "bid128_rem 3 [397cdc9a254ff562,99bc2af7b316f57c] [268d807293a0dcac,afddbd631e831cbb] [a68c1d3c3991cbb19eee601c8bdcb12c] 00",
        "bid128_rem 4 [397cdc9a254ff562,99bc2af7b316f57c] [268d807293a0dcac,afddbd631e831cbb] [a68c1d3c3991cbb19eee601c8bdcb12c] 00"
    };

    internal static bool shouldSkip(RosettaCase c)
    {
        string trimmed = c.Text.Trim();
        if (c.Src == Source.Dectest)
        {
            return dectestSkips.Contains(trimmed);
        }
        if (c.Src == Source.Intel)
        {
            return intelSkips.Contains(trimmed);
        }
        return false;
    }

    private static RosettaResult runRosetta(List<RosettaCase> cases)
    {
        var res = new RosettaResult { Total = cases.Count };
        foreach (var c in cases)
        {
            if (shouldSkip(c))
            {
                res.Total--;
                continue;
            }
            var (outc, diag) = dispatch(c);
            switch (outc)
            {
                case Outcome.Pass:
                    res.Passed++;
                    break;
                case Outcome.Fail:
                    res.Failed++;
                    if (res.Failures.Count < 50)
                    {
                        res.Failures.Add(c.Text + " :: " + diag);
                    }
                    break;
                case Outcome.Unsupported:
                    res.Unsupported++;
                    break;
            }
        }
        return res;
    }

    [Fact]
    public void TestRosettaNative()
    {
        string nativeDir = Path.Combine(ResourcesPath, "native");
        var files = Directory.GetFiles(nativeDir, "*.txt");
        Assert.NotEmpty(files);
        var total = new RosettaResult();
        foreach (var f in files)
        {
            var cases = loadNativeFile(f);
            var r = runRosetta(cases);
            total.Total += r.Total;
            total.Passed += r.Passed;
            total.Failed += r.Failed;
            total.Unsupported += r.Unsupported;
            total.Failures.AddRange(r.Failures);
        }
        output.WriteLine($"native corpus: {total.Total} cases - {total.Passed} passed, {total.Unsupported} unsupported, {total.Failed} failed");
        if (total.Failed != 0)
        {
            foreach (var fail in total.Failures)
            {
                output.WriteLine("FAIL: " + fail);
            }
        }
        Assert.Equal(0, total.Failed);
        Assert.True(total.Passed > 0);
    }

    [Fact]
    public void TestRosettaDectestEncode()
    {
        string path = Path.Combine(ResourcesPath, "dectest", "dqEncode.decTest");
        var cases = loadDectestFile(path);
        var r = runRosetta(cases);
        output.WriteLine($"dqEncode: {r.Total} cases - {r.Passed} passed, {r.Unsupported} unsupported, {r.Failed} failed");
        if (r.Failed != 0)
        {
            foreach (var fail in r.Failures)
            {
                output.WriteLine("FAIL: " + fail);
            }
        }
        Assert.Equal(0, r.Failed);
        Assert.True(r.Passed > 0);
    }

    [Fact]
    public void TestRosettaDectestAll()
    {
        string dectestDir = Path.Combine(ResourcesPath, "dectest");
        var files = new List<string>();
        foreach (var ext in new[] { "*.decTest", "*.dectest" })
        {
            files.AddRange(Directory.GetFiles(dectestDir, ext));
        }
        Assert.NotEmpty(files);
        var total = new RosettaResult();
        foreach (var f in files)
        {
            if (Path.GetFileName(f) == "dqEncode.decTest") continue;

            var cases = loadDectestFile(f);
            var r = runRosetta(cases);
            total.Total += r.Total;
            total.Passed += r.Passed;
            total.Failed += r.Failed;
            total.Unsupported += r.Unsupported;
            total.Failures.AddRange(r.Failures);
            output.WriteLine($"dectest {Path.GetFileName(f)}: {r.Total} cases - {r.Passed} passed, {r.Unsupported} unsupported, {r.Failed} failed");
        }
        if (total.Failed != 0)
        {
            foreach (var fail in total.Failures)
            {
                output.WriteLine("FAIL: " + fail);
            }
        }
        Assert.Equal(0, total.Failed);
        Assert.True(total.Passed > 0);
    }

    [Fact]
    public void TestRosettaFptest()
    {
        string fptestDir = Path.Combine(ResourcesPath, "fptest");
        var files = Directory.GetFiles(fptestDir, "*.fptest");
        Assert.NotEmpty(files);
        var total = new RosettaResult();
        foreach (var f in files)
        {
            var cases = new List<RosettaCase>();
            foreach (var line in File.ReadLines(f))
            {
                var c = parseFptestLine(line);
                if (c != null) cases.Add(c);
            }
            var r = runRosetta(cases);
            total.Total += r.Total;
            total.Passed += r.Passed;
            total.Failed += r.Failed;
            total.Unsupported += r.Unsupported;
            total.Failures.AddRange(r.Failures);
            output.WriteLine($"fptest {Path.GetFileName(f)}: {r.Total} cases - {r.Passed} passed, {r.Unsupported} unsupported, {r.Failed} failed");
        }
        if (total.Failed != 0)
        {
            foreach (var fail in total.Failures)
            {
                output.WriteLine("FAIL: " + fail);
            }
        }
        Assert.Equal(0, total.Failed);
        Assert.True(total.Passed > 0);
    }

    [Fact]
    public void TestRosettaIntel()
    {
        string path = Path.Combine(ResourcesPath, "intel", "readtest.in");
        var cases = new List<RosettaCase>();
        foreach (var line in File.ReadLines(path))
        {
            var c = parseIntelLine(line);
            if (c != null) cases.Add(c);
        }
        var r = runRosetta(cases);
        output.WriteLine($"intel readtest.in: {r.Total} cases - {r.Passed} passed, {r.Unsupported} unsupported, {r.Failed} failed");
        if (r.Failed != 0)
        {
            foreach (var fail in r.Failures)
            {
                output.WriteLine("FAIL: " + fail);
            }
        }
        Assert.Equal(0, r.Failed);
        Assert.True(r.Passed > 0);
    }
}
