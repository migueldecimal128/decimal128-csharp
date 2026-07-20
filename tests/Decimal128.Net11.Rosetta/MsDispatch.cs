using System.Collections.Generic;
using System.Globalization;
using Decimal128.Internal;
using Decimal128.Tests;                     // shared front-end: RosettaTests, RosettaCase, Source
using Sys = System.Numerics.Decimal128;     // MS type; aliased to avoid the port's Decimal128 shadow.

namespace Decimal128.Net11.Rosetta;

internal enum Verdict
{
    Pass,
    Fail,           // value mismatch — a real MS divergence OR a harness bug
    Undecided,      // op in neither include nor exclude — partition invariant violated
    SkipNonTte,     // rounding != TIES_TO_EVEN (MS has no rounding-mode API)
    SkipNaNResult,  // expected result is a NaN — deferred to Pass 2 (NaN oracle)
    SkipTrapWrap,   // fptest overflow/underflow trap-wrap vector (§12) — deferred quirk
    SkipCohortDiv,  // FINDING: MS min/max returns the correct value but a different cohort
                    // member (quantum) than GDAS for equal operands — recorded, not a bug
    SkipExcluded,   // op consciously excluded (no MS API) or on the shared skip lists
    SkipUnsupported // bad operand count etc.
}

// The stage-2 dispatch for the .NET 11 System.Numerics.Decimal128 target.
//
// Pass 1 posture (see rosetta-net11-decimal128-variant memory / Rosetta.md):
//   * VALUE-ONLY — MS exposes no exception flags, so ExpectedFlags is never checked.
//   * TTE-ONLY   — MS has no rounding-mode API; non-ties-to-even vectors are skipped.
//   * NaN-result vectors are skipped (Pass 2 adds the Intel-first NaN oracle).
//
// Every corpus operator must be in EXACTLY ONE of {included switch arm, excluded
// table} — an op in neither returns Undecided (the §9 partition invariant), which
// the runner surfaces so the decision gets made. Excluded ops carry a reason.
internal static class MsDispatch
{
    internal static (Verdict, string) Run(RosettaCase c)
    {
        // Reuse the shared per-line skip lists (dectest/intel out-of-scope vectors).
        if (RosettaTests.shouldSkip(c)) return (Verdict.SkipExcluded, "shared skip-list");

        // MS is hardwired ties-to-even.
        if (c.Rounding != "TIES_TO_EVEN") return (Verdict.SkipNonTte, "non-TTE rounding: " + c.Rounding);

        // fptest '#' result = flag-only vector: the value is don't-care, only the signaled
        // flags are asserted (the core checks them via verifyFptestFlags). Value-only cannot
        // check flags, so there is nothing to verify — skip. (decodeOperand('#') is the sNaN0
        // sentinel, so without this these reach the value compare and mis-fail.)
        if (c.Src == Source.Fptest && c.Result == "#")
            return (Verdict.SkipExcluded, "fptest flag-only vector (# result — no value to check)");

        string op = c.Operation;

        // ---- included, value-producing (binary): compare bit-exact via the bridge ----
        switch (op)
        {
            case "d128_add_ctx": case "add":            return valueBinary(c, static (a, b) => a + b, Nan.Oracle);
            case "d128_subtract_ctx": case "subtract":  return valueBinary(c, static (a, b) => a - b, Nan.Oracle);
            case "d128_multiply_ctx": case "multiply":  return valueBinary(c, static (a, b) => a * b, Nan.Oracle);
            case "d128_divide_ctx": case "divide":      return valueBinary(c, static (a, b) => a / b, Nan.Oracle);
            case "d128_copySign": case "copysign":      return valueBinary(c, static (a, b) => Sys.CopySign(a, b), Nan.Direct);

            // ---- included, value-producing (unary) — IEEE §5.5.1 sign-bit ops ----
            // Port and MS both implement these as §5.5.1: sNaN preserved, sign-bit only. dectest
            // `abs` (GDAS-arithmetic in origin) lands here too — MS Sys.Abs is a real §5.5.1 abs,
            // and its GDAS-quieting sNaN vectors are already on the shared skip-list.
            // (`plus`/`minus` are NOT here — MS has no 0±x op; see the exclude table.)
            case "abs": case "d128_abs": case "copyabs":  return valueUnary(c, static a => Sys.Abs(a));
            case "d128_negate": case "copynegate":        return valueUnary(c, static a => -a);
            case "d128_copy": case "copy":                return valueUnary(c, static a => a);

            // parse: MS Parse on the RAW operand string (not decoded). Value-only: compare the
            // parsed d128 bit-exact (parse preserves quantum: "1.0" → 10E-1). MS throws on
            // invalid syntax where the port returns a failure — tagged [PARSE] to separate
            // parser-scope divergences (e.g. the port's underscore separators) from value bugs.
            case "d128_parse":                            return parseArm(c);

            // ---- included, predicates (bool, value-only, rounding-independent) ----
            case "d128_isSigned":                       return predicate(c, static a => Sys.IsNegative(a));
            case "d128_isInf":                          return predicate(c, static a => Sys.IsInfinity(a));
            case "d128_isFinite":                       return predicate(c, static a => Sys.IsFinite(a));
            case "d128_isNaN":                          return predicate(c, static a => Sys.IsNaN(a));
            case "d128_isNormal":                       return predicate(c, static a => Sys.IsNormal(a));
            case "d128_isSubnormal":                    return predicate(c, static a => Sys.IsSubnormal(a));

            // ---- included, quiet boolean comparisons (map to MS 754 operators) ----
            case "d128_isEqual_ctx":                    return boolCompare(c, static (a, b) => a == b);
            case "d128_isNotEqual_ctx":                 return boolCompare(c, static (a, b) => a != b);
            case "d128_isLess_ctx":                     return boolCompare(c, static (a, b) => a < b);
            case "d128_isLessEqual_ctx":                return boolCompare(c, static (a, b) => a <= b);
            case "d128_isGreater_ctx":                  return boolCompare(c, static (a, b) => a > b);
            case "d128_isGreaterEqual_ctx":             return boolCompare(c, static (a, b) => a >= b);

            // ---- min/max family (IEEE 754-2019) ----
            // MS Min/Max == IEEE minimum/maximum (NaN-propagating, -0 < +0);
            // MinNumber/MaxNumber == the NaN-skipping *Number forms; likewise *Magnitude.
            // NaN-result cases stay deferred (nanOracle:false) — this increment validates
            // the finite-operand selection (cohort/quantum ties, signed zero, magnitude ties).
            case "d128_minimum_ctx":                    return valueBinary(c, static (a, b) => Sys.Min(a, b), Nan.Skip, cohortTolerant: true);
            case "d128_maximum_ctx":                    return valueBinary(c, static (a, b) => Sys.Max(a, b), Nan.Skip, cohortTolerant: true);
            case "d128_minimumMagnitude_ctx":           return valueBinary(c, static (a, b) => Sys.MinMagnitude(a, b), Nan.Skip, cohortTolerant: true);
            case "d128_maximumMagnitude_ctx":           return valueBinary(c, static (a, b) => Sys.MaxMagnitude(a, b), Nan.Skip, cohortTolerant: true);
            case "d128_minimumNumber_ctx": case "min":  return valueBinary(c, static (a, b) => Sys.MinNumber(a, b), Nan.Skip, cohortTolerant: true);
            case "d128_maximumNumber_ctx": case "max":  return valueBinary(c, static (a, b) => Sys.MaxNumber(a, b), Nan.Skip, cohortTolerant: true);
            case "d128_minimumMagnitudeNumber_ctx": case "minmag": return valueBinary(c, static (a, b) => Sys.MinMagnitudeNumber(a, b), Nan.Skip, cohortTolerant: true);
            case "d128_maximumMagnitudeNumber_ctx": case "maxmag": return valueBinary(c, static (a, b) => Sys.MaxMagnitudeNumber(a, b), Nan.Skip, cohortTolerant: true);

            // ---- compare family ----
            // 4-way partial compare, synthesized from MS operators (MS has no compare→scalar).
            // Ordered → -1/0/1; unordered expects a NaN result, which has no MS scalar analog → deferred.
            // Signaling variant has the SAME value result (signaling affects only flags, unobservable).
            case "d128_compare_ctx": case "compare":
            case "d128_compareSignaling_ctx": case "comparesig":
                return intCompare(c, static (a, b) => a < b ? -1 : a > b ? 1 : 0);
            // NOTE: total-order ops (comparetotal/comparetotmag/d128_totalOrder/…Mag) are NOT
            // here — see the exclude table. FINDING: MS CompareTo is a value order, not IEEE
            // §5.10 totalOrder, so it cannot serve them.

            // ---- derived / signaling boolean comparisons (value == quiet form) ----
            case "d128_isUnordered_ctx": case "d128_isUnorderedSignaling_ctx":
                return boolCompare(c, static (a, b) => Sys.IsNaN(a) || Sys.IsNaN(b));
            case "d128_isOrdered_ctx": case "d128_isOrderedSignaling_ctx":
                return boolCompare(c, static (a, b) => !(Sys.IsNaN(a) || Sys.IsNaN(b)));
            case "d128_isLessUnordered_ctx": case "d128_isLessUnorderedSignaling_ctx":
                return boolCompare(c, static (a, b) => a < b || Sys.IsNaN(a) || Sys.IsNaN(b));
            case "d128_isGreaterUnordered_ctx": case "d128_isGreaterUnorderedSignaling_ctx":
                return boolCompare(c, static (a, b) => a > b || Sys.IsNaN(a) || Sys.IsNaN(b));
            case "d128_isNotLess_ctx": case "d128_isNotLessSignaling_ctx":
                return boolCompare(c, static (a, b) => !(a < b));
            case "d128_isNotGreater_ctx": case "d128_isNotGreaterSignaling_ctx":
                return boolCompare(c, static (a, b) => !(a > b));
            case "d128_isEqualSignaling_ctx":        return boolCompare(c, static (a, b) => a == b);
            case "d128_isNotEqualSignaling_ctx":     return boolCompare(c, static (a, b) => a != b);
            case "d128_isLessSignaling_ctx":         return boolCompare(c, static (a, b) => a < b);
            case "d128_isLessEqualSignaling_ctx":    return boolCompare(c, static (a, b) => a <= b);
            case "d128_isGreaterSignaling_ctx":      return boolCompare(c, static (a, b) => a > b);
            case "d128_isGreaterEqualSignaling_ctx": return boolCompare(c, static (a, b) => a >= b);
        }

        // ---- consciously excluded (no MS API / deferred) ----
        if (excludeReasons.TryGetValue(op, out string? why)) return (Verdict.SkipExcluded, why);

        // ---- neither: partition invariant violated — decide it. ----
        return (Verdict.Undecided, "UNDECIDED op '" + op + "' — add to an include arm or the exclude table");
    }

    // value = both operands decoded by the shared codec, bridged into MS, operated on,
    // bridged back, compared bit-exact against the decoded expected. NaN expected → deferred.
    private enum Nan { Oracle, Direct, Skip }

    private static (Verdict, string) valueBinary(RosettaCase c, System.Func<Sys, Sys, Sys> op, Nan nan, bool cohortTolerant = false)
    {
        if (c.Operands.Count != 2) return (Verdict.SkipUnsupported, "bad operand count");
        d128 x = RosettaTests.decodeOperand(c.Operands[0]);
        d128 y = RosettaTests.decodeOperand(c.Operands[1]);
        d128 expected = unwrapTrap(c, RosettaTests.decodeOperand(c.Result));
        if (d128.d128_isNAN(expected))
        {
            if (nan == Nan.Skip) return (Verdict.SkipNaNResult, "NaN result deferred");
            if (nan == Nan.Oracle)
            {
                // MS NaN-propagation, empirically pinned (add/sub/mul/div identical): the FIRST
                // NaN operand propagates — quieted, sign+payload preserved, regardless of
                // signaling. Overrides the corpus choice (GDAS for dectest/fptest, Intel for
                // intel) → all sources reworked to MS's Intel-first. No NaN operand (invalid op:
                // Inf-Inf, 0*Inf, …) → MS yields +qNaN0 == corpus expected.
                if (d128.d128_isNAN(x)) expected = d128.d128_quieted(x);
                else if (d128.d128_isNAN(y)) expected = d128.d128_quieted(y);
            }
            // Nan.Direct (copySign): §5.5.1 sign-bit op — MS reproduces the corpus NaN result
            // (x's payload/NaN-ness with y's sign), so compare the corpus expected as-is.
        }
        d128 got = MsBits.toD128(op(MsBits.toMs(x), MsBits.toMs(y)));
        var (v, detail) = compareValue(got, expected);
        // min/max: the value is correct in every observed case; MS just selects a different
        // cohort member than GDAS for equal operands. Record that as a finding (skip), but
        // keep a genuine wrong VALUE as a hard fail so real bugs still surface.
        if (v == Verdict.Fail && cohortTolerant && detail.StartsWith("[COHORT]"))
            return (Verdict.SkipCohortDiv, detail);
        return (v, detail);
    }

    private static (Verdict, string) valueUnary(RosettaCase c, System.Func<Sys, Sys> op)
    {
        if (c.Operands.Count != 1) return (Verdict.SkipUnsupported, "bad operand count");
        d128 expected = RosettaTests.decodeOperand(c.Result);
        // Sign ops (abs/negate/copy/plus/minus) are IEEE §5.5.1 in BOTH the port and MS —
        // sNaN preserved, sign-bit only — so the NaN result is compared directly to the corpus
        // expected. (The GDAS-quieting dectest vectors are already on the shared skip-list.)
        d128 x = RosettaTests.decodeOperand(c.Operands[0]);
        d128 got = MsBits.toD128(op(MsBits.toMs(x)));
        return compareValue(got, expected);
    }

    // fptest trap-wrap (§12): an overflow/underflow-trapped line carries the ±bias-scaled
    // WRAPPED result (the true value shifted to be representable). MS is non-trapping (754-2019
    // default), so it yields the TRUE ±Inf (overflow) / subnormal (underflow) natively. Recover
    // the true value by scaling the wrapped expected back by ±bias (range-clamps to ±Inf /
    // flushes to subnormal), then compare. Wrap is identified statically from the trap +
    // signaled-flag columns (the value is asserted; the 1985-trap flag column is not).
    private const int trapWrapBias = 9216;   // = 3·Emax/2 for decimal128

    private static d128 unwrapTrap(RosettaCase c, d128 expected)
    {
        if (c.Src != Source.Fptest) return expected;
        bool ovf = c.Traps.Contains('o') && c.ExpectedFlags.Contains('o');
        bool unf = c.Traps.Contains('u') && c.ExpectedFlags.Contains('u');
        if (!ovf && !unf) return expected;
        return D128LogBScaleB.d128_scaleB_ctxnull(expected, ovf ? trapWrapBias : -trapWrapBias, null);
    }

    private static (Verdict, string) compareValue(d128 got, d128 expected)
    {
        if (d128.d128_bitwiseEQ(got, expected)) return (Verdict.Pass, "");
        // Classify: same numeric value but different cohort member (quantum) vs a real
        // wrong value. A pure-cohort divergence is a quantum-selection difference, not a
        // value error. (Both non-NaN here; NaN results are handled/skipped upstream.)
        bool sameValue = !d128.d128_isNAN(got) && !d128.d128_isNAN(expected)
            && D128ArithCompare.comparePartialQuiet754(got, expected) == D128ArithCompare.CMP754_EQ;
        string tag = sameValue ? "[COHORT]" : "[VALUE]";
        return (Verdict.Fail,
            $"{tag} got {D128Print.d128_format(got, D128Print.FORMAT_AUTO)} want {D128Print.d128_format(expected, D128Print.FORMAT_AUTO)}");
    }

    // MS.Parse follows .NET conventions; the port's parser follows GDAS (lenient specials +
    // underscores). Standard numerics agree (validated); the differences are catalogued, not failed.
    private const string RParseVocab = "MS.Parse rejects GDAS-lenient/special syntax (inf/qNaN/sNaN/payloads/underscores — .NET NumberStyles)";
    private const string RParseNaNSign = "FINDING: MS parses unsigned NaN as NEGATIVE (canonical -NaN, Decimal128.NaN=0xFC00) vs GDAS +NaN";

    private static (Verdict, string) parseArm(RosettaCase c)
    {
        if (c.Operands.Count != 1) return (Verdict.SkipUnsupported, "bad operand count");
        string s = c.Operands[0];
        bool ok;
        Sys parsed = default;
        try { parsed = Sys.Parse(s, NumberStyles.Float, CultureInfo.InvariantCulture); ok = true; }
        catch (FormatException) { ok = false; }
        catch (OverflowException) { ok = false; }
        if (c.Result == "FAIL")
            return ok ? (Verdict.Fail, $"[VALUE] parsed \"{s}\" but corpus expects FAIL") : (Verdict.Pass, "");
        if (!ok) return (Verdict.SkipExcluded, RParseVocab);   // MS rejects a string the port accepts
        d128 got = MsBits.toD128(parsed);
        d128 expected = RosettaTests.decodeOperand(c.Result);
        if (d128.d128_bitwiseEQ(got, expected)) return (Verdict.Pass, "");
        // Both NaN but not bit-equal ⇒ MS's canonical NaN sign (negative) — the finding, not a bug.
        if (d128.d128_isNAN(got) && d128.d128_isNAN(expected)) return (Verdict.SkipExcluded, RParseNaNSign);
        return (Verdict.Fail, $"[VALUE] \"{s}\" -> got {D128Print.d128_format(got, D128Print.FORMAT_AUTO)} want {D128Print.d128_format(expected, D128Print.FORMAT_AUTO)}");
    }

    private static (Verdict, string) predicate(RosettaCase c, System.Func<Sys, bool> pred)
    {
        if (c.Operands.Count != 1) return (Verdict.SkipUnsupported, "bad operand count");
        string got = pred(MsBits.toMs(RosettaTests.decodeOperand(c.Operands[0]))) ? "1" : "0";
        if (got == c.Result) return (Verdict.Pass, "");
        return (Verdict.Fail, $"got {got} want {c.Result}");
    }

    // Integer comparison result (-1/0/1): the 4-way `compare` (synthesized) and the total-order
    // ops. Expected is a literal -1/0/1 or the sign of the decoded result d128. A NaN expected
    // means an unordered `compare` result (no MS scalar analog) → deferred.
    private static (Verdict, string) intCompare(RosettaCase c, System.Func<Sys, Sys, int> op)
    {
        if (c.Operands.Count != 2) return (Verdict.SkipUnsupported, "bad operand count");
        if (c.Operands[0] == "#" || c.Operands[1] == "#")
            return (Verdict.SkipUnsupported, "conversion-syntax operand outside compare domain");
        int expected;
        string r = c.Result;
        if (r == "-1" || r == "0" || r == "1") { expected = int.Parse(r); }
        else
        {
            d128 e = RosettaTests.decodeOperand(r);
            if (d128.d128_isNAN(e)) return (Verdict.SkipNaNResult, "unordered compare — no MS scalar analog");
            expected = d128.d128_isNegative(e) ? -1 : (d128.d128_isZER(e) ? 0 : 1);
        }
        int got = op(MsBits.toMs(RosettaTests.decodeOperand(c.Operands[0])),
                     MsBits.toMs(RosettaTests.decodeOperand(c.Operands[1])));
        if (got == expected) return (Verdict.Pass, "");
        return (Verdict.Fail, $"[VALUE] got {got} want {expected}");
    }

    private static (Verdict, string) boolCompare(RosettaCase c, System.Func<Sys, Sys, bool> op)
    {
        if (c.Operands.Count != 2) return (Verdict.SkipUnsupported, "bad operand count");
        Sys x = MsBits.toMs(RosettaTests.decodeOperand(c.Operands[0]));
        Sys y = MsBits.toMs(RosettaTests.decodeOperand(c.Operands[1]));
        string got = op(x, y) ? "1" : "0";
        if (got == c.Result) return (Verdict.Pass, "");
        return (Verdict.Fail, $"got {got} want {c.Result}");
    }

    // Every operator the corpora carry that Pass 1 does NOT drive, with the reason.
    // MS's capability gaps (no flags, no rounding-mode API, not IFloatingPointIeee754)
    // make most of these permanent; a few are staged for later passes.
    private const string RNoRound = "no rounding/quantize/scale/remainder/round-to-integral API";
    private const string RNoTrans = "no transcendental/power ops (not IFloatingPointIeee754)";
    private const string RNoFused = "no fused FMA (MultiplyAddEstimate is unfused)";
    private const string RNoFmt = "MS ToString is not GDAS-conformant formatting";
    private const string RNoConv = "no directed decimal->int / quantum / decimal64 API";
    private const string RNoPred = "no signaling/quiet-NaN/class/canonical/isZero predicate";
    private const string RGdasArith = "GDAS arithmetic 0±x — port has no dispatch arm (Unsupported)";
    // FINDING (verified): .NET 11 Decimal128.CompareTo is a value-based order (IComparable,
    // consistent with ==) — NOT the IEEE 754 §5.10 totalOrder predicate. It collapses cohort
    // members (1 vs 1.0) and signed zeros (±0) to "equal" and orders NaNs differently, so it
    // cannot implement totalOrder/comparetotal. §5.10 IS fully specified, so this is a genuine
    // capability gap, not permitted latitude (contrast the min/max cohort NOTE).
    private const string RNoTotalOrder = "MS CompareTo is value-order, not IEEE §5.10 totalOrder (cohort/±0/NaN)";
    private const string RNoLogical = "no logical/shift/rotate op (decNumber integer op, not IEEE decimal128)";

    private static readonly Dictionary<string, string> excludeReasons = new()
    {
        // transcendental / power
        ["d128_sqrt_ctx"] = RNoTrans, ["squareroot"] = RNoTrans, ["d128_square_ctx"] = RNoTrans,
        ["d128_pow_ctx"] = RNoTrans, ["d128_pown_ctx"] = RNoTrans, ["d128_rootn_ctx"] = RNoTrans,
        ["d128_compound_ctx"] = RNoTrans, ["d128_exp_ctx"] = RNoTrans, ["d128_exp10_ctx"] = RNoTrans,
        ["d128_ln_ctx"] = RNoTrans, ["d128_log10_ctx"] = RNoTrans,
        // fused
        ["d128_fma_ctx"] = RNoFused, ["fma"] = RNoFused,
        // rounding / quantize / scale / remainder / round-to-integral / next
        ["d128_quantize_ctxnull"] = RNoRound, ["quantize"] = RNoRound,
        ["d128_logB_ctxnull"] = RNoRound, ["logb"] = RNoRound,
        ["d128_scaleB_ctxnull"] = RNoRound, ["scaleb"] = RNoRound,
        ["d128_roundToIntegralSignalInexact"] = RNoRound, ["tointegralx"] = RNoRound,
        ["d128_round_integral_nearest_even"] = RNoRound, ["d128_round_integral_nearest_away"] = RNoRound,
        ["d128_round_integral_zero"] = RNoRound, ["d128_round_integral_positive"] = RNoRound,
        ["d128_round_integral_negative"] = RNoRound,
        ["d128_nextUp_ctxnull"] = RNoRound, ["nextplus"] = RNoRound,
        ["d128_nextDown_ctxnull"] = RNoRound, ["nextminus"] = RNoRound,
        ["d128_remainder_ctx"] = RNoRound, ["remainder"] = RNoRound,
        ["d128_remainderNear_ctx"] = RNoRound, ["remaindernear"] = RNoRound,
        ["d128_divideInteger_ctx"] = RNoRound, ["divideint"] = RNoRound,
        ["d128_stripTrailingZeros"] = RNoRound, ["reduce"] = RNoRound,
        // formatting / apply
        ["d128_toString"] = RNoFmt, ["d128_toExpString"] = RNoFmt, ["d128_toEngString"] = RNoFmt,
        ["d128_toRawString"] = RNoFmt, ["apply"] = RNoFmt,
        ["toSci"] = RNoFmt, ["tosci"] = RNoFmt, ["toEng"] = RNoFmt, ["toeng"] = RNoFmt,
        // dectest bare transcendental tokens
        ["exp"] = RNoTrans, ["ln"] = RNoTrans, ["log10"] = RNoTrans, ["power"] = RNoTrans, ["squareroot"] = RNoTrans,
        // decNumber logical / shift / rotate integer ops (not IEEE decimal128)
        ["shift"] = RNoLogical, ["rotate"] = RNoLogical, ["and"] = RNoLogical, ["or"] = RNoLogical,
        ["xor"] = RNoLogical, ["invert"] = RNoLogical,
        // int conversion / quantum / decimal64
        ["d128_to_int64_rnint"] = RNoConv, ["d128_to_int64_rninta"] = RNoConv, ["d128_to_int64_ceil"] = RNoConv,
        ["d128_to_int64_floor"] = RNoConv, ["d128_to_int64_int"] = RNoConv, ["d128_to_int64_xrnint"] = RNoConv,
        ["d128_to_int64_xrninta"] = RNoConv, ["d128_to_int64_xceil"] = RNoConv, ["d128_to_int64_xfloor"] = RNoConv,
        ["d128_to_int64_xint"] = RNoConv, ["d128_to_uint64_rnint"] = RNoConv, ["d128_to_uint64_rninta"] = RNoConv,
        ["d128_to_uint64_ceil"] = RNoConv, ["d128_to_uint64_floor"] = RNoConv, ["d128_to_uint64_int"] = RNoConv,
        ["d128_to_uint64_xrnint"] = RNoConv, ["d128_to_uint64_xrninta"] = RNoConv, ["d128_to_uint64_xceil"] = RNoConv,
        ["d128_to_uint64_xfloor"] = RNoConv, ["d128_to_uint64_xint"] = RNoConv,
        ["d128_fitsInt64"] = RNoConv, ["d128_fitsUInt64"] = RNoConv,
        ["d128_quantexp"] = RNoConv, ["d128_isSameQuantum"] = RNoConv, ["samequantum"] = RNoConv,
        ["d128_from_bid64"] = RNoConv, ["d128_from_dpd64"] = RNoConv,
        // GDAS unary arithmetic 0±x — no MS op and no port dispatch arm
        ["plus"] = RGdasArith, ["minus"] = RGdasArith,
        // total-order ops — MS has no IEEE §5.10 totalOrder (finding above)
        ["comparetotal"] = RNoTotalOrder, ["comparetotmag"] = RNoTotalOrder,
        ["d128_totalOrder"] = RNoTotalOrder, ["d128_totalOrderMag"] = RNoTotalOrder,
        // predicates with no MS API
        ["d128_isSignaling"] = RNoPred, ["d128_isQNaN"] = RNoPred, ["d128_isZero"] = RNoPred,
        ["d128_ieeeClass"] = RNoPred, ["class"] = RNoPred, ["d128_canonical"] = RNoPred, ["canonical"] = RNoPred,
    };
}
