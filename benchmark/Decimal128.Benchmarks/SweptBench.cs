// Cross-port SWEPT microbenchmark: the native decimal128 C# port averaged over a
// 4096-input operand distribution per op/band (bare `thru`), the headline
// methodology (www swept cross-port work order). Complements the fixed-operand
// best-case rows in D128VsSystemDecimal.
//
// Operands come from the shared string corpus decimal128-resources/swept/<profile>/
// (mounted at resources/, resolved from [CallerFilePath]), parsed ONCE in
// [GlobalSetup] with Decimal128.Parse — the SAME strings every port sweeps, so the
// numbers run over byte-identical operands (and identical to what the C bench
// sweeps). A band is a relation between the two operands: SQ/NQ/OQ/FQ (and P-fin's
// MIX) feed add AND sub, CP/WP/XP feed mul, CD/WD/XD/ET/PT feed div. Ops call the
// flag-free `_tte` rung (Add/Sub/Mul/Quo) — the same surface the fixed bench times.
//
// Each corpus band is exactly 4096 pairs (a power of two), so a loop-carried
// counter masked by 0xFFF selects the operand slot: this sweeps the whole
// distribution across BenchmarkDotNet's invocations AND defeats LICM/DCE (the JIT
// cannot hoist the pure struct op, and each method returns its result). BDN
// reports ns per single op directly — no divide-by-count needed.
//
// The magnitude profile (BenchmarkMatrix.md §2.1) is chosen by the SWEPT_PROFILE
// env var — P-gen (default, all 12 bands), P-fin (financial 64-bit: MIX + CP/WP +
// CD/WD/ET/PT), or P-max (wide-path stress: SQ/OQ/FQ + XP + XD). Each per-band
// method carries the profiles it belongs to as [BenchmarkCategory]; Program.cs
// filters the run to the active profile (AnyCategoriesFilter) and [GlobalSetup]
// loads only that profile's bands (from the same env var, inherited by BDN's
// benchmark child process). Bands whose names collide across profiles (SQ/OQ/FQ/
// XP/XD in both P-gen and P-max) reuse one method — only one profile runs per
// launch, so the fields hold the active profile's operands.
//
// Build & run:  dotnet run -c Release -- swept          (P-gen)
//               SWEPT_PROFILE=P-fin dotnet run -c Release -- swept

using System.IO;
using System.Globalization;
using System.Runtime.CompilerServices;
using BenchmarkDotNet.Attributes;
using BenchmarkDotNet.Jobs;
using BenchmarkDotNet.Engines;
using D = Decimal128.Decimal128;
#if NET11_0_OR_GREATER
using Sys = System.Numerics.Decimal128;   // .NET 11 conformant IEEE 754-2019 decimal128 peer
#endif

// 15 measurement iterations so the reported statistic is a 15-sample MEDIAN (read by
// emit_csharp.py), matching the manual harnesses' odd 15-rep median — the cross-port
// estimator (robust to the one-sided right tail; a true single order statistic).
#if NET11_0_OR_GREATER
// Under net11 the run config (job + InProcess toolchain) is supplied by the net11
// runner's `swept` branch: BenchmarkDotNet 0.15.8 does not recognize the net11.0
// runtime moniker, so its default out-of-process CsProj toolchain throws — see the
// net11 Program. The 15-iteration median settings are applied there.
public class SweptBench
#else
[SimpleJob(RunStrategy.Throughput, warmupCount: 4, iterationCount: 15, launchCount: 1)]
public class SweptBench
#endif
{
    const int MASK = 0xFFF; // 4096 pairs per band ⇒ mask cycles 0..4095
    int tick;

    // Per-op optimization barrier — matches rust `black_box` / swift `opaque()`: route one
    // operand through a non-inlined identity so the JIT can't fold/LICM and consecutive
    // independent ops can't free-pipeline (which made the branch-free CP fast path and the
    // ET exact-early-out read below the add). Small fixed per-op tax like swift's opaque(),
    // negligible on the heavy bands; the point is cross-port comparability.
    [MethodImpl(MethodImplOptions.NoInlining)] static D Opaque(D x) => x;
    [MethodImpl(MethodImplOptions.NoInlining)] static decimal Opaque(decimal x) => x;
#if NET11_0_OR_GREATER
    [MethodImpl(MethodImplOptions.NoInlining)] static Sys Opaque(Sys x) => x;
#endif

    // Active magnitude profile — read from SWEPT_PROFILE in the benchmark process
    // (BDN's child inherits the parent environment), default P-gen.
    internal static string Profile =>
        System.Environment.GetEnvironmentVariable("SWEPT_PROFILE") is { Length: > 0 } p ? p : "P-gen";

    // The band set feasible under each magnitude profile (BenchmarkMatrix.md §2.1;
    // see decimal128-resources/swept/README.md). P-gen = all 12; P-fin folds add/sub
    // into the single realistic MIX stream and drops the >19-digit XP/XD; P-max keeps
    // only the wide-path bands.
    internal static string[] ProfileBands(string profile) => profile switch
    {
        "P-gen" => new[] { "SQ", "NQ", "MQ", "OQ", "FQ", "CP", "WP", "XP", "CD", "WD", "XD", "ET", "PT" },
        "P-fin" => new[] { "MIX", "CP", "WP", "CD", "WD", "ET", "PT" },
        "P-max" => new[] { "SQ", "OQ", "FQ", "XP", "XD" },
        // FMA is regime-based (3-operand self+lhs*rhs): FN (near ⇒ Barrett), FF (far ⇒ fits-128).
        "FMA" => new[] { "FN", "FF" },
        _ => throw new System.ArgumentException($"unknown SWEPT_PROFILE '{profile}' (expect P-gen|P-fin|P-max|FMA)"),
    };

    D[] sqX = default!, sqY = default!, nqX = default!, nqY = default!;
    D[] mqX = default!, mqY = default!;
    D[] oqX = default!, oqY = default!, fqX = default!, fqY = default!;
    D[] mixX = default!, mixY = default!;
    D[] cpX = default!, cpY = default!, wpX = default!, wpY = default!, xpX = default!, xpY = default!;
    D[] cdX = default!, cdY = default!, wdX = default!, wdY = default!, xdX = default!, xdY = default!;
    D[] etX = default!, etY = default!, ptX = default!, ptY = default!;
    D[] fnS = default!, fnL = default!, fnR = default!, ffS = default!, ffL = default!, ffR = default!;

    // System.Decimal peer (csharp's idiom baseline; 96-bit/28-digit, ~7.9e28 ceiling ⇒
    // representable only on the P-fin compact bands; wide products/magnitudes throw).
    decimal[] sdMixX = default!, sdMixY = default!;
    decimal[] sdCdX = default!, sdCdY = default!, sdWdX = default!, sdWdY = default!;
    decimal[] sdEtX = default!, sdEtY = default!, sdPtX = default!, sdPtY = default!;
    // P-gen compact add/sub bands (SQ/NQ/MQ) — fit the 28-digit ceiling (the compact regime).
    decimal[] sdSqX = default!, sdSqY = default!, sdNqX = default!, sdNqY = default!, sdMqX = default!, sdMqY = default!;

#if NET11_0_OR_GREATER
    // System.Numerics.Decimal128 peer (.NET 11) — CONFORMANT 34-digit, so it parallels the
    // d128 arm across EVERY band (no representability gaps like System.Decimal). Same corpus,
    // parsed with Sys.Parse; timed with the built-in + - * / operators.
    Sys[] sySqX = default!, sySqY = default!, syNqX = default!, syNqY = default!, syMqX = default!, syMqY = default!;
    Sys[] syOqX = default!, syOqY = default!, syFqX = default!, syFqY = default!, syMixX = default!, syMixY = default!;
    Sys[] syCpX = default!, syCpY = default!, syWpX = default!, syWpY = default!, syXpX = default!, syXpY = default!;
    Sys[] syCdX = default!, syCdY = default!, syWdX = default!, syWdY = default!, syXdX = default!, syXdY = default!;
    Sys[] syEtX = default!, syEtY = default!, syPtX = default!, syPtY = default!;
#endif

    static string ResourcesDir([CallerFilePath] string thisFile = "")
        => Path.GetFullPath(Path.Combine(Path.GetDirectoryName(thisFile)!, "..", "..", "resources"));

    // Load one band into parallel operand arrays (outside the timed method). Comment
    // (`#`) and blank lines are skipped; each data line is two space-separated
    // canonical decimal strings. Asserts exactly 4096 pairs so the 0xFFF mask holds.
    static (D[] x, D[] y) LoadBand(string profile, string band)
    {
        string path = Path.Combine(ResourcesDir(), "swept", profile, band + ".txt");
        var xs = new System.Collections.Generic.List<D>(4096);
        var ys = new System.Collections.Generic.List<D>(4096);
        foreach (var raw in File.ReadLines(path))
        {
            var line = raw.Trim();
            if (line.Length == 0 || line[0] == '#') continue;
            int sp = line.IndexOf(' ');
            xs.Add(D.Parse(line.Substring(0, sp)));
            ys.Add(D.Parse(line.Substring(sp + 1)));
        }
        if (xs.Count != MASK + 1)
            throw new System.InvalidOperationException($"{band}: expected {MASK + 1} pairs, got {xs.Count}");
        return (xs.ToArray(), ys.ToArray());
    }

    // Load one FMA band file (3 space-separated canonical strings per line: self
    // lhs rhs) into three parallel arrays for self + lhs*rhs.
    static (D[] s, D[] l, D[] r) LoadBand3(string profile, string band)
    {
        string path = Path.Combine(ResourcesDir(), "swept", profile, band + ".txt");
        var ss = new System.Collections.Generic.List<D>(4096);
        var ls = new System.Collections.Generic.List<D>(4096);
        var rs = new System.Collections.Generic.List<D>(4096);
        foreach (var raw in File.ReadLines(path))
        {
            var line = raw.Trim();
            if (line.Length == 0 || line[0] == '#') continue;
            var f = line.Split(' ');
            ss.Add(D.Parse(f[0])); ls.Add(D.Parse(f[1])); rs.Add(D.Parse(f[2]));
        }
        if (ss.Count != MASK + 1)
            throw new System.InvalidOperationException($"{band}: expected {MASK + 1} triples, got {ss.Count}");
        return (ss.ToArray(), ls.ToArray(), rs.ToArray());
    }

    // Load one band into System.Decimal arrays (P-fin only; operands use E-notation
    // ⇒ NumberStyles.Float). Every P-fin band's operands and results fit the 28-digit
    // ceiling except mul WP (product overflows), which has no System.Decimal method.
    static (decimal[] x, decimal[] y) LoadBandDec(string profile, string band)
    {
        string path = Path.Combine(ResourcesDir(), "swept", profile, band + ".txt");
        var xs = new System.Collections.Generic.List<decimal>(4096);
        var ys = new System.Collections.Generic.List<decimal>(4096);
        foreach (var raw in File.ReadLines(path))
        {
            var line = raw.Trim();
            if (line.Length == 0 || line[0] == '#') continue;
            int sp = line.IndexOf(' ');
            xs.Add(decimal.Parse(line.Substring(0, sp), NumberStyles.Float, CultureInfo.InvariantCulture));
            ys.Add(decimal.Parse(line.Substring(sp + 1), NumberStyles.Float, CultureInfo.InvariantCulture));
        }
        return (xs.ToArray(), ys.ToArray());
    }

#if NET11_0_OR_GREATER
    // Load one band into System.Numerics.Decimal128 arrays. Conformant 34-digit ⇒ every
    // band's operands are representable; parse the SAME corpus strings (E-notation ⇒ the
    // IParsable Parse accepts it) so the peer sweeps byte-identical operands to d128.
    static (Sys[] x, Sys[] y) LoadBandSys(string profile, string band)
    {
        string path = Path.Combine(ResourcesDir(), "swept", profile, band + ".txt");
        var xs = new System.Collections.Generic.List<Sys>(4096);
        var ys = new System.Collections.Generic.List<Sys>(4096);
        foreach (var raw in File.ReadLines(path))
        {
            var line = raw.Trim();
            if (line.Length == 0 || line[0] == '#') continue;
            int sp = line.IndexOf(' ');
            xs.Add(Sys.Parse(line.Substring(0, sp), CultureInfo.InvariantCulture));
            ys.Add(Sys.Parse(line.Substring(sp + 1), CultureInfo.InvariantCulture));
        }
        if (xs.Count != MASK + 1)
            throw new System.InvalidOperationException($"{band}: expected {MASK + 1} pairs, got {xs.Count}");
        return (xs.ToArray(), ys.ToArray());
    }
#endif

    // Load only the active profile's bands; band-name → field. A band absent from
    // the profile keeps its default-null arrays — its method is category-filtered
    // out, so it never runs.
    [GlobalSetup]
    public void Setup()
    {
        string profile = Profile;
        foreach (var band in ProfileBands(profile))
        {
            if (band == "FN") { (fnS, fnL, fnR) = LoadBand3(profile, band); continue; }
            if (band == "FF") { (ffS, ffL, ffR) = LoadBand3(profile, band); continue; }
            var (x, y) = LoadBand(profile, band);
            switch (band)
            {
                case "SQ": (sqX, sqY) = (x, y); break;
                case "NQ": (nqX, nqY) = (x, y); break;
                case "MQ": (mqX, mqY) = (x, y); break;
                case "OQ": (oqX, oqY) = (x, y); break;
                case "FQ": (fqX, fqY) = (x, y); break;
                case "MIX": (mixX, mixY) = (x, y); break;
                case "CP": (cpX, cpY) = (x, y); break;
                case "WP": (wpX, wpY) = (x, y); break;
                case "XP": (xpX, xpY) = (x, y); break;
                case "CD": (cdX, cdY) = (x, y); break;
                case "WD": (wdX, wdY) = (x, y); break;
                case "XD": (xdX, xdY) = (x, y); break;
                case "ET": (etX, etY) = (x, y); break;
                case "PT": (ptX, ptY) = (x, y); break;
            }
        }
        if (profile == "P-fin")   // System.Decimal peer runs only where representable
        {
            (sdMixX, sdMixY) = LoadBandDec(profile, "MIX");
            (sdCdX, sdCdY) = LoadBandDec(profile, "CD");
            (sdWdX, sdWdY) = LoadBandDec(profile, "WD");
            (sdEtX, sdEtY) = LoadBandDec(profile, "ET");
            (sdPtX, sdPtY) = LoadBandDec(profile, "PT");
        }
        else if (profile == "P-gen")   // System.Decimal peer on the compact SQ/NQ/MQ bands
        {
            (sdSqX, sdSqY) = LoadBandDec(profile, "SQ");
            (sdNqX, sdNqY) = LoadBandDec(profile, "NQ");
            (sdMqX, sdMqY) = LoadBandDec(profile, "MQ");
        }
#if NET11_0_OR_GREATER
        // System.Numerics.Decimal128 (conformant) parallels d128 on EVERY non-FMA band of
        // the active profile — no representability gaps, so no per-profile subsetting.
        foreach (var band in ProfileBands(profile))
        {
            if (band is "FN" or "FF") continue;   // Decimal128 has no FusedMultiplyAdd
            var (sx, sy) = LoadBandSys(profile, band);
            switch (band)
            {
                case "SQ": (sySqX, sySqY) = (sx, sy); break;
                case "NQ": (syNqX, syNqY) = (sx, sy); break;
                case "MQ": (syMqX, syMqY) = (sx, sy); break;
                case "OQ": (syOqX, syOqY) = (sx, sy); break;
                case "FQ": (syFqX, syFqY) = (sx, sy); break;
                case "MIX": (syMixX, syMixY) = (sx, sy); break;
                case "CP": (syCpX, syCpY) = (sx, sy); break;
                case "WP": (syWpX, syWpY) = (sx, sy); break;
                case "XP": (syXpX, syXpY) = (sx, sy); break;
                case "CD": (syCdX, syCdY) = (sx, sy); break;
                case "WD": (syWdX, syWdY) = (sx, sy); break;
                case "XD": (syXdX, syXdY) = (sx, sy); break;
                case "ET": (syEtX, syEtY) = (sx, sy); break;
                case "PT": (syPtX, syPtY) = (sx, sy); break;
            }
        }
#endif
    }

    // ===== Add / Sub — SQ/NQ/OQ/FQ (P-gen), SQ/OQ/FQ (P-max), MIX (P-fin) =====
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Add_SQ() { int i = tick++ & MASK; return Opaque(sqX[i]).Add(sqY[i]); }
    [BenchmarkCategory("P-gen")]          [Benchmark] public D Add_NQ() { int i = tick++ & MASK; return Opaque(nqX[i]).Add(nqY[i]); }
    [BenchmarkCategory("P-gen")]          [Benchmark] public D Add_MQ() { int i = tick++ & MASK; return Opaque(mqX[i]).Add(mqY[i]); }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Add_OQ() { int i = tick++ & MASK; return Opaque(oqX[i]).Add(oqY[i]); }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Add_FQ() { int i = tick++ & MASK; return Opaque(fqX[i]).Add(fqY[i]); }
    [BenchmarkCategory("P-fin")]          [Benchmark] public D Add_MIX() { int i = tick++ & MASK; return Opaque(mixX[i]).Add(mixY[i]); }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Sub_SQ() { int i = tick++ & MASK; return Opaque(sqX[i]).Subtract(sqY[i]); }
    [BenchmarkCategory("P-gen")]          [Benchmark] public D Sub_NQ() { int i = tick++ & MASK; return Opaque(nqX[i]).Subtract(nqY[i]); }
    [BenchmarkCategory("P-gen")]          [Benchmark] public D Sub_MQ() { int i = tick++ & MASK; return Opaque(mqX[i]).Subtract(mqY[i]); }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Sub_OQ() { int i = tick++ & MASK; return Opaque(oqX[i]).Subtract(oqY[i]); }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Sub_FQ() { int i = tick++ & MASK; return Opaque(fqX[i]).Subtract(fqY[i]); }
    [BenchmarkCategory("P-fin")]          [Benchmark] public D Sub_MIX() { int i = tick++ & MASK; return Opaque(mixX[i]).Subtract(mixY[i]); }

    // ===== Multiply — CP/WP/XP (P-gen), CP/WP (P-fin), XP (P-max) =====
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public D Mul_CP() { int i = tick++ & MASK; return Opaque(cpX[i]).Multiply(cpY[i]); }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public D Mul_WP() { int i = tick++ & MASK; return Opaque(wpX[i]).Multiply(wpY[i]); }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Mul_XP() { int i = tick++ & MASK; return Opaque(xpX[i]).Multiply(xpY[i]); }

    // ===== Divide — CD/WD/XD/ET/PT (P-gen), CD/WD/ET/PT (P-fin), XD (P-max) =====
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public D Div_CD() { int i = tick++ & MASK; return Opaque(cdX[i]).Divide(cdY[i]); }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public D Div_WD() { int i = tick++ & MASK; return Opaque(wdX[i]).Divide(wdY[i]); }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public D Div_XD() { int i = tick++ & MASK; return Opaque(xdX[i]).Divide(xdY[i]); }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public D Div_ET() { int i = tick++ & MASK; return Opaque(etX[i]).Divide(etY[i]); }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public D Div_PT() { int i = tick++ & MASK; return Opaque(ptX[i]).Divide(ptY[i]); }

    // ===== FMA (self.FusedMultiplyAdd(lhs, rhs) = self + lhs*rhs) — FN (Barrett) / FF (fits-128) =====
    [BenchmarkCategory("FMA")] [Benchmark] public D Fma_FN() { int i = tick++ & MASK; return Opaque(fnS[i]).FusedMultiplyAdd(fnL[i], fnR[i]); }
    [BenchmarkCategory("FMA")] [Benchmark] public D Fma_FF() { int i = tick++ & MASK; return Opaque(ffS[i]).FusedMultiplyAdd(ffL[i], ffR[i]); }

    // ===== System.Decimal peer (P-fin only; the idiom baseline vs the d128 methods
    // above on identical operands). Mul WP omitted — its 35-38-digit product overflows
    // System.Decimal's ~7.9e28 ceiling; every other P-fin band fits. =====
    [BenchmarkCategory("P-fin")] [Benchmark] public decimal SysDec_Add_MIX() { int i = tick++ & MASK; return Opaque(sdMixX[i]) + sdMixY[i]; }
    [BenchmarkCategory("P-fin")] [Benchmark] public decimal SysDec_Sub_MIX() { int i = tick++ & MASK; return Opaque(sdMixX[i]) - sdMixY[i]; }
    // (Mul CP omitted: the swept CP band's product overflows System.Decimal, like rust_decimal.)
    [BenchmarkCategory("P-fin")] [Benchmark] public decimal SysDec_Div_CD()  { int i = tick++ & MASK; return Opaque(sdCdX[i]) / sdCdY[i]; }
    [BenchmarkCategory("P-fin")] [Benchmark] public decimal SysDec_Div_WD()  { int i = tick++ & MASK; return Opaque(sdWdX[i]) / sdWdY[i]; }
    [BenchmarkCategory("P-fin")] [Benchmark] public decimal SysDec_Div_ET()  { int i = tick++ & MASK; return Opaque(sdEtX[i]) / sdEtY[i]; }
    [BenchmarkCategory("P-fin")] [Benchmark] public decimal SysDec_Div_PT()  { int i = tick++ & MASK; return Opaque(sdPtX[i]) / sdPtY[i]; }

    // System.Decimal on the P-gen compact add/sub bands (SQ/NQ/MQ fit the 28-digit
    // ceiling; OQ/FQ are full 34-digit width and overflow). Mirrors rust_decimal's
    // P-gen coverage so table 4.1 pairs csharp with its idiom peer, not libbid.
    [BenchmarkCategory("P-gen")] [Benchmark] public decimal SysDec_Add_SQ() { int i = tick++ & MASK; return Opaque(sdSqX[i]) + sdSqY[i]; }
    [BenchmarkCategory("P-gen")] [Benchmark] public decimal SysDec_Add_NQ() { int i = tick++ & MASK; return Opaque(sdNqX[i]) + sdNqY[i]; }
    [BenchmarkCategory("P-gen")] [Benchmark] public decimal SysDec_Add_MQ() { int i = tick++ & MASK; return Opaque(sdMqX[i]) + sdMqY[i]; }
    [BenchmarkCategory("P-gen")] [Benchmark] public decimal SysDec_Sub_SQ() { int i = tick++ & MASK; return Opaque(sdSqX[i]) - sdSqY[i]; }
    [BenchmarkCategory("P-gen")] [Benchmark] public decimal SysDec_Sub_NQ() { int i = tick++ & MASK; return Opaque(sdNqX[i]) - sdNqY[i]; }
    [BenchmarkCategory("P-gen")] [Benchmark] public decimal SysDec_Sub_MQ() { int i = tick++ & MASK; return Opaque(sdMqX[i]) - sdMqY[i]; }

#if NET11_0_OR_GREATER
    // ===== System.Numerics.Decimal128 peer (.NET 11) — the CONFORMANT idiom peer, swept on
    // the SAME operands as the d128 methods above via the built-in + - * / operators. Parallels
    // d128 across EVERY band and profile (no FMA: Decimal128 has no FusedMultiplyAdd). The
    // emitter tags these `System.Numerics.Decimal128` by the SysD128_ prefix. =====
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Add_SQ()  { int i = tick++ & MASK; return Opaque(sySqX[i])  + sySqY[i]; }
    [BenchmarkCategory("P-gen")]          [Benchmark] public Sys SysD128_Add_NQ()  { int i = tick++ & MASK; return Opaque(syNqX[i])  + syNqY[i]; }
    [BenchmarkCategory("P-gen")]          [Benchmark] public Sys SysD128_Add_MQ()  { int i = tick++ & MASK; return Opaque(syMqX[i])  + syMqY[i]; }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Add_OQ()  { int i = tick++ & MASK; return Opaque(syOqX[i])  + syOqY[i]; }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Add_FQ()  { int i = tick++ & MASK; return Opaque(syFqX[i])  + syFqY[i]; }
    [BenchmarkCategory("P-fin")]          [Benchmark] public Sys SysD128_Add_MIX() { int i = tick++ & MASK; return Opaque(syMixX[i]) + syMixY[i]; }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Sub_SQ()  { int i = tick++ & MASK; return Opaque(sySqX[i])  - sySqY[i]; }
    [BenchmarkCategory("P-gen")]          [Benchmark] public Sys SysD128_Sub_NQ()  { int i = tick++ & MASK; return Opaque(syNqX[i])  - syNqY[i]; }
    [BenchmarkCategory("P-gen")]          [Benchmark] public Sys SysD128_Sub_MQ()  { int i = tick++ & MASK; return Opaque(syMqX[i])  - syMqY[i]; }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Sub_OQ()  { int i = tick++ & MASK; return Opaque(syOqX[i])  - syOqY[i]; }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Sub_FQ()  { int i = tick++ & MASK; return Opaque(syFqX[i])  - syFqY[i]; }
    [BenchmarkCategory("P-fin")]          [Benchmark] public Sys SysD128_Sub_MIX() { int i = tick++ & MASK; return Opaque(syMixX[i]) - syMixY[i]; }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public Sys SysD128_Mul_CP()  { int i = tick++ & MASK; return Opaque(syCpX[i])  * syCpY[i]; }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public Sys SysD128_Mul_WP()  { int i = tick++ & MASK; return Opaque(syWpX[i])  * syWpY[i]; }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Mul_XP()  { int i = tick++ & MASK; return Opaque(syXpX[i])  * syXpY[i]; }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public Sys SysD128_Div_CD()  { int i = tick++ & MASK; return Opaque(syCdX[i])  / syCdY[i]; }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public Sys SysD128_Div_WD()  { int i = tick++ & MASK; return Opaque(syWdX[i])  / syWdY[i]; }
    [BenchmarkCategory("P-gen", "P-max")] [Benchmark] public Sys SysD128_Div_XD()  { int i = tick++ & MASK; return Opaque(syXdX[i])  / syXdY[i]; }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public Sys SysD128_Div_ET()  { int i = tick++ & MASK; return Opaque(syEtX[i])  / syEtY[i]; }
    [BenchmarkCategory("P-gen", "P-fin")] [Benchmark] public Sys SysD128_Div_PT()  { int i = tick++ & MASK; return Opaque(syPtX[i])  / syPtY[i]; }
#endif
}
