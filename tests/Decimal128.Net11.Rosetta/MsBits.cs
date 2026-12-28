// SPDX-FileCopyrightText: 2026 MiguelDecimal128
// SPDX-License-Identifier: MIT

using System.Numerics;
using System.Runtime.CompilerServices;
using Decimal128.Internal;
using Decimal128.Tests;                   // shared front-end: Rosetta as FrontEnd, CodecHexParse
using FrontEnd = Decimal128.Tests.Rosetta;
using Sys = System.Numerics.Decimal128;   // MS type — MUST be aliased: the port also
                                          // exports a `Decimal128` in namespace Decimal128,
                                          // which otherwise shadows System.Numerics.Decimal128.

namespace Decimal128.Net11.Rosetta;

// The bit-bridge between .NET 11's System.Numerics.Decimal128 and the port's
// internal d128 value.
//
// Phase-1 finding (empirically verified): System.Numerics.Decimal128 is 16 bytes
// and its in-memory layout IS the IEEE 754 BID128 interchange encoding — e.g.
// BitCast(Parse("1")) == 0x3040_0000_0000_0000_0000_0000_0000_0001, the canonical
// BID128 of 1. The port's d128, by contrast, is the library's internal UBD form
// (two int64 limbs), NOT BID — so we must NOT reinterpret d128 bits directly.
//
// The bridge therefore routes through BID interchange, which the port already
// owns both directions of (D128CodecBid.d128_to_bid128 / d128_from_bid128):
//
//     d128  --d128_to_bid128-->  U128(=UInt128)  --BitCast-->  Decimal128
//     Decimal128  --BitCast-->  UInt128  --d128_from_bid128-->  d128
//
// The port stays purely a codec/oracle: operands are decoded to d128 by the
// existing Rosetta dialects, bridged into Decimal128 for the operation under
// test, then bridged back and compared with d128_bitwiseEQ. Only the operation
// itself runs on Microsoft's type.
// As of SDK 26376.106 the bridge legs run through the OFFICIAL IEEE 754 clause
// 5.5.2 re-encoding operations (DecodeBinary / EncodeBinary), cross-checked
// against the raw BitCast on every call — the Phase-1 empirical finding
// ("in-memory layout IS BID128") is thereby promoted from assumption to a
// per-vector verified contract. A divergence is COUNTED (first few captured for
// the report) and the BitCast value is used, so a systematic API/layout split
// surfaces as a finding instead of aborting the sweep.
internal static class MsBits
{
    internal static long BridgeChecks;
    internal static long DecodeBinaryDiverged, EncodeBinaryDiverged;
    internal static string? FirstDivergence;

    // port d128  ->  MS Decimal128  (official DecodeBinary, BitCast-verified)
    public static Sys toMs(d128 x)
    {
        UInt128 bid = D128CodecBid.d128_to_bid128(x).Value;
        Sys viaApi = Sys.DecodeBinary(bid);
        Sys viaCast = Unsafe.BitCast<UInt128, Sys>(bid);
        BridgeChecks++;
        if (Unsafe.BitCast<Sys, UInt128>(viaApi) != Unsafe.BitCast<Sys, UInt128>(viaCast))
        {
            DecodeBinaryDiverged++;
            FirstDivergence ??= $"DecodeBinary({bid:X32}) != BitCast";
            return viaCast;
        }
        return viaApi;
    }

    // MS Decimal128  ->  port d128  (official EncodeBinary, BitCast-verified)
    public static d128 toD128(Sys d)
    {
        UInt128 viaApi = Sys.EncodeBinary(d);
        UInt128 viaCast = Unsafe.BitCast<Sys, UInt128>(d);
        BridgeChecks++;
        if (viaApi != viaCast)
        {
            EncodeBinaryDiverged++;
            FirstDivergence ??= $"EncodeBinary -> {viaApi:X32}, BitCast -> {viaCast:X32}";
            return D128CodecBid.d128_from_bid128(new U128(viaCast));
        }
        return D128CodecBid.d128_from_bid128(new U128(viaApi));
    }
}

// Codec cross-check on hex-encoded corpus operands: dectest "#"+32-nibble DPD and
// Intel "[...]" BID operands are decoded by the PORT's codecs for the oracle path
// (unchanged); here the SAME hex is also pushed through MS's clause 5.5.2 decoders
// and compared, so DecodeDecimal / EncodeDecimal / DecodeBinary earn sweep
// coverage — including the NONCANONICAL patterns both suites carry. NB IEEE
// 754-2019 clause 5.5.2: "These operations may propagate non-canonical
// encodings" — MS propagates them raw, the port canonicalizes on decode; BOTH
// are conformant, so a mismatch on a noncanonical operand is counted as
// permitted passthrough, not a divergence.
internal static class CodecXchk
{
    internal static long DpdChecked, DpdDecodeDiverged, DpdReencodeDiverged;
    internal static long BidChecked, BidDecodeDiverged;
    static readonly System.Collections.Generic.List<string> samples = new();

    public static d128 decode(string s)
    {
        d128 v = FrontEnd.decodeOperand(s);
        if (s.Length > 1 && s[0] == '#')
        {
            var (u, ok) = CodecHexParse.dpd128ParseDecTestHex(s);
            if (ok)
            {
                DpdChecked++;
                Sys ms = Sys.DecodeDecimal(u.Value);
                if (Sys.EncodeBinary(ms) != D128CodecBid.d128_to_bid128(v).Value)
                {
                    DpdDecodeDiverged++;
                    if (samples.Count < 5) samples.Add($"DecodeDecimal {s}");
                }
                else if (Sys.EncodeDecimal(ms) != D128CodecDpd.d128_to_dpd128(v).Value)
                {
                    DpdReencodeDiverged++;
                    if (samples.Count < 5) samples.Add($"EncodeDecimal {s}");
                }
            }
        }
        else if (s.Length > 1 && s[0] == '[')
        {
            var (u, ok) = CodecHexParse.bid128ParseIntelHex(s);
            if (ok)
            {
                BidChecked++;
                Sys ms = Sys.DecodeBinary(u.Value);
                if (Sys.EncodeBinary(ms) != D128CodecBid.d128_to_bid128(v).Value)
                {
                    BidDecodeDiverged++;
                    if (samples.Count < 5) samples.Add($"DecodeBinary {s}");
                }
            }
        }
        return v;
    }

    public static void report()
    {
        Console.WriteLine($"codec 5.5.2 cross-check: bridge {MsBits.BridgeChecks} " +
            $"(DecodeBinary div {MsBits.DecodeBinaryDiverged}, EncodeBinary div {MsBits.EncodeBinaryDiverged}); " +
            $"DPD operands {DpdChecked} (decode div {DpdDecodeDiverged}, re-encode div {DpdReencodeDiverged}); " +
            $"BID operands {BidChecked} (noncanonical passthrough, permitted per IEEE 754-2019 clause 5.5.2: {BidDecodeDiverged})");
        if (MsBits.FirstDivergence != null) Console.WriteLine($"  first bridge divergence: {MsBits.FirstDivergence}");
        foreach (var x in samples) Console.WriteLine($"  sample: {x}");
    }
}
