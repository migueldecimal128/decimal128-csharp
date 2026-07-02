using System;
using Xunit;
using Decimal128.Internal;

namespace Decimal128.Tests;

public class WrapperTests
{
    [Fact]
    public void TestConstruction()
    {
        Decimal128 d1 = new Decimal128(123);
        Assert.Equal("123", d1.ToString());

        Decimal128 d2 = new Decimal128(-456L);
        Assert.Equal("-456", d2.ToString());

        Decimal128 d3 = new Decimal128(789U);
        Assert.Equal("789", d3.ToString());

        Decimal128 d4 = new Decimal128(999UL);
        Assert.Equal("999", d4.ToString());

        Decimal128 implicitInt = 12;
        Assert.Equal("12", implicitInt.ToString());

        Decimal128 implicitLong = -34L;
        Assert.Equal("-34", implicitLong.ToString());
    }

    [Fact]
    public void TestParseAndTryParse()
    {
        Decimal128 d = Decimal128.Parse("12.34");
        Assert.Equal("12.34", d.ToString());

        Assert.True(Decimal128.TryParse("-0.005", out Decimal128 res));
        Assert.Equal("-0.005", res.ToString());

        Assert.False(Decimal128.TryParse("invalid-text", out Decimal128 fail));
        Assert.Equal(default, fail);

        Decimal128 nan = Decimal128.ParseOrNaN("not-a-number");
        Assert.True(nan.IsNaN);
        Assert.False(nan.IsSignalingNaN);
    }

    [Fact]
    public void TestClassification()
    {
        Assert.True(Decimal128.NaN.IsNaN);
        Assert.True(Decimal128.SignalingNaN.IsSignalingNaN);
        Assert.True(Decimal128.Infinity.IsInfinite);
        Assert.True(Decimal128.NegativeInfinity.IsNegative);
        Assert.True(Decimal128.Zero.IsZero);
        Assert.True(Decimal128.MinusZero.IsNegative);
        Assert.False(Decimal128.Infinity.IsFinite);
        Assert.Equal(IeeeClass.PositiveNormal, Decimal128.Parse("1.23").Class);
    }

    [Fact]
    public void TestBasicOperators()
    {
        Decimal128 a = 10;
        Decimal128 b = 3;

        Assert.Equal("13", (a + b).ToString());
        Assert.Equal("7", (a - b).ToString());
        Assert.Equal("30", (a * b).ToString());
        Assert.Equal("3.333333333333333333333333333333333", (a / b).ToString());
        Assert.Equal("-10", (-a).ToString());
    }

    [Fact]
    public void TestComparisonOperators()
    {
        Decimal128 a = 5;
        Decimal128 b = 10;
        Decimal128 c = 5;

        Assert.True(a < b);
        Assert.True(b > a);
        Assert.True(a <= b);
        Assert.True(a <= c);
        Assert.True(b >= a);
        Assert.True(a >= c);
        Assert.True(a == c);
        Assert.True(a != b);
    }

    [Fact]
    public void TestEqualsAndGetHashCode()
    {
        Decimal128 a = Decimal128.Parse("1.0");
        Decimal128 b = Decimal128.Parse("1.00");
        Decimal128 c = Decimal128.Parse("2.0");

        Assert.True(a.Equals(b));
        Assert.False(a.Equals(c));

        Assert.Equal(a.GetHashCode(), b.GetHashCode());
        Assert.NotEqual(a.GetHashCode(), c.GetHashCode());
    }

    [Fact]
    public void TestCompareTo()
    {
        Decimal128 a = 5;
        Decimal128 b = 10;

        Assert.True(a.CompareTo(b) < 0);
        Assert.True(b.CompareTo(a) > 0);
        Assert.Equal(0, a.CompareTo(a));

        // NaN sorting tests
        Decimal128 nan = Decimal128.NaN;
        Assert.True(nan.CompareTo(a) < 0);
        Assert.True(a.CompareTo(nan) > 0);
        Assert.Equal(0, nan.CompareTo(nan));
    }

    [Fact]
    public void TestIFormattable()
    {
        Decimal128 d = Decimal128.Parse("1.23E+5");
        Assert.Equal("1.23E+5", d.ToString());
        Assert.Equal("1.23E+5", d.ToString("e"));
        Assert.Equal("123E+3", d.ToString("eng"));
        Assert.Equal("123E+3", d.ToString("raw"));
    }

    [Fact]
    public void TestScaleBAndQuantize()
    {
        Decimal128 d = 12;
        Assert.Equal("1.2E+3", d.ScaleB(2).ToString());

        Decimal128 target = Decimal128.Parse("1.000");
        Assert.Equal("12.000", d.Quantize(target).ToString());
    }

    [Fact]
    public void TestSameQuantumAndExponent()
    {
        Decimal128 a = Decimal128.Parse("1.23");
        Decimal128 b = Decimal128.Parse("4.56");
        Decimal128 c = Decimal128.Parse("7.8");

        Assert.True(a.SameQuantum(b));
        Assert.False(a.SameQuantum(c));

        Assert.Equal(-2, a.QuantumExponent());
        Assert.Equal(-1, c.QuantumExponent());
    }

    [Fact]
    public void TestStripTrailingZeros()
    {
        Decimal128 d = Decimal128.Parse("12.300");
        Assert.Equal("12.3", d.StripTrailingZeros().ToString());
    }

    [Fact]
    public void TestBIDAndDPD()
    {
        Decimal128 original = Decimal128.Parse("3.1415926535");

        var (bidHi, bidLo) = original.BID();
        Decimal128 bidDecoded = Decimal128.DecimalFromBID(bidHi, bidLo);
        Assert.True(original.Equals(bidDecoded));

        var (dpdHi, dpdLo) = original.DPD();
        Decimal128 dpdDecoded = Decimal128.DecimalFromDPD(dpdHi, dpdLo);
        Assert.True(original.Equals(dpdDecoded));
    }

    [Fact]
    public void TestContextAddAndFlags()
    {
        Context ctx = new Context(Rounding.TowardZero);
        Decimal128 a = Decimal128.Parse("10.005");
        Decimal128 b = Decimal128.Parse("0.002");

        // Rounded to toward zero
        Decimal128 result = ctx.Add(a, b);
        Assert.Equal(DecimalFlags.None, ctx.RaisedFlags);

        // Division by zero
        ctx.ClearFlags();
        Decimal128 divByZero = ctx.Quo(a, Decimal128.Zero);
        Assert.True(divByZero.IsInfinite);
        Assert.Equal(DecimalFlags.DivisionByZero, ctx.RaisedFlags);
    }
}
