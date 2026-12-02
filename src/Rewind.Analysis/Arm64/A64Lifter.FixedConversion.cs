using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // ARM FCVTZS/FCVTZU (scalar, fixed-point), FPCR default arithmetic mode:
    // scale by the exact binary power, truncate toward zero, saturate to the
    // destination range, and return zero for NaN. Widen a single before scaling
    // so the conversion never introduces a rounded intermediate single value.
    private Node FixedPointInteger(Node value, bool wide, bool signed, int fractionBits)
    {
        int bits = wide ? 64 : 32;
        if (fractionBits < 1 || fractionBits > bits || value.Type is not (VT.F32 or VT.F64))
            throw new InvalidDataException("Invalid ARM64 fixed-point conversion precision or fractional bits");
        VT integer = wide ? VT.I64 : VT.I32;
        Node input = value.Type == VT.F32 ? _b.Raw(Op.FExt, VT.F64, value) : value;
        Node Number(double number) => C(VT.F64, BitConverter.DoubleToInt64Bits(number));
        Node scaled = _b.Raw(Op.FMul, VT.F64, input, Number(Math.ScaleB(1.0, fractionBits)));
        double upper = Math.ScaleB(1.0, bits - (signed ? 1 : 0));
        double lower = signed ? -upper : 0.0;
        long minimum = signed ? (wide ? long.MinValue : int.MinValue) : 0;
        long maximum = signed ? (wide ? long.MaxValue : int.MaxValue) : (wide ? -1L : uint.MaxValue);
        Node converted = _b.Raw(signed ? Op.FToSInt : Op.FToUInt, integer, scaled);
        Node low = _b.Raw(Op.FCmpLe, VT.I1, scaled, Number(lower));
        Node high = _b.Raw(Op.FCmpLe, VT.I1, Number(upper), scaled);
        Node bounded = _b.Select(low, C(integer, minimum), _b.Select(high, C(integer, maximum), converted));
        Node ordered = _b.Raw(Op.FCmpEq, VT.I1, scaled, scaled);
        return _b.Select(ordered, bounded, C(integer, 0));
    }
}
