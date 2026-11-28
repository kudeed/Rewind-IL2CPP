using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Scaling a finite binary32 by 2^n is exact in binary64 for |n| <= 278.
    // Even binary32's least subnormal overflows for n >= 278; even its largest
    // finite value rounds to signed zero for n <= -278. Clamping only n retains
    // both saturations, signed zero and infinity. Narrow exactly once at the end.
    // NaN/infinity follow the original libm x+x path, preserving single precision.
    private HExpr? ScaleSingleByPowerOfTwo(Node call, Node exponent)
    {
        MethodDef? toDouble = BitConverterMethod("Int64BitsToDouble", _long);
        MethodDef? toBits = BitConverterMethod("SingleToInt32Bits", _float);
        if (toDouble == null || toBits == null || !ReferenceEquals(toDouble.ReturnType, _double) || !ReferenceEquals(toBits.ReturnType, _int))
        {
            Problem("ldexpf/scalbnf requires exact accessible BitConverter Int64BitsToDouble and SingleToInt32Bits contracts");
            return null;
        }
        HVar input = _h.NewLocal(_float, "scaleInput"), n = _h.NewLocal(_int, "scaleExponent");
        HExpr X() => new HLocal(input) { Type = _float };
        HExpr N() => new HLocal(n) { Type = _int };
        Emit(new HAssign(X(), FloatAt(call, FloatArgPosition(0), false)), call.Addr);
        Emit(new HAssign(N(), ValueFor(exponent, _int)), call.Addr);
        HExpr Below(int value) => new HCompare(HCompareOp.Lt, N(), new HConst(value, _int)) { Type = _bool };
        HExpr Above(int value) => new HCompare(HCompareOp.Gt, N(), new HConst(value, _int)) { Type = _bool };
        HExpr bounded = new HSelect(Below(-278), new HConst(-278, _int),
            new HSelect(Above(278), new HConst(278, _int), N()) { Type = _int }) { Type = _int };
        HExpr biased = new HBinary(HBinaryOp.Add, new HConv(HConvKind.I8, bounded) { Type = _long }, new HConst(1023L, _long)) { Type = _long };
        HExpr scaleBits = new HBinary(HBinaryOp.Shl, biased, new HConst(52, _int)) { Type = _long };
        HExpr scale = new HCall { Method = toDouble, Arguments = [scaleBits], Type = _double };
        HExpr product = new HBinary(HBinaryOp.Mul, new HConv(HConvKind.R8, X()) { Type = _double }, scale) { Type = _double };
        HExpr rounded = new HConv(HConvKind.R4, product) { Type = _float };
        HExpr bits = new HCall { Method = toBits, Arguments = [X()], Type = _int };
        HExpr classification = new HBinary(HBinaryOp.And, bits, new HConst(0x7f800000, _int)) { Type = _int };
        HExpr special = new HCompare(HCompareOp.Eq, classification, new HConst(0x7f800000, _int)) { Type = _bool };
        return new HSelect(special, new HBinary(HBinaryOp.Add, X(), X()) { Type = _float }, rounded) { Type = _float };
    }
}
