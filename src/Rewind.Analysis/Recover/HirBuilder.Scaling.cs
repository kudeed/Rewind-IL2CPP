using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool EmitScaleB(Node call, HelperInfo helper, bool tail)
    {
        if (helper.Kind != HelperKind.ScaleB || helper.IsDouble || helper.FloatArgs != 1 || helper.IntArgs != 1 ||
            IntAt(call, IntArgPosition(0, 1)) is not { } power) return false;
        HExpr x = FloatAt(call, FloatArgPosition(0), false), n = Coerce(IntValue(power), _int);
        TypeDef? math = _m.FindType("System.MathF");
        MethodDef? scale = math != null &&
            ((math.Flags & TypeDef.VisibilityMask) == 1 || ReferenceEquals(math.Assembly, _method.DeclaringType.Assembly))
            ? math.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "ScaleB" && m.GenericParameters.Length == 0 &&
                m.Parameters.Length == 2 && m.ReturnType.Key == _float.Key &&
                m.Parameters[0].Type.Key == _float.Key && m.Parameters[1].Type.Key == _int.Key && IsAccessible(m))
            : null;
        if (scale != null)
        {
            FinishCall(call, new HCall { Method = scale, Arguments = [x, n], Type = _float }, ReturnKind.Float, _float, tail);
            return true;
        }

        // A binary32 value has at most 24 significant bits. Scaling it by an exact binary64 power
        // of two introduces no rounding anywhere near the binary32 result range; the final R4
        // conversion performs the one required rounding, including subnormals and halfway cases.
        // Outside the finite binary64 power range the float result is already necessarily zero
        // or infinity. Clamping n therefore preserves every float value, including signed zero.
        // The factor is always finite and positive, so zero/infinity never multiply 0 or infinity.
        HVar input = _h.NewLocal(_float, "scaledInput"), exponent = _h.NewLocal(_int, "scaleExponent");
        HExpr Input() => new HLocal(input) { Type = _float };
        HExpr Exponent() => new HLocal(exponent) { Type = _int };
        Emit(new HAssign(Input(), x), call.Addr);
        Emit(new HAssign(Exponent(), n), call.Addr);
        HExpr bounded = new HSelect(
            new HCompare(HCompareOp.Lt, Exponent(), new HConst(-1022, _int)) { Type = _bool },
            new HConst(-1022, _int),
            new HSelect(new HCompare(HCompareOp.Gt, Exponent(), new HConst(1023, _int)) { Type = _bool },
                new HConst(1023, _int), Exponent()) { Type = _int }) { Type = _int };
        HExpr biased = new HBinary(HBinaryOp.Add, bounded, new HConst(1023, _int)) { Type = _int };
        HExpr bits = new HBinary(HBinaryOp.Shl, new HConv(HConvKind.I8, biased) { Type = _long },
            new HConst(52, _int)) { Type = _long };
        HExpr factor = ValueFromBits(bits, _double, 8);
        HExpr product = new HBinary(HBinaryOp.Mul, new HConv(HConvKind.R8, Input()) { Type = _double }, factor) { Type = _double };
        FinishCall(call, new HConv(HConvKind.R4, product) { Type = _float }, ReturnKind.Float, _float, tail);
        return true;
    }
}
