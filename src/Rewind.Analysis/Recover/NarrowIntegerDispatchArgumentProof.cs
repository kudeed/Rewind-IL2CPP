using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A narrow managed parameter observes only its declared low bits in an ARM64
/// integer argument register. This proof follows explicit MIR width operations,
/// then requires an existing captured value of exactly that managed type.
/// </summary>
internal static class NarrowIntegerDispatchArgumentProof
{
    internal static Node? Origin(Node physical, Il2CppTypeEnum parameter)
    {
        int width = parameter switch
        {
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 1,
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => 2,
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 => 4,
            _ => 0
        };
        if (width == 0 || physical.Type != VT.I64) return null;
        Node current = physical;
        int steps = 0;
        while (current.Op is Op.ZExt or Op.SExt or Op.Trunc)
        {
            if (++steps > 8 || current.Dead || current.Aux != null ||
                current.Imm != 0 || current.In.Length != 1) return null;
            Node input = current.In[0];
            int before = IntegerBytes(input.Type), after = IntegerBytes(current.Type);
            if (input.Dead || before < width || after < width ||
                (current.Op == Op.Trunc ? before <= after : before >= after)) return null;
            current = input;
        }
        return steps > 0 && !current.Dead && IntegerBytes(current.Type) >= width
            ? current : null;
    }

    private static int IntegerBytes(VT type) => type switch
    {
        VT.I8 => 1, VT.I16 => 2, VT.I32 => 4, VT.I64 => 8, _ => 0
    };
}

public sealed partial class HirBuilder
{
    private bool NarrowIntegerDispatchArgument(Node argument, TypeSig expected)
    {
        if (expected is not PrimitiveSig primitive ||
            NarrowIntegerDispatchArgumentProof.Origin(argument, primitive.Element) is not { } origin) return false;
        if (Int32InductionDispatchArgument(argument, origin, expected)) return true;
        if (!_sem.TryGetValue(origin, out Sem? meaning) ||
            meaning is not SVal { Expr: HArg or HLocal or HConst } value ||
            DispatchOperandType(value.Expr) is not { } declared ||
            value.Expr.Type == null || !SameDispatchType(declared, expected) ||
            !SameDispatchType(value.Expr.Type, expected)) return false;
        // BuildCall keeps ValueFor(argument, expected): the original explicit
        // extensions/truncations are coerced to the declared type. No typed
        // source is fabricated, and no field or deferred producer is reread.
        return true;
    }
}
