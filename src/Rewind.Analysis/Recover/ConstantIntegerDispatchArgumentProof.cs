using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A literal physical integer register has no deferred producer. Admit only the
/// original Boolean 0/1 and representable Int32/UInt32 values; a wide inferred
/// local, reference, enum, arithmetic expression or noncanonical bool is not
/// equivalent evidence. ValueFor still performs the ordinary declared coercion.
/// </summary>
internal static class ConstantIntegerDispatchArgumentProof
{
    internal static bool Supports(Node physical, Il2CppTypeEnum parameter)
    {
        if (physical is not { Dead: false, Op: Op.Const, Type: VT.I64, Aux: null, In.Length: 0 })
            return false;
        return parameter switch
        {
            Il2CppTypeEnum.Boolean => physical.UImm <= 1,
            Il2CppTypeEnum.I4 => physical.Imm is >= int.MinValue and <= int.MaxValue,
            Il2CppTypeEnum.U4 => physical.UImm <= uint.MaxValue,
            _ => false
        };
    }
}

public sealed partial class HirBuilder
{
    private bool ConstantIntegerDispatchArgument(Node argument, TypeSig expected)
    {
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            expected is not PrimitiveSig primitive ||
            !ConstantIntegerDispatchArgumentProof.Supports(argument, primitive.Element) ||
            Peek(argument) is not SVal
                { Expr: HConst { Value: long value, Type: PrimitiveSig { Element: Il2CppTypeEnum.I8 } } } ||
            value != argument.Imm) return false;
        // Keep the original literal and the existing ValueFor/Narrow/Coerce
        // path. This grants no receiver, search, return ABI or snapshot proof,
        // and removes no native load, helper or observable producer.
        return true;
    }
}
