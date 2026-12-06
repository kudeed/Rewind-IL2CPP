using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The closed declaration's AAPCS64 parameter banks. Metadata argument order is
/// independent of register position: an FP argument does not consume a GP slot.
/// This proof does not select a receiver, prove a value, or prove a return lane.
/// </summary>
internal static class InterfaceRegisterParameters
{
    internal static bool Proves(MethodDef method, MethodAbi abi,
        ClosedInterfaceDispatchContract? binding, bool allowFloating = true)
    {
        TypeSig owner = binding?.Owner ?? method.DeclaringType.Sig;
        TypeSig[] types = binding?.ParameterTypes ?? method.Parameters.Select(p => p.Type).ToArray();
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || abi.Params.Count != types.Length + 2 ||
            binding != null && !binding.MatchesAbi(method, abi)) return false;
        int gp = 0, fp = 0;
        for (int i = 0; i < abi.Params.Count; i++)
        {
            AbiParam p = abi.Params[i];
            if (p.Count != 1) return false;
            if (i == 0 || i == abi.Params.Count - 1)
            {
                bool receiver = i == 0;
                if (p.Role != (receiver ? ParamRole.This : ParamRole.MethodInfo) ||
                    p.ArgumentIndex != -1 || p.Pass != PassKind.Integer || p.IsDouble ||
                    p.Size != 8 || p.Position != gp++ || p.Position > 7 ||
                    (receiver ? p.Type?.Key != owner.Key : p.Type != null)) return false;
                continue;
            }
            TypeSig type = types[i - 1];
            if (p.Role != ParamRole.Argument || p.ArgumentIndex != i - 1 ||
                (binding != null ? !ReferenceEquals(p.Type, type) : p.Type?.Key != type.Key))
                return false;
            if (type is PrimitiveSig { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 } scalar)
            {
                bool wide = scalar.Element == Il2CppTypeEnum.R8;
                if (!allowFloating || p.Pass != PassKind.Float || p.Position != 16 + fp++ ||
                    p.Position > 23 || p.IsDouble != wide || p.Size != (wide ? 8 : 4))
                    return false;
            }
            else
            {
                int size = IntegerSize(type);
                if (size is < 1 or > 8 || p.Pass != PassKind.Integer || p.IsDouble ||
                    p.Position != gp++ || p.Position > 7 || p.Size != size) return false;
            }
        }
        return true;
    }

    internal static int IntegerSize(TypeSig type)
    {
        // The closed declaration separately validates a canonical managed pointee.
        // Eight bytes identifies the pointer lane, never permission to dereference it.
        if (type is ByRefSig) return 8;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8
                ? -1 : primitive.SizeOf(8);
        if (type.Definition is { IsValueType: true, IsEnum: true, EnumUnderlyingType: PrimitiveSig underlying })
            return underlying.Element is Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 ? underlying.SizeOf(8) : -1;
        return type is SzArraySig or ArraySig || type.Definition is { IsValueType: false } ? 8 : -1;
    }

    // Unknown A64 calls capture two I32 words per FP register. A single uses
    // only lane zero; a double requires both words from the same actual value.
    internal static IEnumerable<ArgSlot> Slots(AbiParam parameter)
    {
        if (parameter.Pass == PassKind.Integer)
            yield return new(ArgSlotKind.IntReg, parameter.Position);
        else if (parameter.Pass == PassKind.Float)
        {
            int lane = (parameter.Position - 16) * 4;
            yield return new(ArgSlotKind.FloatReg, lane);
            if (parameter.IsDouble) yield return new(ArgSlotKind.FloatReg, lane + 1);
        }
    }

    internal static Node? Input(Node call, ArgSlot slot)
    {
        if (call.Aux is not CallInfo info || info.Slots.Count != call.In.Length) return null;
        Node? result = null;
        for (int i = 0; i < info.Slots.Count; i++)
            if (info.Slots[i] == slot)
            {
                if (result != null) return null;
                result = call.In[i];
            }
        return result is { Dead: false } ? result : null;
    }

    internal static bool Captured(Node call, MethodAbi abi)
    {
        if (call.Aux is not CallInfo info || info.Slots.Count != call.In.Length ||
            info.Slots.Distinct().Count() != info.Slots.Count) return false;
        foreach (AbiParam p in abi.Params)
        foreach (ArgSlot slot in Slots(p))
            if (Input(call, slot) is not { } input ||
                input.Type != (slot.Kind == ArgSlotKind.FloatReg ? VT.I32 : VT.I64)) return false;
        return true;
    }

    // Only total, side-effect-free native floating computations may be retained
    // between lookup and dispatch. No load/call is covered by this helper.
    internal static bool TotalFloatingNode(Node node)
    {
        if (node.Aux != null) return false;
        if (node.Op is Op.FAdd or Op.FSub or Op.FMul or Op.FDiv)
            return node.Type is VT.F32 or VT.F64 && node.In.Length == 2 &&
                node.In.All(n => n.Type == node.Type);
        if (node.Op == Op.FNeg)
            return node.Type is VT.F32 or VT.F64 && node.In.Length == 1 &&
                node.In[0].Type == node.Type;
        if (node.Op == Op.FExt)
            return node.Type == VT.F64 && node.In is [{ Type: VT.F32 }];
        if (node.Op == Op.FTrunc)
            return node.Type == VT.F32 && node.In is [{ Type: VT.F64 }];
        if (node.Op == Op.FToBits)
            return node.In.Length == 1 &&
                (node.Type == VT.I32 && node.In[0].Type == VT.F32 ||
                 node.Type == VT.I64 && node.In[0].Type == VT.F64);
        if (node.Op == Op.BitsToF)
            return node.In.Length == 1 &&
                (node.Type == VT.F32 && node.In[0].Type == VT.I32 ||
                 node.Type == VT.F64 && node.In[0].Type == VT.I64);
        if (node.Op == Op.Concat)
            return node.Type == VT.I64 && node.In is [{ Type: VT.I32 }, { Type: VT.I32 }];
        return node.Op == Op.ShrU && node.Type == VT.I64 &&
            node.In is [{ Type: VT.I64 }, { Op: Op.Const, Imm: 32 }];
    }
}
