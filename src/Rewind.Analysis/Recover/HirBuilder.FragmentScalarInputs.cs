using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The native GP carrier can be 64 bits even when the exact managed call
    // consumes only an Int32 scalar extracted from a returned aggregate. This
    // input is still checked for original SP provenance; only an unknown value
    // is no longer treated as if it were an arbitrary 64-bit address. No frame
    // load, frame-derived input, pointer/byref, or unknown ABI is exempted.
    private bool FragmentScalarCallInput(Node call, int input)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            input < 0 || input >= info.Slots.Count ||
            info.Slots[input] is not { Kind: ArgSlotKind.IntReg } slot) return false;
        var target = _p.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null || target.Forwarded) return false;
        bool Scalar(MethodAbi abi)
        {
            if (!abi.Known) return false;
            var matches = abi.Params.Where(p => p.Position == slot.Index && p.Pass == PassKind.Integer).ToArray();
            return matches.Length == 1 && matches[0] is { Role: ParamRole.Argument, Count: 1, Size: > 0 and <= 4,
                Type: PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                    Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                    Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } };
        }
        if (ChosenCalls.TryGetValue(call, out var chosen))
            return chosen.Shift == 0 && Scalar(chosen.Abi);
        if (OriginalStackDescriptorAbi(call, target) is { } exact) return Scalar(exact);
        var candidates = target.Methods.Select(m => _p.Abi.For(m, [], []))
            .Concat(target.Insts.Select(i => _p.Abi.For(i))).ToArray();
        return candidates.Length > 0 && candidates.All(Scalar);
    }
    // A known scalar result is the value read by the callee, not the address of
    // its receiver. In particular Nullable<int>.get_Value(&privateNullable)
    // yields an Int32. Original SP arithmetic outside this typed boundary is
    // still followed, and all original frame reads/call footprints remain checked.
    private bool FragmentKnownScalarReturn(Node value)
    {
        if (value.Op != Op.Proj || value.Imm != CallResult.IntReturn || value.In.Length != 1 ||
            value.In[0] is not { Op: Op.Call } call ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info) return false;
        var target = _p.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null || target.Forwarded) return false;
        bool Scalar(MethodAbi abi) => abi.Known && abi.Return == ReturnKind.Integer &&
            abi.ReturnCount == 1 && abi.ReturnSize is > 0 and <= 4 &&
            abi.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 };
        if (ChosenCalls.TryGetValue(call, out var chosen)) return chosen.Shift == 0 && Scalar(chosen.Abi);
        if (OriginalStackDescriptorAbi(call, target) is { } exact) return Scalar(exact);
        var candidates = target.Methods.Select(m => _p.Abi.For(m, [], []))
            .Concat(target.Insts.Select(i => _p.Abi.For(i))).ToArray();
        return candidates.Length > 0 && candidates.All(Scalar);
    }

}
