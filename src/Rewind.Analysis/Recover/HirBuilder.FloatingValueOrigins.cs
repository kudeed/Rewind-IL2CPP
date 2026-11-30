using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A native HFA carrier holds original floating values, including two
    // packed float words in an outgoing stack slot. It is not a pointer
    // parameter. The caller still follows SP-derived value arithmetic.
    private bool OriginalFloatingCallInput(Node call, int input)
    {
        if (_m.Image.Arch != CpuArch.Arm64 ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            input < 0 || input >= info.Slots.Count || input >= call.In.Length)
            return false;
        ArgSlot slot = info.Slots[input];
        int position = _fn.Regs.PositionOfSlot(slot);
        if (position < 0 || slot.Kind is not (ArgSlotKind.FloatReg or ArgSlotKind.Stack)) return false;
        int bytes = call.In[input].Type.Bytes();
        if (bytes is not (4 or 8)) return false;
        return OriginalFloatingAbi(call, abi =>
        {
        if (!abi.Known) return false;
        int matches = 0;
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Role != ParamRole.Argument || parameter.Type == null || Open(parameter.Type) ||
                parameter.IsDouble || parameter.Count is < 1 or > 4 ||
                parameter.Pass is not (PassKind.Float or PassKind.FloatAggregate) ||
                parameter.Size != parameter.Count * 4) continue;
            bool covered;
            if (slot.Kind == ArgSlotKind.FloatReg)
                covered = slot.Index % 4 == 0 && bytes == 4 &&
                    !_fn.Regs.IsStackPosition(parameter.Position) &&
                    position >= parameter.Position && position < parameter.Position + parameter.Count;
            else
            {
                long offset = (long)(position - parameter.Position) * 8;
                covered = _fn.Regs.IsStackPosition(parameter.Position) && offset >= 0 &&
                    offset < parameter.Size && bytes >= Math.Min(8L, parameter.Size - offset);
            }
            if (covered) matches++;
        }
        return matches == 1;
        });
    }

    // A projected float return is a value produced by the call, not the
    // address of one of its receivers. Check the original return register
    // and exact closed ABI before ending that dependency walk.
    private bool OriginalFloatingReturn(Node value)
    {
        if (value.Op != Op.Proj || value.Type.Bytes() != 4 || value.In.Length != 1 ||
            value.In[0] is not { Op: Op.Call } call ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null })
            return false;
        return OriginalFloatingAbi(call, abi =>
        {
        if (!abi.Known || abi.ReturnType == null || Open(abi.ReturnType)) return false;
        if (abi.Return == ReturnKind.Float)
            return abi.ReturnSize == 4 && abi.ReturnCount == 1 && value.Imm == CallResult.FloatLane0;
        if (abi.Return != ReturnKind.FloatAggregate || abi.ReturnIsDouble ||
            abi.ReturnCount is < 1 or > 4 || abi.ReturnSize != abi.ReturnCount * 4) return false;
        int member = value.Imm switch
        {
            CallResult.FloatLane0 => 0,
            CallResult.Float1Lane0 => 1,
            CallResult.Float2Lane0 => 2,
            CallResult.Float3Lane0 => 3,
            _ => -1
        };
        return member >= 0 && member < abi.ReturnCount;
        });
    }

    // Whole-function padding checks run before future calls have HIR choices.
    // Resolve only the original direct target/descriptor, without evaluating it.
    // Every unresolved native alias must prove the same floating-value boundary.
    private bool OriginalFloatingAbi(Node call, Func<MethodAbi, bool> accepts)
    {
        if (ChosenCalls.TryGetValue(call, out var chosen))
            return chosen.Shift == 0 && accepts(chosen.Abi);
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info) return false;
        var target = _p.Resolve(info.Target);
        if (!target.IsManaged || target.Helper != null || target.Forwarded) return false;
        if (OriginalStackDescriptorAbi(call, target) is { } exact) return accepts(exact);
        var candidates = target.Methods.Select(method => _p.Abi.For(method, [], []))
            .Concat(target.Insts.Select(instance => _p.Abi.For(instance))).ToArray();
        return candidates.Length > 0 && candidates.All(accepts);
    }
}
