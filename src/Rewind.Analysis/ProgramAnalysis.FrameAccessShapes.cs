using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Model;

namespace Rewind.Analysis;

public sealed partial class ProgramAnalysis
{
    // The same closed ABI object extents used by stack promotion, exposed as
    // optional machine-call facts. Missing or disagreeing metadata stays unknown.
    private Dictionary<ArgSlot, int>? FramePointeesFrom(MethodAbi abi, CallShape shape)
    {
        if (!abi.Known || shape.Slots == null || Abi.Regs.SharedPositions) return null;
        var result = shape.Slots.Distinct().ToDictionary(slot => slot, _ => 0);
        foreach (AbiParam parameter in abi.Params)
        {
            TypeSig? objectType = parameter.Role == ParamRole.ReturnBuffer ? abi.ReturnType :
                parameter.Pass == PassKind.Indirect ? parameter.Type :
                parameter.Type is ByRefSig byRef ? byRef.ElementType :
                parameter.Role == ParamRole.This && parameter.Type?.Definition is { IsValueType: true }
                    ? parameter.Type : null;
            if (objectType == null)
            {
                if (parameter.Type is PointerSig || parameter.Type is PrimitiveSig
                    { Element: Rewind.Runtime.Il2CppTypeEnum.I or Rewind.Runtime.Il2CppTypeEnum.U })
                {
                    ArgSlot raw = Abi.Regs.IsStackPosition(parameter.Position)
                        ? new ArgSlot(ArgSlotKind.Stack, Abi.Regs.StackSlotOf(parameter.Position))
                        : new ArgSlot(ArgSlotKind.IntReg, Abi.Regs.IntRegisterOf(parameter.Position));
                    if (!result.ContainsKey(raw)) return null;
                    result[raw] = -1;
                }
                continue;
            }
            var (size, _, known) = Layouts.SizeOf(objectType);
            if (!known || size is <= 0 or > 0x100000) return null;
            if (parameter.Pass == PassKind.Indirect && parameter.Size != size ||
                parameter.Role == ParamRole.ReturnBuffer && abi.ReturnSize != size) return null;
            ArgSlot slot = Abi.Regs.IsStackPosition(parameter.Position)
                ? new ArgSlot(ArgSlotKind.Stack, Abi.Regs.StackSlotOf(parameter.Position))
                : new ArgSlot(ArgSlotKind.IntReg, Abi.Regs.IntRegisterOf(parameter.Position));
            if (!result.ContainsKey(slot)) return null;
            result[slot] = size;
        }
        return result;
    }

    private static Dictionary<ArgSlot, int>? UnionFramePointees(Dictionary<ArgSlot, int>? a, Dictionary<ArgSlot, int>? b)
    {
        if (a == null || b == null || a.Count != b.Count || a.Keys.Any(slot => !b.ContainsKey(slot))) return null;
        var result = new Dictionary<ArgSlot, int>();
        foreach (var (slot, extent) in a)
        {
            int other = b[slot];
            if (extent < 0 || other < 0 || (extent == 0) != (other == 0)) result[slot] = -1;
            else result[slot] = Math.Max(extent, other);
        }
        return result;
    }
}
