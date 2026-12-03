using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A managed reference loaded from a known typed field is the referenced
    // object, not the address of the local that stored that reference. Pointer
    // and byref loads deliberately do not satisfy this boundary.
    private bool IsLoadedManagedReference(Node value) =>
        value.Op == Op.Load && value.Type.Bytes() == _ptr &&
        Peek(value) is SVal loaded && IsReference(loaded.Type);

    private bool KnownStackCallAvoidsPadding(Node call, int input, int at, IReadOnlyList<long> padding)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            input < 0 || input >= info.Slots.Count) return false;
        ArgSlot slot = info.Slots[input];
        var target = _p.Resolve(info.Target);
        if (target.Helper != null)
            return _p.ShapeOf(info.Target)?.Slots is { } used && !used.Contains(slot);
        if (!target.IsManaged) return false;
        int position = _p.Abi.Regs.IntPositionOfSlot(slot);
        if (position < 0) return false;
        bool any = false;
        bool Safe(MethodAbi abi)
        {
            if (!abi.Known) return false;
            any = true;
            foreach (AbiParam parameter in abi.Params)
            {
                if (parameter.Pass is PassKind.Float or PassKind.FloatAggregate && !_p.Abi.Regs.SharedPositions) continue;
                if (position < parameter.Position || position >= parameter.Position + parameter.Count) continue;
                if (position != parameter.Position || TypedStackParameterExtent(parameter) is not int extent ||
                    padding.Any(p => p >= at && p < (long)at + extent)) return false;
            }
            return true;
        }
        foreach (MethodDef method in target.Methods)
            if (!Safe(_p.Abi.For(method, [], []))) return false;
        foreach (MethodInst instance in target.Insts)
            if (!Safe(_p.Abi.For(instance))) return false;
        return any;
    }
}
