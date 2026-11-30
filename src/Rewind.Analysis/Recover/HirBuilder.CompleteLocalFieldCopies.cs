using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Adapted from PAP 3057a46 BlockLayouts.LocalBlockParts/TryEmitFrameCopy:
    // a hidden result buffer is SRef(HLocal), while its complete fields can be
    // separately declared frame values. Keep each field opaque (including its
    // private storage), and capture all sources before any destination write.
    // Unlike that branch's general propagation, this route never infers a type
    // or creates a larger owner. Both ends must already name identical values.
    private bool TryEmitCompleteLocalFieldCopy(Node toAddress, Node fromAddress, int size, ulong address)
    {
        if (size is <= 0 or > 1048576) return false;
        bool toFrame = IsFrameAddress(toAddress, out int to), fromFrame = IsFrameAddress(fromAddress, out int from);
        if (toFrame == fromFrame) return false;
        int frame = toFrame ? to : from;
        long end = (long)frame + size;
        if (end > int.MaxValue) return false;
        AddressParts local = Decompose(toFrame ? fromAddress : toAddress);
        if (local.Index != null || local.Offset < 0 || local.Offset > int.MaxValue ||
            local.BaseSem is not SRef { Location: HLocal owner } reference ||
            owner.Type?.Key != reference.Type.Key || _frameVars.Values.Contains(owner.Variable) ||
            !IsStructType(reference.Type) || Open(reference.Type)) return false;
        TypeLayout layout = _p.Layouts.Of(reference.Type);
        if (WholePublicFieldRange(layout, (int)local.Offset, size) is not { Length: > 1 and <= 256 } fields) return false;
        var plan = new List<(int Start, FieldSlot Field)>();
        foreach (FieldSlot field in fields)
        {
            long at = (long)frame + field.Offset - local.Offset;
            if (at < int.MinValue || at + field.Size > int.MaxValue || Open(field.Type) ||
                !IsFixedNativeStorage(field.Type) ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true, Size: > 0 } extent || extent.Size != field.Size ||
                !_frameTypes.TryGetValue((int)at, out TypeSig? held) || held.Key != field.Type.Key) return false;
            plan.Add(((int)at, field));
        }
        bool ExactView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= frame) return true;
            return plan.Any(p => p.Start == at && p.Field.Type.Key == type.Key && p.Field.Size == extent.Size);
        }
        // Contradictory, crossing, raw and boxed views cannot borrow this typed
        // copy. No frame facts are changed, including on a rejected candidate.
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            if (views.Any(p => !ExactView(p.Key, p.Value))) return false;
        if (_frameVars.Any(p => !ExactView(p.Key.Offset, p.Value.Type)) ||
            _rawCells.Any(p => p.Value <= 0 || p.Key < end && frame < (long)p.Key + p.Value) ||
            _stackBuffers.Any(p => p.Key < end && frame < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < end && frame < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) return false;
        var targets = new HExpr[plan.Count];
        var sources = new HExpr[plan.Count];
        for (int i = 0; i < plan.Count; i++)
        {
            var part = plan[i]; TypeSig type = part.Field.Type;
            HExpr frameValue = new HLocal(FrameVar(part.Start, type)) { Type = type };
            HExpr member = new HField { Object = owner, Field = part.Field.Field, DeclaringType = reference.Type, Type = type };
            targets[i] = toFrame ? frameValue : member;
            sources[i] = toFrame ? member : frameValue;
        }
        var snapshots = new HVar[plan.Count];
        for (int i = 0; i < plan.Count; i++)
        {
            snapshots[i] = _h.NewLocal(plan[i].Field.Type, "copy");
            Emit(new HAssign(new HLocal(snapshots[i]) { Type = snapshots[i].Type }, sources[i]), address);
        }
        for (int i = 0; i < plan.Count; i++)
            Emit(new HAssign(targets[i], new HLocal(snapshots[i]) { Type = snapshots[i].Type }), address);
        return true;
    }
}
