using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A copied prefix can contain several complete original fields, each of
    // which already exists as its own typed frame value. Preserve those whole
    // values (including FixedList storage) rather than copying native bytes over
    // a target runtime's potentially different container representation.
    private bool TryEmitNativeArrayPrefixFields(Node destination, Node source, int size, ulong address)
    {
        if (size is <= 0 or > 65536 || !IsFrameAddress(source, out int frame) ||
            IsFrameAddress(destination, out _) ||
            Decompose(destination) is not { Index: null, Offset: 0, BaseSem: SVal { Expr: HLocal pointer } } ||
            pointer.Variable.AddressTaken || _frameVars.Values.Contains(pointer.Variable) ||
            RunOf(NativeArrayElementBlockPlace(destination, size)) is not { Offset: 0 } run ||
            WholePublicFieldRange(_p.Layouts.Of(run.Type), 0, size) is not { Length: > 1 and <= 256 } fields)
            return false;
        long end = (long)frame + size;
        var plan = new List<(FieldSlot Field, HVar Source)>();
        foreach (FieldSlot field in fields)
        {
            long at = (long)frame + field.Offset;
            if (at < int.MinValue || at > int.MaxValue || Open(field.Type) || !IsFixedNativeStorage(field.Type) ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true, Size: > 0 } extent || extent.Size != field.Size ||
                !_frameTypes.TryGetValue((int)at, out TypeSig? recorded) || recorded.Key != field.Type.Key ||
                !_frameVars.TryGetValue(((int)at, field.Type.Key), out HVar? value) || value == null ||
                value.Type.Key != field.Type.Key) return false;
            plan.Add((field, value));
        }
        bool ExactView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= frame) return true;
            return plan.Any(p => at == (long)frame + p.Field.Offset &&
                p.Field.Type.Key == type.Key && p.Field.Size == extent.Size);
        }
        if (_frameTypes.Any(p => !ExactView(p.Key, p.Value)) ||
            RefinedFrameTypes.Any(p => !ExactView(p.Key, p.Value)) ||
            _frameVars.Any(p => !ExactView(p.Key.Offset, p.Value.Type)) ||
            _rawCells.Any(p => p.Value <= 0 || p.Key < end && frame < (long)p.Key + p.Value) ||
            _stackBuffers.Any(p => p.Key < end && frame < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < end && frame < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size))) return false;
        // No writes occur until every source field has been captured. The
        // original pointer is an existing non-address-taken value snapshot.
        var snapshots = new HVar[plan.Count];
        for (int i = 0; i < plan.Count; i++)
        {
            var part = plan[i]; snapshots[i] = _h.NewLocal(part.Field.Type, "copy");
            Emit(new HAssign(new HLocal(snapshots[i]) { Type = part.Field.Type },
                new HLocal(part.Source) { Type = part.Field.Type }), address);
        }
        for (int i = 0; i < plan.Count; i++)
        {
            var part = plan[i];
            Emit(new HAssign(new HField { Object = run.Owner, Field = part.Field.Field,
                DeclaringType = run.Type, Type = part.Field.Type },
                new HLocal(snapshots[i]) { Type = part.Field.Type }), address);
        }
        return true;
    }
}
