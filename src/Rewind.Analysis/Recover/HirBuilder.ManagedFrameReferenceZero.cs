using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private ManagedStoreBarrierProof.Witness? RecordManagedFrameReferenceZeroStore(Node store,
        HAssign assignment, ManagedStoreBarrierProof.Witness? previous)
    {
        if (previous is not { FrameLocalReferenceStore: { } reference, AllocatedSource: null } ||
            assignment.Target is not HLocal local || local.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 } ||
            store.In.Length != 2 || !IsFrameAddress(store.In[0], out int offset) ||
            offset != (long)reference.Offset + 8) return null;
        bool raw = _rawCells.TryGetValue(offset, out int width) && width == 8;
        bool Bound()
        {
            var again = RecordManagedFrameReferenceStore(reference.Store, reference.Assignment);
            return again is { AllocatedSource: null, FrameLocalReferenceStore: { } original } &&
                ReferenceEquals(original.Variable, reference.Variable) && ReferenceEquals(original.Stack, reference.Stack) &&
                original.Offset == reference.Offset && ExactFrameZeroCell(offset, local.Variable, raw);
        }
        var proof = ManagedRetainedReferenceStoreBarrierProof.RecordFrameZero(reference, store, assignment, _cur, Bound);
        return proof == null ? null : new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { FrameReferenceZeroStore = proof };
    }

    // The numeric lane is never used to prove a GC slot. In the raw case it is only
    // the existing, single 8-byte mixed-width cell, written fully with the retained 0L.
    private bool ExactFrameZeroCell(int offset, HVar variable, bool raw)
    {
        if (offset >= 0 || (offset & 7) != 0 || !variable.AddressTaken ||
            variable.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I8 } type ||
            FrameConflicts.Any(at => at >= offset && at < (long)offset + 8) ||
            ScalarSlotConflicts.Any(at => at >= offset && at < (long)offset + 8) ||
            !_frameVars.TryGetValue((offset, type.Key), out HVar? owner) || !ReferenceEquals(owner, variable)) return false;
        long end = (long)offset + 8;
        if (raw)
        {
            if (!_rawCells.TryGetValue(offset, out int width) || width != 8 || _frameTypes.ContainsKey(offset)) return false;
        }
        else if (!_frameTypes.TryGetValue(offset, out TypeSig? frameType) || !ReferenceEquals(frameType, type) ||
            FrameObjectAt(offset) != offset || FrameObjectAt(offset + 7) != offset) return false;
        foreach (var (other, otherType) in _frameTypes)
        {
            if (!raw && other == offset || other >= end) continue;
            var size = _p.Layouts.SizeOf(otherType);
            if (!size.Known || (long)other + Math.Max(1, size.Size) > offset) return false;
        }
        foreach (var cell in _rawCells)
            if (!(raw && cell.Key == offset && cell.Value == 8) &&
                cell.Key < end && offset < (long)cell.Key + cell.Value) return false;
        foreach (var entry in _frameVars)
        {
            if (entry.Key == (offset, type.Key) && ReferenceEquals(entry.Value, variable)) continue;
            if (entry.Key.Offset >= end) continue;
            var size = _p.Layouts.SizeOf(entry.Value.Type);
            if (!size.Known || (long)entry.Key.Offset + Math.Max(1, size.Size) > offset) return false;
        }
        return true;
    }
}
