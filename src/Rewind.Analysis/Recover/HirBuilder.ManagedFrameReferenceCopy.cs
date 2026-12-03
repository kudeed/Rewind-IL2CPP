using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private ManagedStoreBarrierProof.Witness? RecordManagedFrameReferenceCopy(Node store, HAssign assignment)
    {
        if (!_building || _peeking != 0 || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            store.Block is not { } block || _cur.Statements.Count < 3 ||
            !ReferenceEquals(_cur.Statements[^1], assignment) ||
            _cur.Statements[^3] is not HAssign firstAssignment ||
            _cur.Statements[^2] is not HAssign secondAssignment ||
            firstAssignment.Value is not HField { Object: HLocal source } firstField ||
            secondAssignment.Value is not HLocal secondValue ||
            assignment.Value is not HConv { Kind: HConvKind.U8,
                Operand: HConv { Kind: HConvKind.U2, Operand: HLocal tailValue } } tailBits ||
            !_hblock.TryGetValue(block, out HBlock? current) || !ReferenceEquals(current, _cur)) return null;
        int last = block.Nodes.IndexOf(store);
        if (last < 0) return null;
        Node[] previous = block.Nodes.Take(last).Where(n => !n.Dead && n.IsEffect).TakeLast(2).ToArray();
        if (previous.Length != 2 || previous.Any(n => n.Op != Op.Store || n.In.Length != 2) ||
            previous[0].Addr != firstAssignment.Address || previous[1].Addr != secondAssignment.Address ||
            previous[0].In[1] is not { Op: Op.Load, In.Length: 1 } firstLoad ||
            previous[1].In[1] is not { Op: Op.Load, In.Length: 1 } secondLoad ||
            store.In.Length != 2 || store.In[1] is not { Op: Op.Load, In.Length: 1 } tailLoad ||
            !IsFrameAddress(firstLoad.In[0], out int sourceOffset)) return null;

        var first = RecordManagedFrameReferenceStore(previous[0], firstAssignment);
        var second = RecordManagedFrameReferenceStore(previous[1], secondAssignment);
        if (first is not { FrameLocalReferenceStore: { SourceLane: null } firstReference, AllocatedSource: null } ||
            second is not { FrameLocalReferenceStore: { SourceLane: null } secondReference, AllocatedSource: null } ||
            FrameCopySnapshot(secondValue, secondLoad) is not { } secondSnapshot ||
            FrameCopySnapshot(tailValue, tailLoad, partsShort: true) is not { } tailSnapshot ||
            FrameCopySemantic(firstLoad, firstField, 8) is not { } firstBinding ||
            FrameCopySemantic(secondLoad, secondValue, 8) is not { } secondBinding ||
            FrameCopySemantic(tailLoad, tailValue, 2, tailBits) is not { } tailBinding) return null;
        HBlock hir = _cur;
        bool Bound()
        {
            var a = RecordManagedFrameReferenceStore(previous[0], firstAssignment);
            var b = RecordManagedFrameReferenceStore(previous[1], secondAssignment);
            return _hblock.TryGetValue(block, out HBlock? now) && ReferenceEquals(now, hir) &&
                ReferenceEquals(_cur, hir) && firstBinding() && secondBinding() && tailBinding() &&
                FrameObjectAt(sourceOffset) == sourceOffset && FrameObjectAt(sourceOffset + 23) == sourceOffset &&
                a is { AllocatedSource: null, FrameLocalReferenceStore: { SourceLane: null } one } &&
                b is { AllocatedSource: null, FrameLocalReferenceStore: { SourceLane: null } two } &&
                ReferenceEquals(one.Variable, firstReference.Variable) && ReferenceEquals(two.Variable, secondReference.Variable) &&
                one.Offset == firstReference.Offset && two.Offset == secondReference.Offset &&
                SnapshotCurrent(secondSnapshot, secondLoad) && SnapshotCurrent(tailSnapshot, tailLoad, partsShort: true);
        }
        var state = new ManagedFrameSingleReferenceCopyBarrierProof.FrameState(
            _frameTypes, _frameVars, _rawCells, FrameConflicts, ScalarSlotConflicts);
        var proof = ManagedRetainedReferenceStoreBarrierProof.RecordFrameCopy(firstReference, secondReference,
            store, assignment, source, sourceOffset,
            [firstField, secondSnapshot.Field, tailSnapshot.Field], [secondSnapshot, tailSnapshot],
            hir, state, _m, Bound);
        return proof == null ? null : new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { FrameReferenceCopyStore = proof };
    }

    private ManagedRetainedReferenceStoreBarrierProof.FrameCopySnapshot? FrameCopySnapshot(HLocal local, Node load, bool partsShort = false)
    {
        if (local.Variable.AddressTaken) return null;
        HAssign[] definitions = _h.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HLocal target && ReferenceEquals(target.Variable, local.Variable)).ToArray();
        if (_fieldTemps.TryGetValue(local.Variable, out HField? field))
            return definitions.Length == 1 && ReferenceEquals(definitions[0].Value, field)
                ? new(local, field, definitions[0]) : null;
        return partsShort && _sem.TryGetValue(load, out Sem? value) && value is SParts parts
            ? ManagedRetainedReferenceStoreBarrierProof.CaptureFrameCopyPartsSnapshot(parts, local, load, definitions, _m.Sigs)
            : null;
    }

    private bool SnapshotCurrent(ManagedRetainedReferenceStoreBarrierProof.FrameCopySnapshot snapshot, Node load, bool partsShort = false)
    {
        var current = FrameCopySnapshot(snapshot.Local, load, partsShort);
        return current != null && ReferenceEquals(current.Field, snapshot.Field) &&
            ReferenceEquals(current.Definition, snapshot.Definition);
    }

    private Func<bool>? FrameCopySemantic(Node load, HExpr leaf, int width, HExpr? numeric = null)
    {
        if (!_sem.TryGetValue(load, out Sem? original)) return null;
        if (original is SVal value &&
            (ReferenceEquals(value.Expr, leaf) || numeric != null && ReferenceEquals(value.Expr, numeric)))
        {
            HExpr expression = value.Expr;
            return () => _sem.TryGetValue(load, out Sem? again) && ReferenceEquals(again, original) &&
                ReferenceEquals(value.Expr, expression);
        }
        if (original is not SParts { Size: 8 } parts || parts.Parts.Count != 1 ||
            parts.Parts[0] is not { Offset: 0 } part || part.Size != width || !ReferenceEquals(part.Value, leaf))
            return null;
        var list = parts.Parts;
        return () => _sem.TryGetValue(load, out Sem? again) && ReferenceEquals(again, original) &&
            parts.Size == 8 && ReferenceEquals(parts.Parts, list) && list.Count == 1 && list[0] == part;
    }
}
