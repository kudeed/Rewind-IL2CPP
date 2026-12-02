using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitManagedStackPieceFill(PieceFill fill)
    {
        // This is a barrier-consumption rule, not a new general stack-value lowering.
        // In particular, do not introduce an early whole-value default when no barrier
        // will consume it: that changes the input to later partial-value/copy folding.
        Node? consumer = ManagedStackFillConsumer(fill);
        if (consumer == null) return false;
        if (fill.Members.Count is < 2 or > 128 || fill.Size is <= 8 or > 512 ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) ||
            !IsFrameAddress(fill.To, out int offset) || FrameConflicts.Contains(offset) ||
            !_frameTypes.TryGetValue(offset, out TypeSig? type) || type.ContainsGenericParameter ||
            FrameObjectAt(offset) != offset ||
            BlockPlace(fill.To, fill.Size, null) is not PLocation { Location: HLocal local } whole ||
            whole.Type.Key != type.Key || !_frameVars.TryGetValue((offset, type.Key), out HVar? variable) ||
            !ReferenceEquals(local.Variable, variable)) return false;
        var assignment = new HAssign(local, DefaultOf(type));
        ManagedStackFillBarrierProof.Witness? proof = ManagedStackFillBarrierProof.Record(
            fill.Members, assignment, stack, offset, fill.Size, _p.Layouts, _m.Sigs, _ptr);
        bool managedVoid = _abi.Return == ReturnKind.Void &&
            _method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Void };
        if (proof == null || !ManagedStackFillBarrierProof.CanConsumeNative(
                proof, consumer, IntAt(consumer, 0), managedVoid, IsUsed)) return false;
        Emit(assignment, fill.Address);
        if (_cur.Statements.Count == 0 || !ReferenceEquals(_cur.Statements[^1], assignment))
        {
            _managedStoreBarrier = null;
            return true; // The fill was handled; do not emit its pieces a second time.
        }
        Node last = fill.Members[^1];
        _managedStoreBarrier = new(last, last.In[0], last.In[1], assignment, assignment.Target, assignment.Value)
            { StackFill = proof };
        return true;
    }

    private Node? ManagedStackFillConsumer(PieceFill fill)
    {
        if (fill.Members.Count == 0 || fill.Members[^1].Block is not { } block) return null;
        int last = block.Nodes.IndexOf(fill.Members[^1]);
        if (last < 0) return null;
        for (int i = last + 1; i < block.Nodes.Count; i++)
        {
            Node node = block.Nodes[i];
            if (node.Dead || !node.IsEffect) continue;
            if (node.Op is not (Op.Call or Op.TailCall) ||
                node.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info) return null;
            var target = _p.Resolve(info.Target);
            return !target.IsManaged && target.Helper is
                { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true } ? node : null;
        }
        return null;
    }
}
