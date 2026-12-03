using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // An eight-byte value copy is not a PieceCopy (that grouping starts above
    // sixteen bytes). Observe its already retained typed assignment directly.
    private bool RecordManagedClosedFrameSingleCopy(Node store, int firstStatement)
    {
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            _m.Image.Os != Rewind.Binary.TargetOs.Android ||
            store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } block } ||
            store.In[1] is not { Op: Op.Load, Dead: false, Aux: null, Type: VT.I64, In.Length: 1 } load ||
            !ReferenceEquals(load.Block, block) ||
            _cur.Statements.Count != firstStatement + 1 ||
            _cur.Statements[firstStatement] is not HAssign
                { Target: HField { Object: HLocal owner } target, Value: HLocal source } assignment ||
            !IsFrameAddress(load.In[0], out int sourceOffset) ||
            FrameObjectAt(sourceOffset) != sourceOffset ||
            !IsFrameAddress(store.In[0], out int targetAt) ||
            FrameObjectAt(targetAt) is not int destinationOffset ||
            !ExactCopyFrameOwner(sourceOffset, source, out TypeSig sourceType) ||
            !ExactCopyFrameOwner(destinationOffset, owner, out _) ||
            target.Type?.Key != sourceType.Key ||
            _p.Layouts.SizeOf(sourceType) is not { Known: true, Size: 8 } ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return false;
        int first = block.Nodes.IndexOf(load), last = block.Nodes.IndexOf(store);
        if (first < 0 || last <= first) return false;
        var gaps = new List<ManagedClosedAggregateCopyBarrierProof.ScalarGap>();
        for (int i = first + 1; i < last; i++)
        {
            Node node = block.Nodes[i];
            if (node.Dead || !node.IsEffect) continue;
            if (node is not { Op: Op.Store, Aux: null, In.Length: 2 }) return false;
            HAssign[] retained = _cur.Statements.Take(firstStatement).OfType<HAssign>()
                .Where(a => a.Address == node.Addr).ToArray();
            if (retained.Length != 1 || retained[0].Target is not HField field) return false;
            HAssign scalar = retained[0];
            gaps.Add(new(node, node.In[0], node.In[1], scalar, field, scalar.Value));
        }
        var proof = ManagedClosedAggregateCopyBarrierProof.RecordFrameWhole([load, store], assignment,
            _fn, stack, sourceOffset, destinationOffset, target, owner, source, _p.Layouts, _m.Sigs, _ptr, gaps);
        if (proof == null) return false;
        _managedStoreBarrier = new(store, store.In[0], store.In[1], assignment, target, source)
            { ClosedAggregateCopy = proof };
        return true;
    }
}
