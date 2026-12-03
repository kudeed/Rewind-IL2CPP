using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Lane = Rewind.Analysis.Recover.ManagedRegisterAggregateCopyBarrierProof.Lane;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly List<Lane> _managedRegisterAggregateCopyLanes = [];

    private bool RecordManagedRegisterAggregateCopy(Node store, int firstStatement)
    {
        Lane? lane = ManagedRegisterAggregateCopyBarrierProof.Capture(store,
            _cur.Statements.Skip(firstStatement).ToArray());
        if (lane == null || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android)
        {
            _managedRegisterAggregateCopyLanes.Clear();
            return false;
        }
        if (_managedRegisterAggregateCopyLanes.Count != 0 &&
            (!ReferenceEquals(_managedRegisterAggregateCopyLanes[^1].Store.Block, store.Block) ||
             !ReferenceEquals(_managedRegisterAggregateCopyLanes[^1].Projection.In[0], lane.Projection.In[0])))
            _managedRegisterAggregateCopyLanes.Clear();
        _managedRegisterAggregateCopyLanes.Add(lane);
        if (_managedRegisterAggregateCopyLanes.Count > 2) _managedRegisterAggregateCopyLanes.RemoveAt(0);
        if (_managedRegisterAggregateCopyLanes.Count != 2) return false;
        Lane[] lanes = _managedRegisterAggregateCopyLanes.ToArray();
        var writes = lanes.SelectMany(l => l.Writes).ToArray();
        if (writes.Length == 0) return false;
        HExpr source = writes[0].Value;
        for (int depth = 0; depth < 12 && source is HField { Object: { } receiver }; depth++) source = receiver;
        if (source is not HLocal snapshot || snapshot.Type == null || snapshot.Variable.Type != snapshot.Type ||
            !_h.Locals.Contains(snapshot.Variable) || _frameVars.Values.Contains(snapshot.Variable)) return false;
        HExpr target = writes[0].Target, root = target;
        for (int depth = 0; depth < 12 && root is HField { Object: { } receiver }; depth++) root = receiver;
        if (root is not HLocal owner || !IsFrameAddress(store.In[0], out int storedAt) ||
            FrameObjectAt(storedAt) is not int frame || !ExactCopyFrameOwner(frame, owner, out TypeSig ownerType))
            return false;
        // Locate the already emitted aggregate destination; do not manufacture
        // a field view, change a frame vote or turn loose bits into a typed local.
        for (int depth = 0; depth < 12 && target.Type != snapshot.Type &&
            target is HField { Object: { } receiver }; depth++) target = receiver;
        if (target.Type != snapshot.Type) return false;
        Node producer = lanes[0].Projection.In[0];
        HAssign[] definitions = _cur.Statements.OfType<HAssign>().Where(a =>
            a.Target is HLocal local && ReferenceEquals(local.Variable, snapshot.Variable)).ToArray();
        if (definitions.Length != 1 || definitions[0].Address != producer.Addr ||
            definitions[0].Value is not HCall invocation ||
            !ChosenCalls.TryGetValue(producer, out var chosen) ||
            !ExactWholeAggregateMethod(producer, invocation.Method, chosen.Abi) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return false;
        var sourceAbi = chosen.Abi;
        HAssign definition = definitions[0];
        bool Bound() =>
            _h.Locals.Contains(snapshot.Variable) && !_frameVars.Values.Contains(snapshot.Variable) &&
            ChosenCalls.TryGetValue(producer, out var current) &&
            ReferenceEquals(current.Abi, sourceAbi) && ReferenceEquals(current.Method, invocation.Method) &&
            ExactWholeAggregateMethod(producer, invocation.Method, sourceAbi) &&
            ExactCopyFrameOwner(frame, owner, out TypeSig freshOwner) && freshOwner == ownerType &&
            lanes.All(part => IsFrameAddress(part.Address, out int at) &&
                FrameObjectAt(at) == frame && FrameObjectAt(at + 7) == frame);

        var proof = ManagedRegisterAggregateCopyBarrierProof.Record(lanes, definition, invocation,
            snapshot.Variable, owner, target, stack, frame, _cur, _hblock.Values.ToArray(),
            _fn, sourceAbi, _p.Layouts, _m.Sigs, Bound);
        if (proof == null) return false;
        var last = writes[^1];
        _managedStoreBarrier = new(store, store.In[0], store.In[1],
            last.Assignment, last.Target, last.Value) { RegisterAggregateCopy = proof };
        _managedRegisterAggregateCopyLanes.Clear();
        return true;
    }
}
