using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Observe the already retained producer and stores. Do not resolve a new place,
    // vote a frame type, evaluate a source again, or change the aggregate lowering.
    private bool CanElideManagedPairedReturnStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (CanElideManagedPairedReturnThisStoreBarrier(call, address, managedVoid)) return true;
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || address == null ||
            call.Block is not { } block || !ReferenceEquals(block, _block) ||
            _cur.Statements.Count < 3 ||
            _cur.Statements[^2] is not HAssign { Target: HField lowField } lowWrite ||
            _cur.Statements[^1] is not HAssign { Target: HField highField } highWrite ||
            !ManagedPairedReturnStoreBarrierProof.FindStores(call, out Node? lowStore, out Node? highStore) ||
            lowStore == null || highStore == null ||
            !_pairedAggregateResults.TryGetValue((lowStore.In[1], highStore.In[1]), out PairedAggregateResult? result) ||
            !ReferenceEquals(result.Block, _cur) ||
            !ReferenceEquals(_cur.Statements[^3], result.Assignment) ||
            result.Assignment.Value is not HCall invocation ||
            !PairedAggregateLayout(result.Type, out _, out _) ||
            lowField.Object is not { Type: { } storedType } container || storedType.Key != result.Type.Key)
            return false;

        HExpr root = container;
        for (int depth = 0; depth < 12 && root is HField { Object: { } parent }; depth++) root = parent;
        if (root is not HLocal owner || !owner.Variable.AddressTaken ||
            !IsFrameAddress(lowStore.In[0], out int lowAt) || !IsFrameAddress(highStore.In[0], out int highAt) ||
            FrameObjectAt(lowAt) is not int frame || FrameObjectAt(highAt) != frame ||
            FrameConflicts.Contains(frame) || FrameConflicts.Contains(lowAt) || FrameConflicts.Contains(highAt) ||
            !_frameTypes.TryGetValue(frame, out TypeSig? frameType) ||
            owner.Type?.Key != frameType.Key || owner.Variable.Type.Key != frameType.Key ||
            !_frameVars.TryGetValue((frame, frameType.Key), out HVar? variable) ||
            !ReferenceEquals(variable, owner.Variable) ||
            !ManagedPairedReturnFrameOwnerIsUnique(frame, frameType, lowAt) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return false;

        TypeSig[] classArguments = invocation.DeclaringType is GenericInstSig generic ? generic.Arguments : [];
        var abi = _p.Abi.For(invocation.Method, classArguments, invocation.MethodArguments);
        var proof = new ManagedPairedReturnStoreBarrierProof.Evidence(result.Call, result.Assignment,
            invocation, result.Value, result.Type, abi, lowStore, highStore, lowWrite, highWrite,
            owner, stack, frame, _p.Layouts, _m.Sigs, _fn.Blocks);
        return ManagedPairedReturnStoreBarrierProof.CanElide(proof, call, address, _cur, managedVoid, IsUsed);
    }

    private bool ManagedPairedReturnFrameOwnerIsUnique(int frame, TypeSig type, int at)
    {
        long end = (long)at + 16;
        if (FrameConflicts.Any(offset => offset >= at && offset < end) ||
            _frameVars.Any(entry => entry.Key.Item1 == frame && entry.Key.Item2 != type.Key)) return false;
        foreach (var (other, otherType) in _frameTypes)
        {
            if (other == frame || other >= end) continue;
            var size = _p.Layouts.SizeOf(otherType);
            // An unknown extent is not evidence that a previous frame object ends
            // before this one. An overlap is rejected regardless of dictionary order.
            if (!size.Known || (long)other + Math.Max(1, size.Size) > at) return false;
        }
        return true;
    }
}
