using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitManagedStackMemset(Node call, BlockOp fill)
    {
        if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            _p.Helpers.KindAt(info.Target) != HelperKind.Memset ||
            fill.IsCopy || fill.Bytes is <= 8 or > 512 || !fill.Operand.IsConstValue(0) ||
            ManagedStackFillConsumer(call) is not { } consumer ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) ||
            !IsFrameAddress(fill.Destination, out int offset) ||
            FrameConflicts.Any(o => o >= offset && o < (long)offset + fill.Bytes) ||
            !_frameTypes.TryGetValue(offset, out TypeSig? type) || type.ContainsGenericParameter ||
            FrameObjectAt(offset) != offset ||
            BlockPlace(fill.Destination, fill.Bytes, null) is not PLocation { Location: HLocal local } whole ||
            whole.Type.Key != type.Key ||
            !_frameVars.TryGetValue((offset, type.Key), out HVar? variable) ||
            !ReferenceEquals(local.Variable, variable))
            return false;

        var assignment = new HAssign(local, DefaultOf(type));
        ManagedStackFillBarrierProof.Witness? proof = ManagedStackFillBarrierProof.RecordMemset(
            call, fill, assignment, stack, offset, fill.Bytes, _p.Layouts, _m.Sigs, _ptr, _p.Helpers);
        bool managedVoid = _abi.Return == ReturnKind.Void &&
            _method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Void };
        if (proof == null || !ManagedStackFillBarrierProof.CanConsumeNative(
                proof, consumer, IntAt(consumer, 0), managedVoid, IsUsed)) return false;

        Emit(assignment, call.Addr);
        if (_cur.Statements.Count == 0 || !ReferenceEquals(_cur.Statements[^1], assignment))
        {
            _managedStoreBarrier = null;
            return true;
        }
        _managedStoreBarrier = new(call, fill.Destination, fill.Operand, assignment,
            assignment.Target, assignment.Value) { StackFill = proof };
        return true;
    }

    private bool TryEmitManagedStackPieceFill(PieceFill fill)
    {
        // This is a barrier-consumption rule, not a new general stack-value lowering.
        // In particular, do not introduce an early whole-value default when no barrier
        // will consume it: that changes the input to later partial-value/copy folding.
        Node? consumer = fill.Members.Count != 0 ? ManagedStackFillConsumer(fill.Members[^1]) : null;
        if (consumer == null) return false;
        if (fill.Members.Count is < 2 or > 128 || fill.Size is <= 8 or > 512 ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) ||
            !IsFrameAddress(fill.To, out int offset) || FrameConflicts.Contains(offset) ||
            !_frameTypes.TryGetValue(offset, out TypeSig? type) || Open(type) ||
            type.ContainsGenericParameter && (_m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
                _m.Image.Os != Rewind.Binary.TargetOs.Android ||
                FrameConflicts.Any(o => o >= offset && o < (long)offset + fill.Size) ||
                _frameTypes.Any(p => p.Key != offset && p.Key < (long)offset + fill.Size &&
                    (!_p.Layouts.SizeOf(p.Value).Known ||
                     (long)p.Key + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size) > offset))) ||
            FrameObjectAt(offset) != offset ||
            BlockPlace(fill.To, fill.Size, null) is not PLocation { Location: HLocal local } whole ||
            whole.Type.Key != type.Key || !_frameVars.TryGetValue((offset, type.Key), out HVar? variable) ||
            !ReferenceEquals(local.Variable, variable)) return false;
        var assignment = new HAssign(local, DefaultOf(type));
        ManagedStackFillBarrierProof.Witness? proof = ManagedStackFillBarrierProof.Record(
            fill.Members, assignment, stack, offset, fill.Size, _p.Layouts, _m.Sigs, _ptr,
            type.ContainsGenericParameter ? _method : null, type.ContainsGenericParameter ? _fn : null);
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

    private Node? ManagedStackFillConsumer(Node lastEffect)
    {
        if (lastEffect.Block is not { } block) return null;
        int last = block.Nodes.IndexOf(lastEffect);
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
