using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A direct stack local is a managed slot only when frame inference already gave
    // it one closed reference type and the complete eight bytes have no competing owner.
    private ManagedStoreBarrierProof.Witness? RecordManagedFrameReferenceStore(Node store, HAssign assignment)
    {
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
            store.In.Length != 2 || assignment.Target is not HLocal local ||
            !IsFrameAddress(store.In[0], out int offset) || FrameObjectAt(offset) != offset ||
            FrameObjectAt(offset + 7) != offset ||
            FrameConflicts.Any(o => o >= offset && o < (long)offset + 8) ||
            ScalarSlotConflicts.Any(o => o >= offset && o < (long)offset + 8) ||
            !_frameTypes.TryGetValue(offset, out TypeSig? type) || !IsReference(type) ||
            local.Type?.Key != type.Key || local.Variable.Type.Key != type.Key ||
            !_frameVars.TryGetValue((offset, type.Key), out HVar? variable) ||
            !ReferenceEquals(local.Variable, variable) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return null;

        // One complete eight-byte typed frame object must own the slot. A neighboring
        // overlapping typed/raw cell makes it a reused lifetime, not a stable reference.
        foreach (var (otherAt, otherType) in _frameTypes)
        {
            if (otherAt == offset || otherAt >= offset + 8) continue;
            var extent = _p.Layouts.SizeOf(otherType);
            if (!extent.Known || (long)otherAt + Math.Max(1, extent.Size) > offset) return null;
        }
        if (_frameVars.Any(p => p.Key.Offset == offset && p.Key.TypeKey != type.Key) ||
            _rawCells.Any(p => p.Key < offset + 8 && offset < (long)p.Key + p.Value)) return null;

        ManagedAggregateReferenceLaneProof.Witness? sourceLane = null;
        if (!RetainedReferenceStoreSource(store, assignment, out HExpr? binding,
            out ManagedAllocatedReferenceSourceProof.Witness? allocated))
        {
            sourceLane = ManagedAggregateReferenceLane(store, assignment);
            if (sourceLane == null) return null;
            binding = sourceLane.Value;
        }
        MethodAbi? callAbi = null;
        if (assignment.Value is HCall invocation)
        {
            if (store.In[1] is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } projection ||
                !ChosenCalls.TryGetValue(projection.In[0], out var chosen) ||
                !ReferenceEquals(chosen.Method, invocation.Method)) return null;
            callAbi = chosen.Abi;
        }
        var proof = ManagedRetainedReferenceStoreBarrierProof.RecordFrameLocal(store, assignment,
            binding!, stack, offset, variable, _fn, _p.Layouts, _m.Sigs, _fn.Blocks, callAbi, sourceLane);
        return proof == null ? null : new ManagedStoreBarrierProof.Witness(
            store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
        {
            FrameLocalReferenceStore = proof,
            AllocatedSource = allocated,
        };
    }

    private ManagedStoreBarrierProof.Witness? RecordManagedRetainedReferenceStore(Node store, HAssign assignment,
        bool independentLayoutOnly = false)
    {
        if (_ptr != 8 || assignment.Target is not HField { Object: { } root } ||
            store.In.Length != 2 ||
            !ManagedRetainedReferenceStoreBarrierProof.TryAddress(store.In[0], out Node nativeRoot, out _) ||
            !RetainedReferenceStoreSource(store, assignment, out HExpr? source,
                out ManagedAllocatedReferenceSourceProof.Witness? allocated)) return null;

        // Inline value fields contribute offsets; a reference-valued receiver is the
        // actual native pointer base, including an already retained field-load result.
        for (int depth = 0; depth < 12 && root.Type is { IsValueType: true } &&
             root is HField { Object: { } owner }; depth++) root = owner;
        HExpr? rootBinding = null;
        long rootOffset = 0;
        if (root.Type is { IsValueType: true })
        {
            if (root is HArg { Index: -1, Type: { } thisType })
            {
                if (_abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8 } receiver ||
                    receiver.Type?.Key != thisType.Key || _fn.Regs.IsStackPosition(receiver.Position)) return null;
                int index = _fn.Regs.IntRegisterOf(receiver.Position);
                if (index < 0 || index >= _fn.Regs.IntArgs.Length ||
                    !_fn.Params.TryGetValue(_fn.Regs.IntArgs[index], out Node? parameter) ||
                    !ReferenceEquals(parameter, nativeRoot)) return null;
                rootBinding = root;
            }
            else if (root is HLocal local)
            {
                if (!IsFrameAddress(store.In[0], out int at) || FrameObjectAt(at) is not int frame ||
                    FrameConflicts.Contains(frame) || FrameConflicts.Any(o => o >= at && o < (long)at + 8) ||
                    !_frameTypes.TryGetValue(frame, out TypeSig? type) || local.Type?.Key != type.Key ||
                    local.Variable.Type.Key != type.Key ||
                    !_frameVars.TryGetValue((frame, type.Key), out HVar? variable) ||
                    !ReferenceEquals(variable, local.Variable) ||
                    _frameVars.Any(p => p.Key.Item1 == frame && p.Key.Item2 != type.Key) ||
                    !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) ||
                    !ReferenceEquals(stack, nativeRoot)) return null;
                foreach (var (otherAt, otherType) in _frameTypes)
                {
                    if (otherAt == frame || otherAt >= (long)at + 8) continue;
                    var extent = _p.Layouts.SizeOf(otherType);
                    if (!extent.Known || (long)otherAt + Math.Max(1, extent.Size) > at) return null;
                }
                rootOffset = frame; rootBinding = root;
            }
        }
        else if (_sem.TryGetValue(nativeRoot, out Sem? semantic))
            rootBinding = semantic switch
            {
                SVal value => value.Expr,
                SNewObject { Constructed: true } allocation => new HLocal(allocation.Variable) { Type = allocation.Type },
                _ => null,
            };
        if (rootBinding == null || independentLayoutOnly &&
            (_m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
             root.Type is not TypeDefSig { Definition.GenericParameters.Length: 0 })) return null;
        HExpr binding = source!;
        MethodAbi? callAbi = null;
        if (assignment.Value is HCall invocation)
        {
            if (store.In[1] is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } projection ||
                !ChosenCalls.TryGetValue(projection.In[0], out var chosen) ||
                !ReferenceEquals(chosen.Method, invocation.Method)) return null;
            callAbi = chosen.Abi;
        }
        if (assignment.Value is HConst { Value: null } && store.In[1] is { Op: Op.Const, In.Length: 0, UImm: 0 })
            binding = assignment.Value;
        var proof = independentLayoutOnly ? null : ManagedRetainedReferenceStoreBarrierProof.Record(store, assignment, binding,
            root, rootBinding, nativeRoot, rootOffset, _p.Layouts, _m.Sigs, _fn.Blocks, callAbi,
            node => _sem.TryGetValue(node, out Sem? semantic) && semantic is SVal value ? value.Expr : null, _m);
        if (proof != null)
            return new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
                { RetainedReferenceStore = proof, AllocatedSource = allocated };
        if (_m.Image.Arch != CpuArch.Arm64 || !independentLayoutOnly &&
            root.Type?.Definition?.GenericParameters.Length == 0) return null;
        ManagedStoreBarrierProof.Witness? previous = independentLayoutOnly
            ? _managedLayoutStoreBarrier : _managedStoreBarrier;
        var parametric = ManagedParametricReferenceStoreBarrierProof.Record(store, assignment, binding,
            root, rootBinding, nativeRoot, rootOffset, _p.Layouts, _m.Sigs, _fn.Blocks, callAbi,
            previous?.ParametricReferenceStore, _fn, _abi, _method);
        return parametric == null ? null : new(store, store.In[0], store.In[1], assignment, assignment.Target, assignment.Value)
            { ParametricReferenceStore = parametric, AllocatedSource = parametric.IsReference ? allocated :
                previous?.AllocatedSource };
    }
}
