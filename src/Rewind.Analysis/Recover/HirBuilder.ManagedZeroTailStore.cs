using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Call-time observation only: retain the existing stores, source evaluation,
    // frame inference, later field reads, class initialization and event call.
    private bool CanElideManagedZeroTailStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (!_building || _peeking != 0 || _m.Image.Arch != CpuArch.Arm64 || _ptr != 8 ||
            !ReferenceEquals(_node, call) || !ReferenceEquals(_block, call.Block) ||
            _cur.Statements.LastOrDefault() is not HAssign { Target: HField { Object: HLocal owner } } ||
            !ManagedZeroTailStoreBarrierProof.Layout(owner.Variable.Type, _p.Layouts, out FieldSlot[] fields) ||
            _cur.Statements.Count < fields.Length ||
            !ManagedZeroTailStoreBarrierProof.FindStores(call, out Node? low, out Node? zero) ||
            low == null || zero == null ||
            !IsFrameAddress(low.In[0], out int frame) || FrameObjectAt(frame) != frame ||
            !IsFrameAddress(zero.In[0], out int high) || high != (long)frame + 8 || FrameObjectAt(high) != frame ||
            !_frameTypes.TryGetValue(frame, out TypeSig? type) || !ReferenceEquals(type, owner.Variable.Type) ||
            !_frameVars.TryGetValue((frame, type.Key), out HVar? variable) ||
            !ReferenceEquals(variable, owner.Variable) ||
            !ManagedPairedReturnFrameOwnerIsUnique(frame, type, frame) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack) ||
            !_sem.TryGetValue(low.In[1], out Sem? semantic) || semantic is not SVal binding)
            return false;
        if (low.In[1].Op == Op.Param && !ZeroTailReferenceParameter(low.In[1], binding.Expr)) return false;
        HAssign[] writes = _cur.Statements.TakeLast(fields.Length).OfType<HAssign>().ToArray();
        if (writes.Length != fields.Length) return false;
        var evidence = new ManagedZeroTailStoreBarrierProof.Evidence(low, zero, writes[0],
            writes[1..], binding.Expr, owner, stack, frame, _p.Layouts, _fn.Blocks, _ptr);
        return ManagedZeroTailStoreBarrierProof.CanElide(evidence, call, address, _cur, managedVoid, IsUsed);
    }

    // The admitted original sources are this, a static first reference argument,
    // or a literal. All Op.Load sources remain held, even if already captured.
    // No numeric retag or cached HArg annotation establishes a reference parameter.
    private bool ZeroTailReferenceParameter(Node native, HExpr binding)
    {
        if (native is not { Op: Op.Param, Type: VT.I64, In.Length: 0, Dead: false } ||
            _method.GenericParameters.Length != 0 || _method.DeclaringType.GenericParameters.Length != 0 ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[0], out Node? first) || !ReferenceEquals(first, native) ||
            !_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer) return false;
        int index = _method.IsStatic ? 0 : -1;
        TypeSig? declared = index < 0 ? _method.DeclaringType.Sig :
            _method.Parameters.Length > 0 ? _method.Parameters[0].Type : null;
        if (declared == null || !ReferenceEquals(binding.Type, declared) ||
            binding is HArg argument && argument.Index != index ||
            binding is HLocal local && !ReferenceEquals(local.Variable.Type, declared) ||
            binding is not (HArg or HLocal)) return false;
        var expected = _abi.Params.Where(p => index < 0 ? p.Role == ParamRole.This :
            p.Role == ParamRole.Argument && p.ArgumentIndex == 0).ToArray();
        return expected.Length == 1 && expected[0] is
            { Pass: PassKind.Integer, Count: 1, Size: 8 } parameter &&
            ReferenceEquals(parameter.Type, declared) &&
            _abi.Params.Any(p => p.Role == ParamRole.This) == !_method.IsStatic &&
            !_fn.Regs.IsStackPosition(parameter.Position) && _fn.Regs.IntRegisterOf(parameter.Position) == 0;
    }
}
