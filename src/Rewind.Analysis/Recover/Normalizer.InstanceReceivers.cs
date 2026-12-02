using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A compiler can omit x0 for an instance method which never reads it. The
    // original null guard still identifies the receiver; stale x0 does not.
    // Return true when this instance-field guard must remain explicit.
    private bool KeepUnprovedInstanceReceiverGuard(Block guard, Block continuation, Node condition, int side)
    {
        if (program.Model.Image.Arch != CpuArch.Arm64 ||
            NullGuardValue(condition, side) is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } value ||
            value.Dead || value.Block is not { } capturedIn || !capturedIn.Nodes.Contains(value) ||
            !program.Model.MethodsByAddress.TryGetValue(_fn.Address, out var callers) || callers.Count != 1 ||
            callers[0] is not { IsStatic: false, IsGenericDefinition: false } caller ||
            caller.DeclaringType is not { IsValueType: false, IsGenericDefinition: false } source ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[0], out Node? self) ||
            value.In[0] is not { Op: Op.Add, In.Length: 2 } address)
            return false;
        Node? offset = ReferenceEquals(address.In[0], self) ? address.In[1] :
            ReferenceEquals(address.In[1], self) ? address.In[0] : null;
        if (offset?.IsConst != true || IrBuilder.SImm(offset) < 2 * program.Model.Image.PointerSize)
            return false;

        // The guard identifies this exact SSA load, including one captured in a
        // predecessor before intervening calls or writes. Reuse it, never reload
        // the field. A sibling/unreachable definition cannot identify this object.
        if (!ReferenceEquals(capturedIn, guard))
        {
            if (!_fn.Blocks.Contains(capturedIn) || !ReferenceEquals(condition.Block, guard) ||
                !guard.Nodes.Contains(condition)) return true;
            var cfg = new Cfg(_fn);
            if (!cfg.IsReachable(capturedIn) || !cfg.IsReachable(guard) ||
                !cfg.IsReachable(continuation) || !cfg.Dominates(capturedIn, guard) ||
                !cfg.Dominates(guard, continuation)) return true;
        }

        // Do not remove a recognized instance-field guard on a failed proof.
        // Field names, a unique field of the desired type elsewhere, or a
        // second load at the call cannot identify the checked snapshot.
        if (Environment.GetEnvironmentVariable("REWIND_NO_GUARDED_RECEIVER") != null ||
            _fn.TryRegions.Count != 0 || guard.Scope != -1 || continuation.Scope != -1)
            return true;
        Node? candidate = FirstDirectCall(guard, continuation, _fn.Params.GetValueOrDefault(_fn.Regs.StackPointer));
        // Parameter loads can throw. Recovering the receiver need not move the
        // null check past them: keep that original guard in this tail-only case.
        bool retainGuard = candidate == null;
        if (retainGuard) candidate = RetainedGuardTailCall(guard, continuation);
        var fields = source.Fields.Where(f => !f.IsStatic && !f.IsLiteral &&
            ReferenceEquals(f.DeclaringType, source) && f.Offset == IrBuilder.SImm(offset)).ToArray();
        if (fields.Length != 1 || fields[0].Type is not TypeDefSig fieldType ||
            fieldType.Definition is not { IsValueType: false, IsInterface: false, IsGenericDefinition: false } owner ||
            candidate is not { Aux: CallInfo ci } call ||
            !program.Model.MethodsByAddress.TryGetValue(ci.Target, out var methods) || methods.Count != 1 ||
            methods[0] is not { IsStatic: false, IsVirtual: false, IsAbstract: false, IsConstructor: false, IsGenericDefinition: false } callee ||
            !ReferenceEquals(callee.DeclaringType, owner) ||
            ci.Slots.Count != call.In.Length || ci.Slots.Count(s => s.Kind == ArgSlotKind.IntReg && s.Index == 0) != 1 ||
            !Arm64ReceiverProof.ExactDirectTransfer(program.Model.Image, call.Addr, ci.Target, call.Op == Op.TailCall))
            return true;
        int index = ci.Slots.FindIndex(s => s.Kind == ArgSlotKind.IntReg && s.Index == 0);
        // The normal ABI already supplies this exact guarded value.
        if (ReferenceEquals(call.In[index], value)) return retainGuard;
        // Replacing an effectful stale producer could drop its last use. The
        // retained-guard extension accepts only the caller's original this.
        if (retainGuard && !ReferenceEquals(call.In[index], self)) return true;
        if (program.RangeOf(ci.Target) is not { } range) return true;
        bool unused = Arm64ReceiverProof.IsUnused(program.Context, range.Start, range.End);
        if (!unused && retainGuard)
            unused = Arm64ReceiverProof.IsUnusedThroughCalls(program.Context, range.Start, range.End, program.RangeOf);
        if (!unused) return true;

        // Keep the original Load node even if a write/call occurred after it.
        // HirBuilder materializes this cross-block snapshot at the load. The
        // first managed call repeats its null check after those earlier effects.
        call.In[index] = value;
        _result.ReceiverNotes.Add($"{(retainGuard ? "retained-guard tail" : "guarded instance")} receiver at 0x{call.Addr:X} to 0x{ci.Target:X} via {source.ReflectionName}::{fields[0].Name}");
        return retainGuard;
    }

    // Only the checked snapshot and the pure stale self argument change. The
    // branch, throw edge and every parameter load stay in their original blocks.
    // Keep returning this candidate on subsequent normalization iterations so
    // an already restored receiver cannot accidentally remove the guard later.
    private static Node? RetainedGuardTailCall(Block guard, Block continuation)
    {
        if (guard.Scope != -1 || continuation.Scope != -1 || guard == continuation ||
            continuation.Preds.Count != 1 || continuation.Preds[0] != guard ||
            continuation.Terminator is not { Op: Op.TailCall, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } } tail ||
            continuation.Nodes.Count > 64) return null;
        bool parameterLoad = false;
        foreach (Node node in continuation.Nodes)
        {
            if (node.Dead) continue;
            if (ReferenceEquals(node, tail)) return parameterLoad ? tail : null;
            if (!node.IsEffect) continue;
            if (node.Op != Op.Load || node.Type is not (VT.I32 or VT.I64) || node.In.Length != 1) return null;
            parameterLoad = true;
        }
        return null;
    }
}
