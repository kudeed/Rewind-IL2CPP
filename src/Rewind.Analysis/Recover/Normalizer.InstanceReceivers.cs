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
            value.Dead || value.Block != guard || !guard.Nodes.Contains(value) ||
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

        // Do not remove a recognized instance-field guard on a failed proof.
        // Field names, a unique field of the desired type elsewhere, or a
        // second load at the call cannot identify the checked snapshot.
        if (Environment.GetEnvironmentVariable("REWIND_NO_GUARDED_RECEIVER") != null ||
            _fn.TryRegions.Count != 0 || guard.Scope != -1 || continuation.Scope != -1)
            return true;
        var fields = source.Fields.Where(f => !f.IsStatic && !f.IsLiteral &&
            ReferenceEquals(f.DeclaringType, source) && f.Offset == IrBuilder.SImm(offset)).ToArray();
        if (fields.Length != 1 || fields[0].Type is not TypeDefSig fieldType ||
            fieldType.Definition is not { IsValueType: false, IsInterface: false, IsGenericDefinition: false } owner ||
            FirstDirectCall(guard, continuation, _fn.Params.GetValueOrDefault(_fn.Regs.StackPointer)) is not { Aux: CallInfo ci } call ||
            !program.Model.MethodsByAddress.TryGetValue(ci.Target, out var methods) || methods.Count != 1 ||
            methods[0] is not { IsStatic: false, IsVirtual: false, IsAbstract: false, IsConstructor: false, IsGenericDefinition: false } callee ||
            !ReferenceEquals(callee.DeclaringType, owner) ||
            ci.Slots.Count != call.In.Length || ci.Slots.Count(s => s.Kind == ArgSlotKind.IntReg && s.Index == 0) != 1 ||
            !Arm64ReceiverProof.ExactDirectTransfer(program.Model.Image, call.Addr, ci.Target, call.Op == Op.TailCall))
            return true;
        int index = ci.Slots.FindIndex(s => s.Kind == ArgSlotKind.IntReg && s.Index == 0);
        // The normal ABI already supplies this exact guarded value.
        if (ReferenceEquals(call.In[index], value)) return false;
        if (program.RangeOf(ci.Target) is not { } range ||
            !Arm64ReceiverProof.IsUnused(program.Model.Image, range.Start, range.End))
            return true;

        // Keep the original Load node even if a write/call occurred after it.
        // HirBuilder materializes this cross-block snapshot at the load. The
        // first managed call repeats its null check after those earlier effects.
        call.In[index] = value;
        _result.ReceiverNotes.Add($"guarded instance receiver at 0x{call.Addr:X} to 0x{ci.Target:X} via {source.ReflectionName}::{fields[0].Name}");
        return false;
    }
}
