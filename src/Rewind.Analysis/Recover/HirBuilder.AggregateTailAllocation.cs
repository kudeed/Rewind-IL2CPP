using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // ObjectNew deliberately keeps its SNewObject binding until ordinary
    // allocation/constructor settlement. Its already retained allocation and
    // unique claim are a source snapshot; neither is folded or removed here.
    // RetainedAggregateTailSource still requires a separate real managed call
    // using this same native projection and local.
    private HLocal? AggregateTailAllocationSnapshot(Node source, Block nativeSource,
        HBlock sourceBlock, SNewObject fresh)
    {
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Os != TargetOs.Android ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            source is not { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1 } ||
            source.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false, In.Length: 1,
                Aux: CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } info } allocationCall ||
            !ReferenceEquals(allocationCall.Block, nativeSource) || allocationCall.Addr != source.Addr ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            _p.Helpers.At(info.Target) is not { Kind: HelperKind.ObjectNew, IntArgs: 1, FloatArgs: 0,
                NoReturn: false, ReturnsValue: true } ||
            !_sem.TryGetValue(allocationCall.In[0], out Sem? allocationType) ||
            allocationType is not SKlass klass || klass.Type.Key != fresh.Type.Key ||
            !_freshObjects.Contains(fresh) || !fresh.Constructed || fresh.Shared || fresh.CopiedEarly ||
            fresh.Type.ContainsGenericParameter || fresh.Type.Definition is not { IsValueType: false, IsInterface: false } ||
            fresh.Variable.AddressTaken || fresh.Variable.Type.Key != fresh.Type.Key || !_h.Locals.Contains(fresh.Variable) ||
            fresh.Allocation is not { Target: HLocal local, Value: HTypeExpr { Op: HTypeOp.Allocate, Operand: null } allocate } allocation ||
            !SameLocal(local) || allocate.Type?.Key != fresh.Type.Key || allocate.Target.Key != fresh.Type.Key ||
            allocation.Address != source.Addr || fresh.Claims.Count != 1 || fresh.ClaimSites.Count != 1 ||
            !ReferenceEquals(fresh.ClaimSites[0].Block, nativeSource)) return null;

        var (claimBlock, made, onRaw) = fresh.Claims[0];
        if (!ReferenceEquals(claimBlock, sourceBlock) ||
            made is not { Target: HLocal target, Value: HNewObject created } ||
            !SameLocal(target) || created.Type?.Key != fresh.Type.Key ||
            created.Constructor is not { Name: ".ctor", IsStatic: false } constructor ||
            !ReferenceEquals(constructor.DeclaringType, fresh.Type.Definition) ||
            !ReferenceEquals(onRaw.Method, constructor) || !SameLocal(onRaw.This) ||
            !ReferenceEquals(onRaw.Arguments, created.Arguments) ||
            onRaw.DeclaringType?.Key != created.DeclaringType?.Key ||
            (created.DeclaringType ?? constructor.DeclaringType.Sig).Key != fresh.Type.Key) return null;

        // The claim is the already emitted constructor of this original
        // projection, after its allocation, not another local's same-type new.
        Node[] constructors = nativeSource.Nodes.Where(node =>
            node is { Op: Op.Call, Type: VT.None, Dead: false,
                Aux: CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } call } &&
            node.Addr == made.Address && node.In.Length > 0 && call.Slots.Count == node.In.Length &&
            call.Slots.Distinct().Count() == call.Slots.Count &&
            call.Slots[0] == new ArgSlot(ArgSlotKind.IntReg, 0) &&
            ReferenceEquals(node.In[0], source)).ToArray();
        if (constructors.Length != 1) return null;
        ulong constructorAddress = ((CallInfo)constructors[0].Aux!).Target;
        CallTarget resolved = _p.Resolve(constructorAddress);
        if (resolved.Forwarded || resolved.Helper != null || constructor.GenericParameters.Length != 0) return null;
        if (fresh.Type is GenericInstSig generic)
        {
            if (resolved.Methods.Count != 0 || resolved.Insts.Count(inst =>
                ReferenceEquals(inst.Method, constructor) && inst.Address == constructorAddress &&
                inst.MethodArguments.Length == 0 &&
                inst.ClassArguments.Select(type => type.Key).SequenceEqual(generic.Arguments.Select(type => type.Key))) != 1)
                return null;
        }
        else if (resolved.Insts.Count != 0 || resolved.Methods.Count != 1 ||
            !ReferenceEquals(resolved.Methods[0], constructor) || constructor.Address != constructorAddress)
            return null;
        int allocated = nativeSource.Nodes.IndexOf(allocationCall), projected = nativeSource.Nodes.IndexOf(source);
        int claimed = nativeSource.Nodes.IndexOf(constructors[0]);
        int allocationAt = sourceBlock.Statements.IndexOf(allocation), claimAt = sourceBlock.Statements.IndexOf(made);
        if (allocated < 0 || projected <= allocated || claimed <= projected ||
            allocationAt < 0 || claimAt <= allocationAt) return null;

        foreach (HBlock block in _h.Blocks)
        foreach (HStmt statement in block.Statements)
            if (statement is HAssign { Target: HLocal written } && ReferenceEquals(written.Variable, fresh.Variable) &&
                !ReferenceEquals(statement, allocation) && !ReferenceEquals(statement, made))
                return null;
        return local;

        bool SameLocal(HExpr? expression) => expression is HLocal held &&
            ReferenceEquals(held.Variable, fresh.Variable) && held.Type?.Key == fresh.Type.Key;
    }
}
