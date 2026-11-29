using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // An array parameter/field can contain a covariant subtype. Only the exact result
    // of the retained native allocation identifies its immutable runtime element class.
    private TypeSig? ExactArrayElementType(Node load)
    {
        if (_ptr != 8 || _m.Image.Arch != CpuArch.Arm64 ||
            load is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1, Block: { } block }) return null;
        AddressParts address = Decompose(load.In[0]);
        if (address.Scale < 0 || address.Index != null || address.Offset != _p.Klass.ElementClass ||
            address.Base is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } header ||
            !ReferenceEquals(header.Block, block) || address.BaseSem is not SObjKlass { Object: var array } ||
            !ReferenceEquals(header.In[0], array) ||
            array is not { Op: Op.Proj, Type: VT.I64, Imm: 0, Dead: false, In.Length: 1 } ||
            array.In[0] is not { Op: Op.Call, Dead: false, In.Length: 2, Block: { } allocationBlock,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } allocation ||
            !ReferenceEquals(array.Block, allocationBlock) || info.Slots.Count != 2 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            info.Slots[1] != new ArgSlot(ArgSlotKind.IntReg, 1)) return null;

        var resolved = _p.Resolve(info.Target);
        if (resolved.IsManaged || resolved.Helper is not
                { Kind: HelperKind.SzArrayNew, IntArgs: 2, NoReturn: false, ReturnsValue: true } ||
            IntAt(allocation, 0) is not { } typeArgument || EvalKlass(typeArgument) is not SzArraySig allocated ||
            !ManagedClassIsInstProof.ClosedReference(allocated) ||
            Eval(array) is not SVal { Expr: HLocal { Variable: { AddressTaken: false } variable } local } ||
            variable.Type is not SzArraySig declared || declared.Key != allocated.Key ||
            local.Type?.Key != allocated.Key) return null;

        int headerAt = block.Nodes.IndexOf(header), loadAt = block.Nodes.IndexOf(load);
        int allocatedAt = allocationBlock.Nodes.IndexOf(allocation);
        var cfg = new Cfg(_fn);
        if (!cfg.IsReachable(allocationBlock) || !cfg.IsReachable(block) || headerAt < 0 || loadAt <= headerAt || allocatedAt < 0 ||
            ReferenceEquals(block, allocationBlock) && allocatedAt >= headerAt ||
            !cfg.Dominates(allocationBlock, block) ||
            !_hblock.TryGetValue(allocationBlock, out HBlock? emitted)) return null;

        // Require the actual newarr producer already retained at its original call.
        // Metadata-only consumption must not silently erase an allocation or its failure.
        int writes = 0, producers = 0;
        foreach (HStmt statement in emitted.Statements)
            if (statement is HAssign { Target: HLocal target } assignment &&
                ReferenceEquals(target.Variable, variable))
            {
                writes++;
                if (assignment.Value is HNewArray fresh && assignment.Address == allocation.Addr &&
                    target.Type?.Key == allocated.Key && fresh.Type?.Key == allocated.Key &&
                    fresh.ElementType.Key == allocated.ElementType.Key) producers++;
            }
        if (writes != 1 || producers != 1) return null;

        // This candidate belongs only to a consumer that proves the complete managed
        // operation. Never memoize the native class load as a managed data value.
        return allocated.ElementType;
    }
}
