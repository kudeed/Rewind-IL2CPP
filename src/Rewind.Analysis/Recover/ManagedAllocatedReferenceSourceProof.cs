using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An already retained allocation local is an ordinary managed reference even
/// while its builder binding remains SNewObject. This proof never removes or
/// folds an allocation/constructor; their existing settlement stays responsible
/// for that. Only the source of a separately proved GC store is admitted here.
/// </summary>
internal static class ManagedAllocatedReferenceSourceProof
{
    internal sealed record Witness(Node Store, Node NativeValue,
        MetadataStaticStoreBarrierProof.NativeShape ValueShape,
        Node AllocationCall, MetadataStaticStoreBarrierProof.ProducerNode[] NativeGraph,
        HAssign Assignment, HLocal Value, HBlock Block, SNewObject Symbol,
        TypeSig Type, HVar Variable, HAssign Allocation, HLocal AllocationTarget,
        HTypeExpr Expression, ulong AllocationAddress, HelperInfo Allocator,
        IReadOnlyDictionary<Node, Sem> Meanings, Function Function);

    internal static Witness? Record(Node store, HAssign assignment, HBlock block,
        SNewObject symbol, HelperInfo allocator, IReadOnlyDictionary<Node, Sem> meanings, Function function)
    {
        if (store.In.Length != 2 || assignment.Value is not HLocal value ||
            store.In[1] is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } native ||
            native.In[0] is not { Op: Op.Call } call ||
            symbol.Allocation is not { Target: HLocal target, Value: HTypeExpr expression } allocation ||
            !MetadataStaticStoreBarrierProof.CaptureProducerGraph(call, out var graph)) return null;
        var witness = new Witness(store, native, MetadataStaticStoreBarrierProof.Capture(native), call, graph,
            assignment, value, block, symbol, symbol.Type, symbol.Variable, allocation, target, expression,
            allocation.Address, allocator, meanings, function);
        return Valid(witness) ? witness : null;
    }

    internal static bool Valid(Witness p, HBlock? current = null)
    {
        if (p.Allocator is not { Kind: HelperKind.ObjectNew, IntArgs: 1, FloatArgs: 0,
                NoReturn: false, ReturnsValue: true } || current != null && !ReferenceEquals(current, p.Block) ||
            p.Store is not { Op: Op.Store, Dead: false, Type: VT.None, Aux: null, In.Length: 2, Block: { } nativeBlock } ||
            !p.Function.Blocks.Contains(nativeBlock) || !ReferenceEquals(p.Store.In[1], p.NativeValue) ||
            p.NativeValue is not { Op: Op.Proj, Dead: false, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1 } ||
            !MetadataStaticStoreBarrierProof.Unchanged(p.NativeValue, p.ValueShape) ||
            !ReferenceEquals(p.NativeValue.In[0], p.AllocationCall) ||
            !ReferenceEquals(p.NativeValue.Block, nativeBlock) ||
            p.AllocationCall is not { Op: Op.Call, Dead: false, Type: VT.None,
                In.Length: 1, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } call } ||
            call.Slots.Count != 1 || call.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !ReferenceEquals(p.AllocationCall.Block, nativeBlock) || p.NativeGraph.Length == 0 ||
            !ReferenceEquals(p.NativeGraph[0].Node, p.AllocationCall) ||
            !p.NativeGraph.All(MetadataStaticStoreBarrierProof.ProducerUnchanged) ||
            !p.Meanings.TryGetValue(p.NativeValue, out Sem? now) || !ReferenceEquals(now, p.Symbol) ||
            !p.Symbol.Constructed || p.Symbol.Shared || p.Symbol.CopiedEarly ||
            !ReferenceEquals(p.Symbol.Variable, p.Variable) || !Same(p.Symbol.Type, p.Type) ||
            p.Variable.AddressTaken || !Same(p.Variable.Type, p.Type) || !ParametricReferenceFieldLayout.Reference(p.Type) ||
            p.Type.Definition is not { IsValueType: false, IsInterface: false } ||
            !ReferenceEquals(p.Assignment.Value, p.Value) || !ReferenceEquals(p.Value.Variable, p.Variable) ||
            !Same(p.Value.Type, p.Type) ||
            !ReferenceEquals(p.Symbol.Allocation, p.Allocation) ||
            !ReferenceEquals(p.Allocation.Target, p.AllocationTarget) ||
            !ReferenceEquals(p.AllocationTarget.Variable, p.Variable) || !Same(p.AllocationTarget.Type, p.Type) ||
            !ReferenceEquals(p.Allocation.Value, p.Expression) ||
            p.Expression.Op != HTypeOp.Allocate || p.Expression.Operand != null ||
            !Same(p.Expression.Target, p.Type) || !Same(p.Expression.Type, p.Type) ||
            p.Allocation.Address != p.AllocationAddress || p.AllocationAddress != p.AllocationCall.Addr) return false;
        int called = nativeBlock.Nodes.IndexOf(p.AllocationCall), stored = nativeBlock.Nodes.IndexOf(p.Store);
        int allocated = p.Block.Statements.IndexOf(p.Allocation), assigned = p.Block.Statements.IndexOf(p.Assignment);
        return called >= 0 && stored > called && allocated >= 0 && assigned > allocated;
    }

    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
}
