using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A complete reference word of a retained pair result may cross a dominated
    // initialization branch before it is parked in a fresh frame lifetime. This
    // only supplies the ordinary frame type vote, not a managed-store/barrier
    // witness. The source call and every intervening effect stay where emitted.
    private HExpr? PairedFrameReferenceValue(Node store, Node projection, Sem source)
    {
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, store) ||
            !ReferenceEquals(_block, store.Block) ||
            store is not { Op: Op.Store, Dead: false, Addr: > 0, In.Length: 2, Block: { } target } ||
            !ReferenceEquals(store.In[1], projection) ||
            projection is not { Op: Op.Proj, Type: VT.I64, Dead: false, In.Length: 1,
                Imm: CallResult.IntReturn, Block: { } projected } ||
            !_pairedFrameResults.TryGetValue(projection, out PairedAggregateResult? result) ||
            !ReferenceEquals(projection.In[0], result.Call) ||
            source is not SParts { Size: 8, Parts: [{ Offset: 0, Size: 8,
                Value: HField { Object: HLocal snapshot, Type: { } reference } value }] } ||
            !IsReference(reference) || reference.ContainsGenericParameter || UntypedFrameReference(reference) ||
            !ReferenceEquals(snapshot.Variable, result.Value) || snapshot.Type?.Key != result.Type.Key ||
            result.Value.Type.Key != result.Type.Key || !_h.Locals.Contains(result.Value) ||
            _frameVars.Values.Contains(result.Value) || !PairedFrameReturnLayout(result.Type) ||
            result.Assignment.Target is not HLocal assigned || !ReferenceEquals(assigned.Variable, result.Value) ||
            result.Assignment.Value is not HCall invocation || invocation.Type?.Key != result.Type.Key ||
            invocation.Virtual || invocation.Constrained != null || invocation.Alternatives.Count != 0 ||
            invocation.ReceiverIndependentTarget != null || invocation.MethodArguments.Length != 0 ||
            !ChosenCalls.TryGetValue(result.Call, out var chosen) ||
            !ExactWholeAggregateMethod(result.Call, invocation.Method, chosen.Abi) ||
            !WholeAggregateCallArgumentProof.ReturnContract(result.Type, invocation.Method, chosen.Abi) ||
            result.Call.Block is not { } produced || produced.Scope != target.Scope ||
            projected.Scope != target.Scope || result.Block.Scope != target.Scope ||
            !_hblock.TryGetValue(produced, out HBlock? emitted) || !ReferenceEquals(emitted, result.Block) ||
            !result.Block.Statements.Contains(result.Assignment) || result.Assignment.Address != result.Call.Addr)
            return null;

        bool Before(Node first, Node second)
        {
            if (first.Block is not { } a || second.Block is not { } b ||
                !_fn.Blocks.Contains(a) || !_fn.Blocks.Contains(b) ||
                !_cfg.IsReachable(a) || !_cfg.IsReachable(b))
                return false;
            int from = a.Nodes.IndexOf(first), to = b.Nodes.IndexOf(second);
            return from >= 0 && to >= 0 &&
                (ReferenceEquals(a, b) ? from < to : _cfg.Dominates(a, b));
        }
        if (!Before(result.Call, projection) || !Before(projection, store)) return null;
        var field = _p.Layouts.Of(result.Type).Fields.FirstOrDefault(f => f.Offset == 0);
        if (field.Size != 8 || !ReferenceEquals(field.Field, value.Field) ||
            field.Type.Key != reference.Key || value.DeclaringType?.Key != result.Type.Key)
            return null;

        bool Contains(HExpr? expression)
        {
            bool found = false;
            FinallyFolding.Visit(expression, item =>
            {
                if (item is HLocal local && ReferenceEquals(local.Variable, result.Value)) found = true;
            });
            return found;
        }
        bool Escapes(MethodDef method, HExpr[] arguments) => arguments.Where((argument, i) =>
            i < method.Parameters.Length && method.Parameters[i].Type is ByRefSig or PointerSig).Any(Contains);
        int definitions = 0, calls = 0;
        bool invalid = false;
        foreach (HBlock block in _h.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign assignment && Contains(assignment.Target))
            {
                if (!ReferenceEquals(assignment, result.Assignment)) return null;
                definitions++;
            }
            FinallyFolding.Visit(statement, expression =>
            {
                if (ReferenceEquals(expression, invocation)) calls++;
                if (expression is HLocal local && ReferenceEquals(local.Variable, result.Value) &&
                    local.Type?.Key != result.Type.Key) invalid = true;
                if (expression is HAddressOf address && Contains(address.Target)) invalid = true;
                if (expression is HCall call && (Contains(call.This) || Escapes(call.Method, call.Arguments)))
                    invalid = true;
                if (expression is HNewObject created && Escapes(created.Constructor, created.Arguments))
                    invalid = true;
            });
        }
        return definitions == 1 && calls == 1 && !invalid ? value : null;
    }
}
