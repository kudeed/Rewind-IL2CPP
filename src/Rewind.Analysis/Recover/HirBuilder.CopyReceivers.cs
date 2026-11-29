using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A context-dependent copy may omit an early receiver check only where this exact incoming
    // receiver has already been observed non-null. No fact is inferred from an instance signature.
    private readonly Dictionary<Node, int> _copyObservedArguments = [];

    private bool CopyReceiverObserved(Node call, out int argumentIndex)
    {
        argumentIndex = int.MinValue;
        if (_cfg == null || call.Block == null || !_cfg.IsReachable(call.Block) ||
            _fn.TryRegions.Count != 0 || _fn.Blocks.Any(b => b.Scope != -1) ||
            IntAt(call, 0) is not { Op: Op.Param } receiver || !_fn.Params.Values.Contains(receiver) ||
            !_sem.TryGetValue(receiver, out Sem? meaning) ||
            meaning is not SVal { Expr: HArg argument, Type: { } type } || !IsReference(type)) return false;
        argumentIndex = argument.Index;
        bool Same(HExpr? expression) => expression is HArg other && other.Index == argument.Index &&
            other.Type?.Key == type.Key;
        // Keep the correspondence between the native SSA parameter and the emitted argument.
        // A reassigned or address-exposed argument is not a stable value for this narrow proof.
        foreach (HBlock block in _h.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign assignment && Same(assignment.Target)) return false;
            bool escaped = false;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf address && Same(address.Target)) escaped = true;
            });
            if (escaped) return false;
        }

        foreach (Block block in _fn.Blocks)
        {
            if (!_cfg.IsReachable(block) || !_hblock.TryGetValue(block, out HBlock? emitted)) continue;
            if (block.Terminator is { Op: Op.Branch, In.Length: 1 } branch && block.Succs.Count == 2 &&
                branch.In[0] is { Op: Op.CmpEq or Op.CmpNe, In.Length: 2 } comparison &&
                (ReferenceEquals(comparison.In[0], receiver) && comparison.In[1].IsConstValue(0) ||
                 ReferenceEquals(comparison.In[1], receiver) && comparison.In[0].IsConstValue(0)))
            {
                int valid = comparison.Op == Op.CmpNe ? 0 : 1;
                Block edge = block.Succs[valid];
                if (!ReferenceEquals(block, call.Block) && edge.Preds.Count == 1 &&
                    ReferenceEquals(edge.Preds[0], block) && _cfg.Dominates(edge, call.Block) &&
                    emitted.Statements.LastOrDefault() is HBranch kept &&
                    kept.Condition is HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } condition &&
                    ((Same(condition.Left) && condition.Right is HConst { Value: null }) ||
                     (Same(condition.Right) && condition.Left is HConst { Value: null })) &&
                    _hblock.TryGetValue(edge, out HBlock? keptEdge) &&
                    ReferenceEquals(condition.Op == HCompareOp.Ne ? kept.WhenTrue : kept.WhenFalse, keptEdge))
                    return true;
            }

            if (!_cfg.Dominates(block, call.Block)) continue;
            // Require an actual earlier native read through this same SSA receiver and a retained
            // typed field observation in the corresponding emitted block. A folded-away load,
            // an address alone, or a read through a different version of a reference is not enough.
            bool nativeRead = false;
            foreach (Node node in block.Nodes)
            {
                if (ReferenceEquals(node, call)) break;
                if (!node.Dead && node.Op == Op.Load && node.In.Length == 1 &&
                    MetadataAddress(node.In[0], out Node? basis, out _) && ReferenceEquals(basis, receiver) &&
                    _sem.TryGetValue(node, out Sem? read) && read is SVal)
                { nativeRead = true; break; }
            }
            if (!nativeRead) continue;
            foreach (HStmt statement in emitted.Statements)
            {
                int budget = 256;
                if (StatementObserves(statement, Same, ref budget)) return true;
            }
        }
        return false;
    }

    private void CheckCopyReceiverObservations()
    {
        if (_copyObservedArguments.Count == 0) return;
        var invalid = new HashSet<int>();
        foreach (HBlock block in _h.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign { Target: HArg assigned }) invalid.Add(assigned.Index);
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf { Target: HArg escaped }) invalid.Add(escaped.Index);
            });
        }
        // This runs after every block, phi settlement and HIR cleanup. An observation must not
        // survive merely because a later parameter assignment/escape was absent during discovery.
        foreach ((Node call, int argument) in _copyObservedArguments)
            if (!call.Dead && invalid.Contains(argument))
            {
                ProvenCopyCalls.Remove(call);
                Problem($"complete-copy receiver observation lost its stable argument {argument} at %{call.Id}");
            }
    }

    private static bool StatementObserves(HStmt statement, Func<HExpr?, bool> receiver, ref int budget) => statement switch
    {
        HAssign assignment => ExpressionObserves(assignment.Target, receiver, ref budget) ||
            ExpressionObserves(assignment.Value, receiver, ref budget),
        HEval evaluation => ExpressionObserves(evaluation.Expression, receiver, ref budget),
        HBranch branch => ExpressionObserves(branch.Condition, receiver, ref budget),
        HSwitch choice => ExpressionObserves(choice.Value, receiver, ref budget),
        _ => false,
    };

    private static bool ExpressionObserves(HExpr? expression, Func<HExpr?, bool> receiver, ref int budget)
    {
        if (--budget < 0) return false;
        switch (expression)
        {
            case HField field:
                return receiver(field.Object) || ExpressionObserves(field.Object, receiver, ref budget);
            case HArrayLength length: return ExpressionObserves(length.Array, receiver, ref budget);
            case HElement element:
                return ExpressionObserves(element.Array, receiver, ref budget) ||
                    ExpressionObserves(element.Index, receiver, ref budget);
            case HUnary unary: return ExpressionObserves(unary.Operand, receiver, ref budget);
            case HConv conversion: return ExpressionObserves(conversion.Operand, receiver, ref budget);
            case HBinary binary:
                return ExpressionObserves(binary.Left, receiver, ref budget) ||
                    ExpressionObserves(binary.Right, receiver, ref budget);
            case HCompare comparison:
                return ExpressionObserves(comparison.Left, receiver, ref budget) ||
                    ExpressionObserves(comparison.Right, receiver, ref budget);
            case HSelect choice:
                return ExpressionObserves(choice.Condition, receiver, ref budget) ||
                    ExpressionObserves(choice.WhenTrue, receiver, ref budget) &&
                    ExpressionObserves(choice.WhenFalse, receiver, ref budget);
            case HCall call:
                if (ExpressionObserves(call.This, receiver, ref budget)) return true;
                foreach (HExpr argument in call.Arguments)
                    if (ExpressionObserves(argument, receiver, ref budget)) return true;
                return false;
            default: return false;
        }
    }
}
