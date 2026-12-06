using Rewind.Analysis.Hir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Closed expression traversal for proofs that count every use or rule out aliases. Completion says
/// only that all children were visited; it grants no purity, no-throw or deletion permission. In
/// particular cached-delegate receivers and opaque operands are visited, not treated as harmless.
/// Unknown nodes and bounded traversal exhaustion fail the complete proof. General HIR visitors
/// retain their existing best-effort contracts.
/// </summary>
internal static class InlineProofTraversal
{
    internal static bool TryVisit(HMethod body, Action<HExpr> visitor)
    {
        var walk = new Walk(visitor);
        foreach (HBlock block in body.Blocks)
            foreach (HStmt statement in block.Statements)
                if (!walk.Statement(statement)) return false;
        return true;
    }

    internal static bool TryVisit(HStmt statement, Action<HExpr> visitor) => new Walk(visitor).Statement(statement);
    internal static bool TryVisit(HExpr? expression, Action<HExpr> visitor) => new Walk(visitor).Value(expression);

    private sealed class Walk(Action<HExpr> visitor)
    {
        private int _remaining = 100000;

        internal bool Statement(HStmt statement) => statement switch
        {
            HAssign assignment => Value(assignment.Target) && Value(assignment.Value),
            HEval evaluation => Value(evaluation.Expression),
            HReturn returned => Value(returned.Value),
            HThrow thrown => Value(thrown.Exception),
            HBranch branch => Value(branch.Condition),
            HSwitch choice => Value(choice.Value),
            HJump or HEndFinally => true,
            _ => false,
        };

        internal bool Value(HExpr? expression, int depth = 0)
        {
            if (expression == null) return true;
            if (--_remaining < 0 || depth > 64) return false;
            bool Child(HExpr? child) => Value(child, depth + 1);
            bool complete = expression switch
            {
                HConst or HLocal or HArg or HMemberToken => true,
                HField field => Child(field.Object),
                HElement element => Child(element.Array) && Child(element.Index),
                HArrayLength length => Child(length.Array),
                HAddressOf address => Child(address.Target),
                HDeref dereference => Child(dereference.Pointer),
                HUnary unary => Child(unary.Operand),
                HBinary binary => Child(binary.Left) && Child(binary.Right),
                HCompare compare => Child(compare.Left) && Child(compare.Right),
                HConv conversion => Child(conversion.Operand),
                HCall call => Child(call.This) && call.Arguments.All(Child),
                HNewObject creation => creation.Arguments.All(Child),
                HNewArray array => Child(array.Length),
                HTypeExpr typed => Child(typed.Operand),
                HMethodPointer pointer => Child(pointer.VirtualOn),
                HCachedDelegate cache => Child(cache.Cache) && Child(cache.Creation),
                HSelect select => Child(select.Condition) && Child(select.WhenTrue) && Child(select.WhenFalse),
                HOpaque opaque => opaque.Operands.All(Child),
                _ => false,
            };
            if (complete) visitor(expression);
            return complete;
        }
    }
}
