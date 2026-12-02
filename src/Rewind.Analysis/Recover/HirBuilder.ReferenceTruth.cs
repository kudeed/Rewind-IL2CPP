using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Native (a | b) == 0 asks only whether both references are null. This does not give the OR a
    // numeric meaning: every use must be an exact zero test, and both native reference values must
    // already be held in locals/arguments. In particular, do not reread fields or short-circuit a load.
    private Sem? ReferenceOrTruth(Node node)
    {
        if (node.Dead || node.Aux != null || node.Op != Op.Or || node.Type.Bytes() != _ptr || node.In.Length != 2 ||
            node.In.Any(n => n.Dead || n.Type != node.Type) ||
            !_uses.TryGetValue(node, out List<Node>? users)) return null;
        bool ZeroTest(Node use)
        {
            if (use.Dead || use.Aux != null || use.Type != VT.I1 ||
                use.Op is not (Op.CmpEq or Op.CmpNe) || use.In.Length != 2) return false;
            Node zero;
            if (ReferenceEquals(use.In[0], node)) zero = use.In[1];
            else if (ReferenceEquals(use.In[1], node)) zero = use.In[0];
            else return false;
            return !zero.Dead && zero.Aux == null && zero.In.Length == 0 &&
                zero.Type == node.Type && zero.IsConstValue(0);
        }
        var expected = users.Where(n => !n.Dead).ToHashSet();
        if (expected.Count == 0 || !expected.All(ZeroTest)) return null;
        // The use table can precede later IR changes. Verify all actual consumers so
        // a numeric use cannot observe this truth-only representation.
        var actual = new HashSet<Node>();
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>(_fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Concat(_fn.Params.Values).Concat(_fn.StackParams.Values));
        while (pending.TryPop(out Node? use))
        {
            if (use.Dead || !seen.Add(use)) continue;
            if (seen.Count > 8192) return null;
            foreach (Node input in use.In)
            {
                if (ReferenceEquals(input, node))
                {
                    if (!ZeroTest(use)) return null;
                    actual.Add(use);
                }
                pending.Push(input);
            }
        }
        if (!actual.SetEquals(expected)) return null;
        if (Eval(node.In[0]) is not SVal { Expr: HLocal or HArg } left || !IsReference(left.Type) ||
            Eval(node.In[1]) is not SVal { Expr: HLocal or HArg } right || !IsReference(right.Type)) return null;
        HExpr NonNull(HExpr value) => new HCompare(HCompareOp.Ne, value, new HConst(null, value.Type)) { Type = _bool };
        return new SVal(new HBinary(HBinaryOp.Or, NonNull(left.Expr), NonNull(right.Expr)) { Type = _bool });
    }
}
