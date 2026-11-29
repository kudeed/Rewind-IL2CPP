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
        if (node.Op != Op.Or || node.Type.Bytes() != _ptr || node.In.Length != 2 ||
            !_uses.TryGetValue(node, out List<Node>? users) || users.Count == 0) return null;
        foreach (Node use in users)
        {
            if (use.Dead) continue;
            if (use.Op is not (Op.CmpEq or Op.CmpNe) || use.In.Length != 2 ||
                !(ReferenceEquals(use.In[0], node) && use.In[1].IsConstValue(0) ||
                  ReferenceEquals(use.In[1], node) && use.In[0].IsConstValue(0))) return null;
        }
        if (Eval(node.In[0]) is not SVal { Expr: HLocal or HArg } left || !IsReference(left.Type) ||
            Eval(node.In[1]) is not SVal { Expr: HLocal or HArg } right || !IsReference(right.Type)) return null;
        HExpr NonNull(HExpr value) => new HCompare(HCompareOp.Ne, value, new HConst(null, value.Type)) { Type = _bool };
        return new SVal(new HBinary(HBinaryOp.Or, NonNull(left.Expr), NonNull(right.Expr)) { Type = _bool });
    }
}
