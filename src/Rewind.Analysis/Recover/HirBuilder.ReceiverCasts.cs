using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The same SSA object can be checked as different subclasses on disjoint
    // paths. A global single-type vote loses both facts. Select only the exact
    // required type, then prove that its check precedes this particular use.
    private TypeSig? CheckedReceiverClassHere(Node obj, TypeSig required)
    {
        if (!IsReference(required) || _cfg == null || _block == null || !_cfg.IsReachable(_block)) return null;
        var checks = new HashSet<Block>();
        foreach (CastFact fact in _l.Normalization.Casts)
        {
            if (!ReferenceEquals(fact.Object, obj) || !_cfg.IsReachable(fact.At) ||
                EvalKlass(fact.Klass) is not { } type || type.Key != required.Key) continue;
            if (ReferenceEquals(fact.At, _block) && _node != null && _position.TryGetValue(_node, out int here))
            {
                int check = CheckPosition(_block, fact.From, fact.Over);
                if (check <= here || SafeToReorder(_block, here, check, obj)) return required;
            }
            checks.Add(fact.At);
        }
        if (checks.Count == 0) return null;
        // Do not use _castAtStart: that cache intentionally combines all types
        // of an object, whereas this query needs only checks of `required`.
        var seen = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(_fn.Entry);
        while (pending.Count != 0)
        {
            Block next = pending.Pop();
            if (!seen.Add(next)) continue;
            if (ReferenceEquals(next, _block)) return null;
            if (checks.Contains(next)) continue;
            foreach (Block successor in next.Succs) pending.Push(successor);
        }
        return required;
    }
}
