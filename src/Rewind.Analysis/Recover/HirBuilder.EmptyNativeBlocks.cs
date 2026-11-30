using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A known native memset on the original zero-length arm touches no bytes.
    // Only a constant pointer/value and a pure expression of the tested SSA
    // value qualify: no load, call, argument evaluation or check is discarded.
    private bool EmptyNativeFillHere(Node call, Node destination, Node value, Node count)
    {
        if (!destination.IsConstValue(0) || !value.IsConst || call.Block is not { Scope: -1 } use) return false;
        static bool SameScalar(Node a, Node b, int depth = 0)
        {
            if (ReferenceEquals(a, b)) return true;
            return depth < 4 && a.Type == b.Type && a.Op == b.Op && a.In.Length == 1 && b.In.Length == 1 &&
                a.Op is Op.Trunc or Op.SExt or Op.ZExt && SameScalar(a.In[0], b.In[0], depth + 1);
        }
        static bool ZeroExpression(Node node, Node tested, int depth = 0)
        {
            if (node.IsConstValue(0) || SameScalar(node, tested)) return true;
            if (depth > 12 || node.Type is not (VT.I8 or VT.I16 or VT.I32 or VT.I64)) return false;
            if (node.Op is Op.Trunc or Op.SExt or Op.ZExt && node.In.Length == 1)
                return ZeroExpression(node.In[0], tested, depth + 1);
            if (node.Op is Op.Mul or Op.And && node.In.Length == 2)
                return node.In[0].IsConst && ZeroExpression(node.In[1], tested, depth + 1) ||
                       node.In[1].IsConst && ZeroExpression(node.In[0], tested, depth + 1);
            if (node.Op is Op.Shl or Op.ShrS or Op.ShrU && node.In.Length == 2 && node.In[1].IsConst)
                return ZeroExpression(node.In[0], tested, depth + 1);
            if (node.Op is Op.Add or Op.Sub or Op.Or or Op.Xor && node.In.Length == 2)
                return ZeroExpression(node.In[0], tested, depth + 1) && ZeroExpression(node.In[1], tested, depth + 1);
            return false;
        }
        foreach (Block guard in _fn.Blocks)
        {
            if (guard.Scope != -1 || guard.Succs.Count != 2 ||
                guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                branch.In[0] is not { Op: Op.CmpEq or Op.CmpNe, In.Length: 2 } test ||
                test.In[0].Type != test.In[1].Type) continue;
            Node tested = test.In[0], zero = test.In[1];
            if (tested.IsConstValue(0)) (tested, zero) = (zero, tested);
            if (!zero.IsConstValue(0) || !ZeroExpression(count, tested)) continue;
            Block safe = guard.Succs[test.Op == Op.CmpEq ? 0 : 1];
            if (ReferenceEquals(safe, guard.Succs[test.Op == Op.CmpEq ? 1 : 0])) continue;
            var seen = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(_fn.Entry);
            bool bypass = false;
            while (pending.TryPop(out Block? block))
            {
                if (!seen.Add(block)) continue;
                if (ReferenceEquals(block, use)) { bypass = true; break; }
                foreach (Block next in block.Succs)
                    if (!ReferenceEquals(block, guard) || !ReferenceEquals(next, safe)) pending.Push(next);
            }
            if (!bypass && _cfg.IsReachable(use)) return true;
        }
        return false;
    }
}
