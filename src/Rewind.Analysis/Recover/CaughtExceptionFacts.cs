using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

// A caught managed exception is non-null: throwing null constructs a
// NullReferenceException. The native CaughtWrapper idiom already denotes the
// runtime's successful begin-catch, not an arbitrary pointer-shaped value.
internal static class CaughtExceptionFacts
{
    internal static bool Run(Function function)
    {
        bool changed = false;
        foreach (Block block in function.Blocks)
            foreach (Node node in block.Nodes)
            {
                if (node.Dead || node.Op is not (Op.CmpEq or Op.CmpNe) || node.In.Length != 2) continue;
                Node value = node.In[0], zero = node.In[1];
                if (value.IsConstValue(0)) (value, zero) = (zero, value);
                if (!zero.IsConstValue(0) || !NonNull(value, [])) continue;
                node.Imm = node.Op == Op.CmpNe ? 1 : 0;
                node.Op = Op.Const;
                node.In = [];
                node.Aux = null;
                changed = true;
            }
        return changed;
    }

    private static bool NonNull(Node node, HashSet<Node> visiting)
    {
        if (node.Op == Op.Load && node.Type == VT.I64 && node.In.Length == 1 &&
            node.In[0] is { Op: Op.Idiom, Imm: (long)IdiomKind.CaughtWrapper, Aux: int }) return true;
        if (node.Op != Op.Phi || visiting.Count >= 32 || !visiting.Add(node)) return false;
        try
        {
            bool input = false;
            foreach (Node source in node.In)
            {
                if (ReferenceEquals(source, node)) continue;
                if (!NonNull(source, visiting)) return false;
                input = true;
            }
            return input;
        }
        finally { visiting.Remove(node); }
    }
}
