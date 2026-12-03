using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal static class UniformPhiDescriptor
{
    // Every external leaf must resolve to the same descriptor. Cyclic phi
    // edges carry identity only; a cycle with no descriptor leaf proves nothing.
    internal static T? Resolve<T>(Node root, Func<Node, T?> leaf, Func<T, T, bool> same) where T : class
    {
        var seen = new HashSet<Node>();
        var work = new Stack<Node>(); work.Push(root);
        T? common = null;
        while (work.TryPop(out Node? node))
        {
            if (!seen.Add(node)) continue;
            if (seen.Count > 512 || node.Type != root.Type) return null;
            if (node.Op == Op.Phi)
            {
                if (node.In.Length == 0) return null;
                foreach (Node input in node.In) work.Push(input);
                continue;
            }
            if (leaf(node) is not { } value || common != null && !same(common, value)) return null;
            common ??= value;
        }
        return common;
    }
}
