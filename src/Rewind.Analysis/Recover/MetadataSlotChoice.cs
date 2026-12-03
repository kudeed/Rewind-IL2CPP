using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>A finite, acyclic choice of independently known metadata slots.
/// A wide switch is bounded by graph size, not an arbitrary eight-input phi.</summary>
public static class MetadataSlotChoice
{
    public const int MaxPhiInputs = 128;
    public const int MaxNodes = 512;
    public const int MaxDepth = 16;

    public static bool IsProven(Node root, Func<Node, Node> resolve, Func<ulong, bool> isSlot)
    {
        int remaining = MaxNodes;
        var open = new HashSet<Node>();
        var proved = new Dictionary<Node, ulong>();
        return Visit(root, 0, ulong.MaxValue);

        bool Visit(Node source, int depth, ulong maximum)
        {
            if (--remaining < 0 || depth > MaxDepth) return false;
            Node node = resolve(source);
            if (node.Dead || node.Aux != null || !node.Type.IsInt() || node.Type.Bits() > 64)
                return false;
            if (node.Op == Op.Const)
                return node.In.Length == 0 && node.UImm <= maximum &&
                    node.UImm <= node.Type.Mask() && isSlot(node.UImm);
            if (proved.TryGetValue(node, out ulong provedMaximum) && maximum >= provedMaximum)
                return true;
            if (!open.Add(node)) return false;
            bool result;
            if (node.Op is Op.ZExt or Op.SExt && node.In.Length == 1 &&
                node.In[0].Type.IsInt() && node.In[0].Type.Bits() < node.Type.Bits())
            {
                // SlotRead strips widening nodes. This is valid only when that
                // widening preserves each slot's numeric address, including sign.
                int bits = node.In[0].Type.Bits() - (node.Op == Op.SExt ? 1 : 0);
                ulong limit = bits == 64 ? ulong.MaxValue : (1UL << bits) - 1;
                result = Visit(node.In[0], depth + 1, Math.Min(maximum, limit));
            }
            else if (node.Op == Op.Select && node.Block != null && node.In.Length == 3 &&
                node.In[0].Type == VT.I1 && node.In[1].Type == node.Type && node.In[2].Type == node.Type)
                result = Visit(node.In[1], depth + 1, maximum) &&
                    Visit(node.In[2], depth + 1, maximum);
            else if (node.Op == Op.Phi && node.Block is { } block &&
                node.In.Length == block.Preds.Count && node.In.Length is >= 2 and <= MaxPhiInputs &&
                node.In.All(input => input.Type == node.Type))
                result = node.In.All(input => Visit(input, depth + 1, maximum));
            else
                result = false;
            open.Remove(node);
            if (result) proved[node] = maximum;
            return result;
        }
    }
}
