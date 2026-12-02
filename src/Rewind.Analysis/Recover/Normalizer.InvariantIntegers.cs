using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private bool InvariantInteger(Node value, out ulong result) => InvariantInteger(value, 0, [], out result);

    private bool InvariantInteger(Node value, int depth, HashSet<Node> open, out ulong result)
    {
        result = 0;
        value = Resolve(value);
        if (value.Dead || !value.Type.IsInt() || depth > 24) return false;
        if (value.IsConst) { result = value.UImm; return value.In.Length == 0 && value.Aux == null; }
        if (!open.Add(value)) return false;
        try
        {
            if (value.Op == Op.Phi) return InvariantPhiInteger(value, depth, open, out result);
            if (value.Aux == null && value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1 &&
                InvariantInteger(value.In[0], depth + 1, open, out ulong narrow))
            {
                int bits = value.In[0].Type.Bits();
                if (value.Op == Op.SExt && bits > 0 && bits < 64 && (narrow & (1UL << (bits - 1))) != 0)
                    narrow |= ~value.In[0].Type.Mask();
                result = narrow & value.Type.Mask();
                return true;
            }
            if (value.Aux == null && value.Op == Op.Add && value.In.Length == 2 &&
                InvariantInteger(value.In[0], depth + 1, open, out ulong left) &&
                InvariantInteger(value.In[1], depth + 1, open, out ulong right))
            {
                result = unchecked(left + right) & value.Type.Mask();
                return true;
            }
            if (value.Op == Op.Load && value.In.Length == 1 && value.Type.Bytes() is 1 or 2 or 4 or 8 &&
                InvariantInteger(value.In[0], depth + 1, open, out ulong address))
            {
                NativeImage image = program.Model.Image;
                int bytes = value.Type.Bytes();
                if (image.SectionAt(address) is not { IsExecutable: false } section || !image.IsMapped(address, bytes) ||
                    section.End - address < (ulong)bytes || section.IsWritable && !image.IsReadOnlyAfterLoad(address)) return false;
                result = bytes switch { 1 => image.U8(address), 2 => image.U16(address), 4 => image.U32(address), _ => image.U64(address) };
                return true;
            }
            return false;
        }
        finally { open.Remove(value); }
    }

    // A family of loop phis can preserve one constant even though none is a direct self phi.
    // Only plain equal-width phi edges participate in the cycle. Arithmetic, loads, or conversions
    // through a cycle are rejected, and every component must reach a real constant incoming value.
    private bool InvariantPhiInteger(Node value, int depth, HashSet<Node> open, out ulong result)
    {
        result = 0;
        var phis = new HashSet<Node>();
        var leaves = new List<(Node Phi, Node Value)>();
        var users = new Dictionary<Node, HashSet<Node>>();
        var pending = new Stack<Node>();
        pending.Push(value);
        HashSet<Block>? reachable = null;
        bool IsReachable(Block block) => (reachable ??= ReachableBlocks()).Contains(block);
        while (pending.Count != 0)
        {
            Node phi = pending.Pop();
            if (!phis.Add(phi)) continue;
            if (phis.Count > 256 || phi.Dead || phi.Type != value.Type ||
                phi.Op != Op.Phi || phi.Block is not { } block || !block.Phis.Contains(phi) ||
                !IsReachable(block) || phi.In.Length != block.Preds.Count || phi.In.Length is < 2 or > 16 ||
                block.Preds.Distinct().Count() != block.Preds.Count ||
                block.Preds.Any(predecessor => !IsReachable(predecessor) || !predecessor.Succs.Contains(block))) return false;
            foreach (Node raw in phi.In)
            {
                Node input = Resolve(raw);
                if (input.Type != value.Type) return false;
                if (input.Op == Op.Phi)
                {
                    if (!users.TryGetValue(input, out HashSet<Node>? uses)) users[input] = uses = [];
                    uses.Add(phi);
                    pending.Push(input);
                }
                else leaves.Add((phi, input));
            }
        }
        var blocked = new HashSet<Node>(open);
        blocked.UnionWith(phis);
        var grounded = new HashSet<Node>();
        bool seeded = false;
        foreach (var (phi, input) in leaves)
        {
            if (!InvariantInteger(input, depth + 1, blocked, out ulong constant) ||
                seeded && constant != result) return false;
            seeded = true;
            result = constant;
            grounded.Add(phi);
        }
        if (!seeded) return false;
        var ready = new Queue<Node>(grounded);
        while (ready.Count != 0)
            if (users.TryGetValue(ready.Dequeue(), out HashSet<Node>? uses))
                foreach (Node user in uses)
                    if (grounded.Add(user)) ready.Enqueue(user);
        return grounded.Count == phis.Count;
    }
}
