using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A MethodInfo pointer can circulate through several phis before a later class-ready
    // guard. Resolve a closed family only when every external value is the same exact
    // registered method slot. This describes provenance; it never forwards a native load.
    private MethodMetadata? MethodMetadataSlotPhiFamily(Node root, int depth, HashSet<Node> open)
    {
        if (program.Model.Image.PointerSize != 8 || _fn.Blocks.Count == 0 || depth >= 24) return null;
        var cfg = new Cfg(_fn);
        var seen = new HashSet<Node>();
        var grounded = new HashSet<Node>();
        var users = new Dictionary<Node, List<Node>>();
        var pending = new Stack<Node>();
        pending.Push(root);
        MethodMetadata? common = null;
        ulong commonSlot = 0;
        while (pending.TryPop(out Node? raw))
        {
            Node node = Resolve(raw);
            if (!seen.Add(node)) continue;
            if (seen.Count > 512 || node.Dead || node.Type != VT.I64) return null;
            if (node.Op == Op.Phi)
            {
                if (node.Block is not { } block || !_fn.Blocks.Contains(block) || !cfg.IsReachable(block) ||
                    !block.Phis.Contains(node) || node.In.Length == 0 || node.In.Length != block.Preds.Count ||
                    node.In.Any(input => input.Type != VT.I64) || block.Preds.Distinct().Count() != block.Preds.Count ||
                    block.Preds.Any(predecessor => !_fn.Blocks.Contains(predecessor) || !cfg.IsReachable(predecessor) ||
                        !predecessor.Succs.Contains(block))) return null;
                for (int index = 0; index < node.In.Length; index++)
                {
                    Node source = Resolve(node.In[index]);
                    // A real incoming value must be available at its corresponding edge.
                    // In particular, an initial edge cannot borrow a later loop definition.
                    if (source.Op != Op.SlotValue && (source.Block is not { } definition ||
                        !cfg.Dominates(definition, block.Preds[index]))) return null;
                    if (!users.TryGetValue(source, out List<Node>? uses)) users[source] = uses = [];
                    uses.Add(node);
                    pending.Push(source);
                }
                continue;
            }

            // A canonical SlotValue carries the original slot identity. A real read must
            // still belong to a reachable instruction in this function. Params, arithmetic,
            // another class's field and initializer returns are not external seeds here.
            if (node.Op == Op.Load)
            {
                if (node.In.Length != 1 || node.Aux != null || node.Block is not { } block ||
                    !_fn.Blocks.Contains(block) || !cfg.IsReachable(block) || !block.Nodes.Contains(node)) return null;
            }
            else if (node.Op != Op.SlotValue || node.In.Length != 0) return null;
            if (!MetadataPointerSlot(node, out ulong slot) || (slot & 7) != 0 ||
                !program.Model.Image.IsMapped(slot, 8) || common != null && slot != commonSlot ||
                MethodMetadataOf(node, depth + 1, open) is not { } incoming ||
                common != null && !SameMethodMetadata(common, incoming)) return null;
            common ??= incoming;
            commonSlot = slot;
            grounded.Add(node);
        }
        if (common == null) return null;
        // Every component must reach a real method-slot leaf. A seed on another incoming
        // branch cannot turn an independent, seedless phi cycle into a method pointer.
        return EveryReadinessNodeGrounded(seen, grounded, users) ? common : null;
    }
}
