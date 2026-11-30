using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // Canonical metadata slots are immutable once initialized. A phi names
    // that same descriptor only when every pointer-width input has its exact
    // identity. This never equates game data or follows an unknown call.
    internal static (ulong Slot, int Field)? StableClassInitMetadataIdentity(Node value, Func<Node, Node> resolve,
        Func<Node, (ulong Slot, int Field)?> leaf)
    {
        var active = new HashSet<Node>();
        int budget = 128;
        return Visit(value);

        (ulong Slot, int Field)? Visit(Node node)
        {
            node = resolve(node);
            if (--budget < 0 || node.Type != VT.I64) return null;
            if (node.Op != Op.Phi) return leaf(node);
            if (node.Block is not { } block || !block.Phis.Contains(node) ||
                node.In.Length == 0 || node.In.Length != block.Preds.Count ||
                active.Count >= 32 || !active.Add(node)) return null;
            try
            {
                (ulong Slot, int Field)? common = null;
                foreach (Node input in node.In)
                {
                    var identity = Visit(input);
                    if (identity == null || common != null && common != identity) return null;
                    common ??= identity;
                }
                return common;
            }
            finally { active.Remove(node); }
        }
    }

    // A prior original metadata-only diamond has completed this class on
    // every path to the later head. A flag value is known set only if it was
    // read after that completion, or came from the seed's guarded hot edge.
    // Truncation/extension preserve bit zero; phi inputs keep their own edge.
    internal static Node? CompletedClassInitFlagCondition(Block later, Block seedHead, Block seedJoin,
        Node seedCondition, Node seedCall, (ulong Slot, int Field) identity, int bitflags,
        Func<Node, Node> resolve, Func<Node, (ulong Slot, int Field)?> metadataIdentity, Func<Block, bool> afterJoin,
        Func<Block, Block, bool> dominates)
    {
        if (later.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || later.Succs.Count != 2 ||
            BitZero(resolve(branch.In[0])) is not { } bits || BitZero(seedCondition) is not { } seedBits) return null;
        Node condition = resolve(branch.In[0]);
        Node seedFlag = Strip(seedBits);
        if (!ClassFlag(seedFlag)) return null;
        if (later.Scope != seedHead.Scope) return null;
        // No assumption about the later cold body or its data outputs is
        // required: the exact flag value itself is already proven set. This
        // also preserves nonempty hot paths and cold-only register spills.
        var active = new HashSet<Node>();
        int budget = 128;
        return Set(bits, null, null) ? condition : null;

        Node? BitZero(Node test)
        {
            test = resolve(test);
            if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.Type != VT.I1 || test.In.Length != 2 ||
                !resolve(test.In[1]).IsConstValue(0)) return null;
            Node mask = resolve(test.In[0]);
            return mask.Op == Op.And && mask.Type.IsInt() && mask.In.Length == 2 &&
                resolve(mask.In[1]).IsConstValue(1) ? resolve(mask.In[0]) : null;
        }

        Node Strip(Node node)
        {
            for (int depth = 0; depth < 32; depth++)
            {
                node = resolve(node);
                if (node.Op is not (Op.ZExt or Op.SExt or Op.Trunc) || node.In.Length != 1 ||
                    !node.Type.IsInt() || !node.In[0].Type.IsInt()) return node;
                int from = node.In[0].Type.Bits(), to = node.Type.Bits();
                if (node.Op == Op.Trunc ? to >= from : to <= from) return node;
                node = node.In[0];
            }
            return node;
        }

        bool ClassFlag(Node node)
        {
            if (node.Op != Op.Load || node.Type is not (VT.I8 or VT.I16) || node.In.Length != 1 ||
                node.Block is not { } owner || !owner.Nodes.Contains(node)) return false;
            Node address = resolve(node.In[0]);
            return address is { Op: Op.Add, Type: VT.I64, In.Length: 2 } &&
                resolve(address.In[1]).IsConstValue(bitflags) && metadataIdentity(resolve(address.In[0])) == identity;
        }

        bool Set(Node input, Block? edgeFrom, Block? edgeTo)
        {
            Node node = Strip(input);
            if (--budget < 0 || !node.Type.IsInt() || active.Count >= 32 || !active.Add(node)) return false;
            try
            {
                if (node.Op == Op.Phi)
                {
                    if (node.Block is not { } merge || !merge.Phis.Contains(node) || merge.Scope != seedHead.Scope ||
                        node.In.Length == 0 || node.In.Length != merge.Preds.Count ||
                        !dominates(merge, edgeFrom ?? later)) return false;
                    for (int i = 0; i < node.In.Length; i++)
                        if (node.In[i].Type != node.Type || !Set(node.In[i], merge.Preds[i], merge)) return false;
                    return true;
                }
                if (!ClassFlag(node)) return false;
                // This exact input is selected only on the seed's tested-hot
                // incoming edge. A stale pre-init flag on any other edge fails.
                if (ReferenceEquals(node, seedFlag) && ReferenceEquals(edgeFrom, seedHead) &&
                    ReferenceEquals(edgeTo, seedJoin)) return true;
                if (node.Block is { } block && afterJoin(block) && dominates(block, edgeFrom ?? later)) return true;
                // Cold re-read follows the successful original service in the
                // same basic block; a pre-call read cannot borrow completion.
                return ReferenceEquals(node.Block, seedCall.Block) && seedCall.Block is { } seedCold &&
                    ReferenceEquals(edgeFrom, seedCold) && ReferenceEquals(edgeTo, seedJoin) &&
                    seedCold.Nodes.IndexOf(seedCall) >= 0 && seedCold.Nodes.IndexOf(node) > seedCold.Nodes.IndexOf(seedCall);
            }
            finally { active.Remove(node); }
        }
    }
}
