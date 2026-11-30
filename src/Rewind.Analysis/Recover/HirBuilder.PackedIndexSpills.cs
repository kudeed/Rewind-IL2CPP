using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, Node?> _packedIndexSpillValues = [];
    private Func<Node, int, int?>? _packedIndexStackExtents;

    // A proof about the bits kept in a compiler scalar slot. It neither moves
    // the original read nor replaces the spill with a different runtime value.
    private Node? PackedIndexSpillValue(Node load)
    {
        Node? Fail(string reason) { TraceTypeProof("packed-spill", load, reason); return null; }
        if (_packedIndexSpillValues.TryGetValue(load, out Node? cached)) return cached;
        _packedIndexSpillValues[load] = null;
        if (load.Op != Op.Load || load.Type != VT.I64 || load.Block == null ||
            _fn.TryRegions.Count != 0 || StackOffsetOf(load.In[0], 0) is not int slot) return Fail("shape/EH/slot");
        long end = (long)slot + 8;
        bool Overlap(long at, long size) => at < end && slot < at + size;
        Node? stored = null;
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
        {
            if (node.Dead) continue;
            if (node.Op == Op.Store)
            {
                int width = node.In[1].Type.Bytes();
                if (StackOffsetOf(node.In[0], 0) is int at)
                {
                    if (!Overlap(at, width)) continue;
                    if (at != slot || node.In[1].Type != VT.I64 || stored != null) return Fail($"overlap-store node={node.Id} at={at} width={width}");
                    stored = node;
                }
                else if (RawStackAnchor(node.In[0], 0) != null &&
                         !PackedIndexAddressOutside(node.In[0], slot, end)) return Fail($"dynamic-store node={node.Id} address={node.In[0].Id}");
                // An address of the scalar itself must not be parked or escape.
                if (StackOffsetOf(node.In[1], 0) is int escaped && escaped >= slot && escaped < end) return Fail($"escaped-slot node={node.Id}");
            }
            if (node.Op is not (Op.Call or Op.TailCall)) continue;
            for (int i = 0; i < node.In.Length; i++)
            {
                if (!TakesSpillInput(node, i)) continue;
                if (StackOffsetOf(node.In[i], 0) is int at)
                {
                    if (at >= end) continue;
                    if (OriginalSpanTransferOutside(node, i, at, slot, end)) continue;
                    if (BlockCopies.Access(node, i, _p.Helpers, out int bytes, out _, out bool writes))
                    {
                        if (writes && (bytes < 0 || Overlap(at, bytes))) return Fail($"block-copy node={node.Id} input={i} at={at} bytes={bytes}");
                        continue;
                    }
                    if (!_frameTypes.TryGetValue(at, out var type) ||
                        _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } layout ||
                        Overlap(at, layout.Size)) return Fail($"typed-call node={node.Id} input={i} at={at}");
                }
                else if (RawStackAnchor(node.In[i], 0) != null &&
                    !OriginalDynamicStackClearOutside(node, i, slot)) return Fail($"dynamic-call node={node.Id} input={i} value={node.In[i].Id}");
            }
        }
        if (stored?.Block == null || !_cfg.Dominates(stored.Block, load.Block) ||
            ReferenceEquals(stored.Block, load.Block) &&
            stored.Block.Nodes.IndexOf(stored) >= load.Block.Nodes.IndexOf(load)) return null;

        // Every syntactic address inside the scalar must terminate in an exact
        // memory access. A derived address, call, phi, return or stored address
        // could make an otherwise unseen writer and invalidates this proof.
        foreach (Block block in _fn.Blocks)
        foreach (Node address in block.Nodes)
        {
            if (address.Dead || StackOffsetOf(address, 0) is not int at || at < slot || at >= end) continue;
            if (!_uses.TryGetValue(address, out var uses)) continue;
            foreach (Node use in uses)
                if (!use.Dead && (use.Op is not (Op.Load or Op.Store) ||
                    !ReferenceEquals(use.In[0], address) ||
                    use.Op == Op.Store && ReferenceEquals(use.In[1], address))) return Fail($"cell-escape address={address.Id} use={use.Id}");
        }
        return _packedIndexSpillValues[load] = stored.In[1];
    }

    private bool PackedIndexAddressOutside(Node address, long slot, long end)
    {
        _packedIndexStackExtents ??= BoundedStackEscapes.Analyze(_fn);
        var pending = new Stack<Node>(); var seen = new HashSet<Node>();
        pending.Push(address);
        while (pending.TryPop(out Node? node))
        {
            if (!seen.Add(node) || seen.Count > 64) continue;
            if (node.Op != Op.Add || node.In.Length != 2) continue;
            for (int side = 0; side < 2; side++)
                if (StackOffsetOf(node.In[side], 0) is int start &&
                    _packedIndexStackExtents(node, side) is int extent && extent > 0 &&
                    (start >= end || (long)start + extent <= slot)) return true;
            foreach (Node input in node.In) pending.Push(input);
        }
        return false;
    }
}
