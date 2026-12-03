using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, Node?> _entryThreadPointerSpills = [];

    // Unlike a general EH spill, this private slot has one definition before
    // any call, control transfer or exception gate. Every normal and handler
    // block is checked for another writer. No handler reaching-value guess is
    // involved: all paths start after the same complete entry initialization.
    private Node? EntryThreadPointerSpill(Node load)
    {
        Node? Fail(string reason) { TraceTypeProof("entry-TLS", load, reason); return null; }
        if (_entryThreadPointerSpills.TryGetValue(load, out Node? cached)) return cached;
        _entryThreadPointerSpills[load] = null;
        if (_fn.TryRegions.Count == 0 || load is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } ||
            load.Block == null || StackOffsetOf(load.In[0], 0) is not int slot || slot >= 0 ||
            _fn.Entry.Scope != -1 || _fn.Entry.Preds.Count != 0) return Fail("shape/EH/entry");
        long end = (long)slot + 8;
        if (end > 0) return Fail("nonprivate-slot");
        bool Overlap(long at, long bytes) => at < end && slot < at + bytes;
        Node? stored = null;
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
        {
            if (node.Dead) continue;
            if (node.Op == Op.Store)
            {
                int width = node.In[1].Type.Bytes();
                if (width <= 0) return Fail($"unknown-store-width node={node.Id}");
                if (StackOffsetOf(node.In[0], 0) is int at)
                {
                    if (Overlap(at, width))
                    {
                        if (stored != null || at != slot || width != 8 ||
                            node.In[1] is not { Op: Op.Param, Type: VT.I64, Imm: A64Lifter.VarTpidr } ||
                            !ReferenceEquals(node.Block, _fn.Entry)) return Fail($"overlap-store node={node.Id} at={at} width={width}");
                        stored = node;
                    }
                }
                else if (RawStackAnchor(node.In[0], 0) != null &&
                    !PackedIndexAddressOutside(node.In[0], slot, end)) return Fail($"dynamic-store node={node.Id} address={node.In[0].Id}");

                // A fixed private-frame pointer stored as data could hide a
                // future writer behind an unrecognized reload. This entry-only
                // certificate deliberately does not support that extra alias.
                if (StackOffsetOf(node.In[1], 0) != null && !OriginalParkedFrameOutside(node, slot, end))
                    return Fail($"stored-frame-pointer node={node.Id}");
            }
            if (node.Op is not (Op.Call or Op.TailCall)) continue;
            for (int input = 0; input < node.In.Length; input++)
            {
                if (!TakesSpillInput(node, input)) continue;
                if (StackOffsetOf(node.In[input], 0) is int at)
                {
                    if (at >= end) continue;
                    if (OriginalSpanTransferOutside(node, input, at, slot, end)) continue;
                    if (BlockCopies.Access(node, input, _p.Helpers, out int bytes, out _, out bool writes))
                    {
                        if (writes && (bytes < 0 || Overlap(at, bytes))) return Fail($"block-copy node={node.Id} input={input} at={at} bytes={bytes}");
                    }
                    else if (!_frameTypes.TryGetValue(at, out var type) ||
                        _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } layout ||
                        Overlap(at, layout.Size)) return Fail($"typed-call node={node.Id} input={input} at={at}");
                }
                else if (RawStackAnchor(node.In[input], 0) != null &&
                    !OriginalDynamicStackClearOutside(node, input, slot)) return Fail($"dynamic-call node={node.Id} input={input} value={node.In[input].Id}");
            }
        }
        if (stored == null) return Fail("no-store");
        int position = _fn.Entry.Nodes.IndexOf(stored);
        if (position < 0 || _fn.Entry.Nodes.Take(position).Any(node => !node.Dead &&
            (node.Op is Op.Call or Op.TailCall || node.IsTerminator || Function.IsTryEntry(node)))) return Fail("entry-before-call/gate");
        if (!_cfg.Dominates(_fn.Entry, load.Block) ||
            ReferenceEquals(load.Block, _fn.Entry) && _fn.Entry.Nodes.IndexOf(load) <= position) return Fail("dominance");

        // The actual scalar's address is never handed out, stored, merged,
        // offset or returned. Reads retain their original timing until the
        // existing stack-guard rule folds the now-proven TLS address.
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
        return _entryThreadPointerSpills[load] = stored.In[1];
    }
}
