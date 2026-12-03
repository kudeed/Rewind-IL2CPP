using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, Node?> _guardedScalarOrigins = [];
    private readonly Dictionary<(Block Guard, Block Safe, Block Use), bool> _guardedCellEdges = [];

    private bool GuardedCellEdgeDominates(Block guard, Block safe, Block use)
    {
        var key = (guard, safe, use);
        if (_guardedCellEdges.TryGetValue(key, out bool found)) return found;
        var seen = new HashSet<Block>(); var pending = new Stack<Block>();
        pending.Push(_fn.Entry);
        while (pending.TryPop(out Block? block))
        {
            if (!seen.Add(block)) continue;
            if (ReferenceEquals(block, use)) return _guardedCellEdges[key] = false;
            foreach (Block next in block.Succs)
                if (!ReferenceEquals(block, guard) || !ReferenceEquals(next, safe)) pending.Push(next);
        }
        return _guardedCellEdges[key] = true;
    }

    // An unsigned guard is useful even when a later narrow decrement wraps.
    // This bound does not assume the counter is positive.
    private long? GuardedCellUpper(Node value, Block use)
    {
        if (value.Op == Op.Load && OriginalGuardedScalarOrigin(value) is { } original) value = original;
        long? upper = null;
        foreach (Block guard in _fn.Blocks)
        {
            if (guard.Succs.Count != 2 || guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                branch.In[0].In.Length != 2) continue;
            Node test = branch.In[0]; long maximum; int arm;
            if (test.Op == Op.CmpLtU && test.In[0].IsConst && ReferenceEquals(test.In[1], value))
            { maximum = IrBuilder.SImm(test.In[0]); arm = 1; }
            else if (test.Op == Op.CmpLeU && test.In[0].IsConst && ReferenceEquals(test.In[1], value))
            { maximum = IrBuilder.SImm(test.In[0]) - 1; arm = 1; }
            else if (test.Op == Op.CmpLtU && ReferenceEquals(test.In[0], value) && test.In[1].IsConst)
            { maximum = IrBuilder.SImm(test.In[1]) - 1; arm = 0; }
            else continue;
            if (maximum is < 0 or > 65536 || !GuardedCellEdgeDominates(guard, guard.Succs[arm], use)) continue;
            upper = Math.Min(upper ?? maximum, maximum);
        }
        return upper;
    }

    // This is a non-overlap proof for one actual store, not a declaration that
    // its address is inside a scratch object. Preserve both pieces when u32
    // arithmetic wraps, and check each piece against the private scalar cell.
    private bool GuardedStackStoreOutside(Node store, long cellStart, long cellEnd)
    {
        if (_fn.TryRegions.Count != 0 || store is not { Op: Op.Store, In.Length: 2 } ||
            store.Block is not { } use || store.In[1].Type.Bytes() is not (> 0 and <= 16)) return false;
        int width = store.In[1].Type.Bytes();
        List<(long Min, long Max)>? Ranges(Node value, int depth)
        {
            if (depth > 12 || value.Type != VT.I64) return null;
            if (value.Op is Op.Shl or Op.Mul && value.In.Length == 2 && value.In[1].IsConst)
            {
                long factor;
                if (value.Op == Op.Shl)
                {
                    if (value.In[1].Imm is < 0 or > 16) return null;
                    factor = 1L << (int)value.In[1].Imm;
                }
                else
                {
                    factor = IrBuilder.SImm(value.In[1]);
                    if (factor is <= 0 or > 65536) return null;
                }
                if (Ranges(value.In[0], depth + 1) is not { } parts ||
                    parts.Any(p => p.Min < 0 || p.Max > (long.MaxValue - 16) / factor)) return null;
                return parts.Select(p => (p.Min * factor, p.Max * factor)).ToList();
            }
            if (value.Op == Op.ZExt && value.In.Length == 1 && value.In[0].Type == VT.I32)
            {
                Node word = value.In[0]; long delta = 0;
                if (word.Op == Op.Add && word.In.Length == 2 && word.In[1].IsConst)
                {
                    delta = unchecked((int)(uint)word.In[1].Imm);
                    word = word.In[0];
                }
                if (delta is < -65536 or > 65536) return null;
                if (word is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } && word.In[0].Type == VT.I64)
                    word = word.In[0];
                if (GuardedCellUpper(word, use) is not { } bound) return null;
                long first = delta, last = bound + delta, modulus = 1L << 32;
                if (last < 0) return [(first + modulus, last + modulus)];
                if (first < 0) return [(0, last), (first + modulus, modulus - 1)];
                if (last >= modulus) return [(first, modulus - 1), (0, last - modulus)];
                return [(first, last)];
            }
            return GuardedCellUpper(value, use) is { } top ? [(0, top)] : null;
        }
        Node address = store.In[0];
        if (address is not { Op: Op.Add, Type: VT.I64, In.Length: 2 }) return false;
        for (int side = 0; side < 2; side++)
        {
            if (StackOffsetOf(address.In[side], 0) is not int start ||
                Ranges(address.In[1 - side], 0) is not { Count: > 0 } ranges) continue;
            long relativeStart = cellStart - start, relativeEnd = cellEnd - start;
            if (ranges.All(p => p.Min >= relativeEnd || p.Max + width <= relativeStart)) return true;
        }
        return false;
    }

    // Prove the actual last full store on paths to this load. The predecessor
    // walk stops at that store's block (a later loop iteration redefines the
    // cell); writes after this load cannot be silently ignored on a cycle.
    private Node? OriginalGuardedScalarOrigin(Node load)
    {
        if (_guardedScalarOrigins.TryGetValue(load, out Node? prior)) return prior;
        _guardedScalarOrigins[load] = null;
        if (_fn.TryRegions.Count != 0 || load is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } ||
            load.Block is not { } use || StackOffsetOf(load.In[0], 0) is not int slot || slot >= 0)
            return null;
        long end = (long)slot + 8;
        bool Overlap(long at, long bytes) => at < end && slot < at + bytes;
        Node? stored = null;
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
            if (!node.Dead && node.Op == Op.Store && StackOffsetOf(node.In[0], 0) is int at &&
                Overlap(at, node.In[1].Type.Bytes()))
            {
                if (stored != null || at != slot || node.In[1].Type != VT.I64 ||
                    node.In[1].Op != Op.Phi) return null;
                stored = node;
            }
        if (stored?.Block is not { } home || !_cfg.Dominates(home, use) ||
            ReferenceEquals(home, use) && home.Nodes.IndexOf(stored) >= home.Nodes.IndexOf(load)) return null;

        var forward = new Stack<Block>(use.Succs); var reached = new HashSet<Block>();
        while (forward.TryPop(out Block? next))
        {
            if (ReferenceEquals(next, home)) continue;
            if (ReferenceEquals(next, use)) return null;
            if (reached.Add(next)) foreach (Block successor in next.Succs) forward.Push(successor);
        }
        var window = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(use);
        while (pending.TryPop(out Block? block))
        {
            if (!window.Add(block) || ReferenceEquals(block, home)) continue;
            if (block.Preds.Count == 0 || !_cfg.IsReachable(block)) return null;
            foreach (Block predecessor in block.Preds) pending.Push(predecessor);
        }
        if (!window.Contains(home)) return null;
        foreach (Block block in window)
        {
            int first = ReferenceEquals(block, home) ? block.Nodes.IndexOf(stored) + 1 : 0;
            int last = ReferenceEquals(block, use) ? block.Nodes.IndexOf(load) : block.Nodes.Count;
            for (int i = first; i < last; i++)
            {
                Node node = block.Nodes[i];
                if (node.Dead) continue;
                if (node.Op == Op.Store)
                {
                    if (StackOffsetOf(node.In[0], 0) is int at)
                    { if (Overlap(at, node.In[1].Type.Bytes())) return null; }
                    else if (RawStackAnchor(node.In[0], 0) != null &&
                        !PackedIndexAddressOutside(node.In[0], slot, end) &&
                        !GuardedStackStoreOutside(node, slot, end)) return null;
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
                        { if (writes && (bytes < 0 || Overlap(at, bytes))) return null; }
                        else if (!_frameTypes.TryGetValue(at, out var type) ||
                            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } size ||
                            Overlap(at, size.Size)) return null;
                    }
                    else if (RawStackAnchor(node.In[input], 0) != null &&
                        !OriginalDynamicStackClearOutside(node, input, slot)) return null;
                }
            }
        }
        foreach (Block block in _fn.Blocks)
        foreach (Node address in block.Nodes)
        {
            if (address.Dead || StackOffsetOf(address, 0) is not int at || at < slot || at >= end ||
                !_uses.TryGetValue(address, out var users)) continue;
            foreach (Node useNode in users)
                if (!useNode.Dead && (useNode.Op is not (Op.Load or Op.Store) ||
                    !ReferenceEquals(useNode.In[0], address) ||
                    useNode.Op == Op.Store && ReferenceEquals(useNode.In[1], address))) return null;
        }
        return _guardedScalarOrigins[load] = stored.In[1];
    }

    internal int RecoverGuardedScalarSpills()
    {
        if (_fn.TryRegions.Count != 0) return 0;
        var replacements = new Dictionary<Node, Node>();
        var candidates = new HashSet<int>();
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Nodes)
            if (!node.Dead && node is { Op: Op.Store, In.Length: 2 } &&
                node.In[1] is { Op: Op.Phi, Type: VT.I64 } && StackOffsetOf(node.In[0], 0) is int at)
                candidates.Add(at);
        if (candidates.Count == 0) return 0;
        foreach (Block block in _fn.Blocks)
        foreach (Node load in block.Nodes)
            if (!load.Dead && load is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
                StackOffsetOf(load.In[0], 0) is int at && candidates.Contains(at) &&
                OriginalGuardedScalarOrigin(load) is { } source)
                replacements.Add(load, source);
        if (replacements.Count == 0) return 0;
        foreach (Block block in _fn.Blocks)
        foreach (Node node in block.Phis.Concat(block.Nodes))
            for (int input = 0; input < node.In.Length; input++)
                if (replacements.TryGetValue(node.In[input], out Node? source)) node.In[input] = source;
        foreach (Node load in replacements.Keys) load.Dead = true;
        return replacements.Count;
    }
}
