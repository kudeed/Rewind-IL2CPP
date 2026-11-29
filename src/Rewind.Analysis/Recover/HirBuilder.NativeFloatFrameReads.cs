using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A proved byte-reading helper need not receive an invented Vector3 local. The native compiler
    // can keep its three float words in an eight-byte scalar cell followed by a four-byte cell.
    // Recover only the actual initialized storage, never a recomputation of a store's old operand.
    private bool NativeFloatFrameReads(Node call, Node pointer, out HExpr? first, out HExpr? pair)
    {
        first = pair = null;
        if (call.Block == null || _fn.TryRegions.Count != 0 || _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 } ||
            !InvokerFrame(pointer, out int start) || start >= 0 || (long)start + 12 > 0 ||
            FrameConflicts.Any(at => at >= start && at < (long)start + 12) ||
            !NativeFloatFrameUnescaped(call, start)) return false;
        // A competing managed/unknown view cannot be converted into numeric byte fragments.
        var extents = new List<(long Start, long End)>();
        foreach (var (at, type) in _frameTypes)
        {
            if (at >= (long)start + 12) continue;
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if ((long)at + extent.Size <= start) continue;
            if (FrameConflicts.Contains(at) || !RuntimeIndependentStorage(type, unmanaged: true) ||
                extents.Any(other => at < other.End && other.Start < (long)at + extent.Size)) return false;
            extents.Add((at, (long)at + extent.Size));
        }
        var writes = new Node?[12];
        int missing = 12, budget = 1024;
        Block block = call.Block;
        int before = block.Nodes.IndexOf(call);
        var visited = new HashSet<Block>();
        while (missing != 0)
        {
            if (before < 0 || !visited.Add(block) || visited.Count > 16 || !_cfg.IsReachable(block)) return false;
            for (int i = before - 1; i >= 0 && missing != 0; i--)
            {
                Node node = block.Nodes[i];
                if (node.Dead) continue;
                if (--budget < 0) return false;
                if (node.Op == Op.Store && node.In.Length == 2)
                {
                    if (!InvokerFrame(node.In[0], out int at)) return false;
                    int width = node.In[1].Type.Bytes();
                    if (width is not (1 or 2 or 4 or 8)) return false;
                    long lo = Math.Max(start, (long)at), hi = Math.Min((long)start + 12, (long)at + width);
                    if (lo >= hi) continue;
                    if (!PlainMemoryPartOperation(node, width) ||
                        !IndexedFrameScalar(node.In[1], start, start + 12, node, [])) return false;
                    for (int b = (int)(lo - start); b < hi - start; b++)
                        if (writes[b] == null) { writes[b] = node; missing--; }
                }
                else if (node.Op is Op.Call or Op.TailCall || node.IsEffect && node.Op != Op.Load || node.IsTerminator &&
                    node.Op is not (Op.Jump or Op.Branch or Op.Switch)) return false;
            }
            if (missing == 0) break;
            if (block.Preds.Count != 1) return false;
            block = block.Preds[0];
            before = block.Nodes.Count;
        }
        var values = new HExpr[3];
        for (int index = 0; index < values.Length; index++)
        {
            int at = start + index * 4;
            Node store = writes[index * 4]!;
            if (!Enumerable.Range(index * 4, 4).All(b => ReferenceEquals(writes[b], store)) ||
                !InvokerFrame(store.In[0], out int written) || written > at || (long)at + 4 > (long)written + store.In[1].Type.Bytes() ||
                WrittenFrameField(store, at, new(index * 4, 4, index == 0 ? _float : _uint, [])) is not { } value) return false;
            values[index] = value;
        }
        first = values[0];
        // These are nonthrowing reads of already emitted private scalar storage. Combining their
        // bits at the native pair-read point does not introduce an address, a type, or a new load of
        // the source that originally supplied the stores. The complete ulong is captured before cctor.
        HExpr low = new HConv(HConvKind.U8, values[1]) { Type = _ulong };
        HExpr high = new HConv(HConvKind.U8, values[2]) { Type = _ulong };
        pair = new HBinary(HBinaryOp.Or, low,
            new HBinary(HBinaryOp.Shl, high, new HConst(32, _int)) { Type = _ulong }) { Type = _ulong };
        return true;
    }

    private bool NativeFloatFrameUnescaped(Node observed, int start)
    {
        long end = (long)start + 12;
        var preceding = new HashSet<Block>();
        var work = new Stack<Block>(); work.Push(observed.Block!);
        while (work.TryPop(out Block? block))
        {
            if (!preceding.Add(block)) continue;
            if (preceding.Count > 2048) return false;
            foreach (Block predecessor in block.Preds) work.Push(predecessor);
        }
        if (observed.Block!.Succs.Any(preceding.Contains)) return false; // no hidden later iteration
        var protocols = new Dictionary<Node, InvokerProtocol>();
        var cache = new Dictionary<Node, bool>();
        bool Derived(Node value, HashSet<Node> active)
        {
            if (cache.TryGetValue(value, out bool known)) return known;
            if (active.Count >= 64 || !active.Add(value)) return true;
            bool found = InvokerFrame(value, out int offset) && offset >= start && offset < end;
            if (!found && value.Op is not (Op.Param or Op.Const or Op.Load or Op.Proj or Op.SlotValue or Op.Idiom))
                found = value.In.Any(input => Derived(input, active));
            active.Remove(value); cache[value] = found; return found;
        }
        foreach (Block block in preceding)
            foreach (Node node in block.Phis.Concat(block.Nodes))
            {
                if (node.Dead) continue;
                if (ReferenceEquals(node, observed)) break;
                if (node.Op is Op.Call or Op.TailCall)
                {
                    if (node.Aux is not CallInfo info || info.Slots.Count != node.In.Length ||
                        info.Slots.Distinct().Count() != info.Slots.Count) return false;
                    bool? sameReader = null;
                    bool Reader()
                    {
                        if (sameReader is bool known) return known;
                        if (info.Indirect) { sameReader = false; return false; }
                        if (!_nativeFloatLengths.TryGetValue(info.Target, out NativeFloatLength? operation))
                            _nativeFloatLengths[info.Target] = operation = NativeFloatLength.Recognize(_p, info.Target);
                        sameReader = operation != null;
                        return sameReader.Value;
                    }
                    for (int input = 0; input < node.In.Length; input++)
                    {
                        Node value = node.In[input];
                        bool derived = Derived(value, []);
                        bool frame = InvokerFrame(value, out int frameAt);
                        if (!derived && !frame) continue;
                        if (Reader() && info.Slots[input] != new ArgSlot(ArgSlotKind.IntReg, 0)) continue;
                        if (derived)
                        {
                            if (!Reader() || !frame || frameAt != start) return false;
                        }
                        else if (frame && frameAt < end)
                        {
                            int reach = InvokerInputReach(node, input, protocols);
                            if (reach < 0 || (long)frameAt + reach > start) return false;
                        }
                    }
                    continue;
                }
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!Derived(node.In[input], [])) continue;
                    if (node.Op is Op.Load or Op.Store && input == 0 && InvokerFrame(node.In[0], out _)) continue;
                    if (node.Op == Op.Add && node.In.Length == 2 && node.In[1 - input].IsConst ||
                        node.Op == Op.Sub && input == 0 && node.In.Length == 2 && node.In[1].IsConst) continue;
                    if (node.Op == Op.Phi && InvokerFrame(node, out int at) &&
                        node.In.All(value => InvokerFrame(value, out int part) && part == at)) continue;
                    return false;
                }
            }
        return true;
    }

}
