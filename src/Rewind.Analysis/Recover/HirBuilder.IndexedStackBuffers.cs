using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record IndexedFrameBuffer(int Start, int Size, HVar Pointer);
    private readonly Dictionary<int, IndexedFrameBuffer> _indexedFrameBuffers = [];
    private readonly Dictionary<Node, IndexedFrameBuffer> _indexedFrameAddresses = [];

    private bool OrdinaryFrameMemory(Node node)
    {
        if (node.Addr < _fn.Address || node.Addr >= _fn.End || _fn.End - node.Addr < 4 ||
            (node.Addr & 3) != 0 || !_m.Image.TrySpan(node.Addr, 4, out _)) return false;
        uint word = _m.Image.U32(node.Addr);
        return (word & 0x3B000000u) == 0x39000000u || // unsigned immediate, integer or FP
            (word & 0x3B800000u) == 0x29000000u ||   // ordinary offset LDP/STP
            (word & 0x3B200C00u) is 0x38000000u or 0x38200800u; // unscaled or register offset, no writeback
    }

    private bool IndexedFrameScalar(Node value, int start, int end, Node at, HashSet<Node> active, int depth = 0)
    {
        if (depth > 24 || !active.Add(value)) return false;
        try
        {
            if (_sem.TryGetValue(value, out Sem? semantic))
            {
                if (semantic is SVal { Type: { } type })
                    return type is not ByRefSig && RuntimeIndependentStorage(type, unmanaged: true);
                if (semantic is not SJunk) return false; // never turn a managed reference into raw bytes
            }
            if (value.IsConst || value.Type.IsFloat()) return true;
            if (value.Type.IsInt() && value.Type.Bytes() <= 4) return true; // cannot hold a complete 64-bit GC reference
            if (value.Op == Op.Load && value.In.Length == 1 && FrameOffsets(value.In[0], at) is { Frame: true } from)
                return from.Range.Low >= start && from.Range.High + value.Type.Bytes() <= end;
            if (ByteBufferValueType(value, [], 0) is { } known)
                return known is not ByRefSig && RuntimeIndependentStorage(known, unmanaged: true);
            if (value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1)
                return IndexedFrameScalar(value.In[0], start, end, at, active, depth + 1);
            if (value.Op is Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or Op.Shl or Op.ShrS or Op.ShrU or
                Op.Phi or Op.Select or Op.Neg or Op.Not)
                return value.In.All(input => IndexedFrameScalar(input, start, end, at, active, depth + 1));
            return false;
        }
        finally { active.Remove(value); }
    }

    // Consecutive native zero stores establish a logical extent independently of an inferred array type.
    // Every later access must fit that extent, and no address may escape to an unproved observer.
    private void PlanIndexedFrameBuffers()
    {
        if (NoStackBuffers || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf ||
            _fn.TryRegions.Count != 0 || _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 }) return;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Nodes).Where(node => !node.Dead).ToArray();
        var proposals = new List<(int Start, int End, Node Last, HashSet<Node> Stores)>();
        foreach (Block block in _fn.Blocks)
        {
            var zeroes = new List<(int Start, int End, Node Node)>();
            void Finish()
            {
                if (zeroes.Count == 0) return;
                var ordered = zeroes.OrderBy(zero => zero.Start).ToArray();
                int first = 0;
                while (first < ordered.Length)
                {
                    int last = first + 1, end = ordered[first].End;
                    while (last < ordered.Length && ordered[last].Start <= end)
                    { end = Math.Max(end, ordered[last].End); last++; }
                    int start = ordered[first].Start;
                    if (start < 0 && end <= 0 && end - start is >= 8 and <= 4096)
                    {
                        HashSet<Node> stores = ordered[first..last].Select(zero => zero.Node).ToHashSet();
                        Node final = stores.MaxBy(node => _position[node])!;
                        proposals.Add((start, end, final, stores));
                    }
                    first = last;
                }
                zeroes.Clear();
            }
            foreach (Node node in block.Nodes)
            {
                if (node.Dead) continue;
                if (node.Op == Op.Store && node.In.Length == 2 && node.In[1].IsConstValue(0) &&
                    node.In[1].Type.Bytes() is 1 or 2 or 4 or 8 && StackOffsetOf(node.In[0], 0) is int start &&
                    start <= int.MaxValue - node.In[1].Type.Bytes() && OrdinaryFrameMemory(node))
                    zeroes.Add((start, start + node.In[1].Type.Bytes(), node));
                else if (node.IsEffect || node.IsTerminator) Finish();
            }
            Finish();
        }
        foreach (var proposal in proposals.OrderBy(p => p.End - p.Start))
        {
            int start = proposal.Start, end = proposal.End, size = end - start;
            if (proposal.Last.Block == null || !_cfg.IsReachable(proposal.Last.Block)) continue;
            if (_stackBuffers.Any(pair => (long)pair.Key < end && (long)start < (long)pair.Key + pair.Value.Size)) continue;
            bool bad = false, indexed = false;
            foreach (var (offset, type) in _frameTypes)
            {
                if (offset >= end) continue;
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known || layout.Size <= 0) { bad = true; break; }
                if ((long)offset + layout.Size <= start) continue;
                if (offset < start || (long)offset + layout.Size > end || !RuntimeIndependentStorage(type, unmanaged: true))
                { bad = true; break; }
            }
            if (bad || _rawCells.Any(cell => (long)cell.Key < end && (long)cell.Key + cell.Value > start &&
                (cell.Key < start || (long)cell.Key + cell.Value > end)) || _fakeBoxes.Any(box => box.Key < end &&
                (long)box.Key + _header + Math.Max(1, _p.Layouts.SizeOf(box.Value).Size) > start)) continue;

            var derived = new HashSet<Node>();
            foreach (Node node in nodes)
            {
                if (node.Op is Op.Load or Op.Store && node.In.Length > 0)
                {
                    FrameOffsetProof? address = FrameOffsets(node.In[0], node);
                    if (address == null) { bad = true; break; }
                    if (address.Frame)
                    {
                        int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (address.Range.Low < end && address.Range.High + width > start)
                        {
                            if (width is not (1 or 2 or 4 or 8) || address.Range.Low < start || address.Range.High + width > end ||
                                !OrdinaryFrameMemory(node) || !proposal.Stores.Contains(node) && !ReferenceDefinitionDominates(proposal.Last, node) ||
                                node.Op == Op.Store && !IndexedFrameScalar(node.In[1], start, end, node, []))
                            { bad = true; break; }
                            indexed |= StackOffsetOf(node.In[0], 0) == null;
                        }
                    }
                }
                FrameOffsetProof? value = FrameOffsets(node, node);
                if (value is { Frame: true } && value.Range.Low < end && value.Range.High >= start) derived.Add(node);
            }
            if (bad || !indexed) continue;
            var pending = new Queue<Node>(derived);
            while (pending.TryDequeue(out Node? address) && !bad)
            {
                if (!_uses.TryGetValue(address, out List<Node>? users)) continue;
                foreach (Node user in users)
                {
                    if (user.Dead) continue;
                    for (int input = 0; input < user.In.Length; input++)
                    {
                        if (!ReferenceEquals(user.In[input], address)) continue;
                        if (user.Op is Op.Load or Op.Store && input == 0)
                        {
                            int width = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
                            if (FrameOffsets(address, user) is not { Frame: true } access ||
                                access.Range.Low < start || access.Range.High + width > end) { bad = true; break; }
                            continue;
                        }
                        if (user.Op is Op.Add or Op.Sub or Op.And or Op.Or or Op.Xor or Op.Phi &&
                            FrameOffsets(user, user) is { Frame: true })
                        {
                            if (derived.Add(user)) pending.Enqueue(user);
                            continue;
                        }
                        // A raw pointer/Span/call escape needs its own exact lifetime and extent contract.
                        // Unknown signatures, stores of an address, returns and numeric address observations stay native.
                        bad = true; break;
                    }
                    if (bad) break;
                }
            }
            if (bad) continue;
            // A call may reach the interval from an earlier fixed-frame address even without a syntactic
            // dependency on an address inside it. Unknown reach is conservative up to the end of the frame.
            var protocols = new Dictionary<Node, InvokerProtocol>();
            foreach (Node call in nodes.Where(node => node.Op is Op.Call or Op.TailCall))
                for (int input = 0; input < call.In.Length && !bad; input++)
                {
                    FrameOffsetProof? address = FrameOffsets(call.In[input], call);
                    if (address == null) { bad = true; break; }
                    if (!address.Frame || address.Range.Low >= end) continue;
                    int reach = InvokerInputReach(call, input, protocols);
                    if (reach != 0 && (reach < 0 || address.Range.High + reach > start)) bad = true;
                }
            if (bad) continue;
            TypeSig pointer = _m.Sigs.Pointer(_byte);
            var buffer = new IndexedFrameBuffer(start, size, _h.NewLocal(pointer, "buffer"));
            _indexedFrameBuffers[start] = buffer;
            _stackBuffers[start] = (size, buffer.Pointer);
            foreach (Node address in derived) _indexedFrameAddresses[address] = buffer;
        }
    }

    private HExpr IndexedFramePointer(IndexedFrameBuffer buffer, HExpr absoluteOffset)
    {
        HExpr relative = new HBinary(HBinaryOp.Sub, absoluteOffset, new HConst((long)buffer.Start, _long)) { Type = _long };
        HExpr index = new HConv(HConvKind.I, relative) { Type = _nint };
        return new HBinary(HBinaryOp.Add, new HLocal(buffer.Pointer) { Type = buffer.Pointer.Type }, index) { Type = buffer.Pointer.Type };
    }

    private HExpr? IndexedFrameOffsetExpression(Node value, Node root, Node at, IndexedFrameBuffer buffer, HashSet<Node> active, int depth = 0)
    {
        if (depth > 32 || !active.Add(value)) return null;
        try
        {
            if (StackOffsetOf(value, 0) is int fixedOffset) return new HConst((long)fixedOffset, _long);
            if (_refLoads.TryGetValue(value, out Node? parked))
                return IndexedFrameOffsetExpression(parked, root, at, buffer, active, depth + 1);
            if (FrameOffsets(value, at) is not { } proof) return null;
            if (!proof.Frame) return WideIndexValue(value);
            if (!ReferenceEquals(value, root))
            {
                HExpr? saved = _capturedValues.TryGetValue(value, out var capture) ? capture.Item2
                    : value.Op == Op.Phi && _sem.GetValueOrDefault(value) is SVal { Expr: HLocal local } ? local : null;
                if (saved?.Type is PointerSig)
                {
                    HExpr delta = new HBinary(HBinaryOp.Sub, new HConv(HConvKind.I8, saved) { Type = _long },
                        new HConv(HConvKind.I8, new HLocal(buffer.Pointer) { Type = buffer.Pointer.Type }) { Type = _long }) { Type = _long };
                    return new HBinary(HBinaryOp.Add, delta, new HConst((long)buffer.Start, _long)) { Type = _long };
                }
                if (_materialize.Contains(value) || value.Op == Op.Phi) return null;
            }
            if (value.In.Length != 2 || value.Op is not (Op.Add or Op.Sub or Op.And or Op.Or or Op.Xor)) return null;
            HExpr? left = IndexedFrameOffsetExpression(value.In[0], root, at, buffer, active, depth + 1);
            HExpr? right = IndexedFrameOffsetExpression(value.In[1], root, at, buffer, active, depth + 1);
            if (left == null || right == null) return null;
            HBinaryOp op = value.Op switch { Op.Add => HBinaryOp.Add, Op.Sub => HBinaryOp.Sub, Op.And => HBinaryOp.And, Op.Or => HBinaryOp.Or, _ => HBinaryOp.Xor };
            return new HBinary(op, left, right) { Type = _long };
        }
        finally { active.Remove(value); }
    }

    private HExpr? IndexedFrameAddress(Node address, int size)
    {
        if (_indexedFrameBuffers.Count == 0) return null;
        Node at = _node ?? address;
        FrameOffsetProof? proof = FrameOffsets(address, at);
        if (proof is not { Frame: true }) return null;
        IndexedFrameBuffer? buffer = _indexedFrameAddresses.GetValueOrDefault(address);
        buffer ??= _indexedFrameBuffers.Values.FirstOrDefault(item => proof.Range.Low >= item.Start &&
            proof.Range.High + Math.Max(1, size) <= (long)item.Start + item.Size);
        if (buffer == null || size > 0 && (proof.Range.Low < buffer.Start || proof.Range.High + size > (long)buffer.Start + buffer.Size)) return null;
        if (_capturedValues.TryGetValue(address, out var saved) && saved.Item2.Type is PointerSig) return saved.Item2;
        HExpr? offset = IndexedFrameOffsetExpression(address, address, at, buffer, []);
        return offset == null ? null : IndexedFramePointer(buffer, offset);
    }

    private Place? IndexedFramePlace(Node address, int size)
    {
        if (size is not (1 or 2 or 4 or 8) || IndexedFrameAddress(address, size) is not { } pointer) return null;
        TypeSig type = TypeForBits(VTExtensions.IntOfBytes(size));
        return new PLocation(new HDeref(new HConv(HConvKind.U, pointer) { Type = _m.Sigs.Pointer(type) }) { Type = type }, type);
    }

    private void ShareIndexedFrameStorage()
    {
        if (_indexedFrameBuffers.Count == 0) return;
        var locations = new Dictionary<HVar, HExpr>();
        var removed = new List<(int Offset, string TypeKey)>();
        foreach (var (key, variable) in _frameVars)
        {
            IndexedFrameBuffer? buffer = _indexedFrameBuffers.Values.FirstOrDefault(item =>
                key.Offset >= item.Start && key.Offset < (long)item.Start + item.Size);
            if (buffer == null) continue;
            var layout = _p.Layouts.SizeOf(variable.Type);
            if (!layout.Known || layout.Size <= 0 || (long)key.Offset + layout.Size > (long)buffer.Start + buffer.Size ||
                !RuntimeIndependentStorage(variable.Type, unmanaged: true))
            {
                Problem("indexed stack buffer acquired an unproved managed or overlapping view");
                continue;
            }
            HExpr pointer = IndexedFramePointer(buffer, new HConst((long)key.Offset, _long));
            locations[variable] = new HDeref(new HConv(HConvKind.U, pointer) { Type = _m.Sigs.Pointer(variable.Type) }) { Type = variable.Type };
            removed.Add(key);
        }
        foreach (HBlock block in _h.Blocks)
            foreach (HStmt statement in block.Statements)
                EnumeratorLoops.Rewrite(statement, expression => expression is HLocal local && locations.TryGetValue(local.Variable, out HExpr? place)
                    ? HirCopy.Of(place) : null);
        foreach (var key in removed) _frameVars.Remove(key);
        foreach (int offset in _frameVotes.Keys.ToArray())
            if (_indexedFrameBuffers.Values.Any(buffer => offset >= buffer.Start && offset < (long)buffer.Start + buffer.Size) &&
                _frameVotes[offset].All(type => RuntimeIndependentStorage(type, unmanaged: true))) _frameVotes.Remove(offset);
    }
}
