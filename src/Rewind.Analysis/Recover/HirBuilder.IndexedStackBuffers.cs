using Rewind.Analysis.Passes;
using Rewind.Analysis.Abi;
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
            if (value.IsConst) return true;
            if (value.Type == VT.I1 && value.Op is Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU or
                Op.FCmpEq or Op.FCmpLt or Op.FCmpLe or Op.FCmpUnord or Op.AddOvfS or Op.AddOvfU or Op.SubOvfS or Op.SubOvfU or
                Op.MulOvfS or Op.MulOvfU) return true; // a predicate is 0/1, not a truncated address
            if (value.Op == Op.Proj && IndexedFrameScalarReturn(value)) return true;
            if (value.Op == Op.Load && value.In.Length == 1 && FrameOffsets(value.In[0], at) is { Frame: true } from)
                return from.Range.Low >= start && from.Range.High + value.Type.Bytes() <= end;
            if (ByteBufferValueType(value, [], 0) is { } known)
                return known is not ByRefSig && RuntimeIndependentStorage(known, unmanaged: true);
            if (value.Op is Op.ZExt or Op.SExt or Op.Trunc or Op.BitsToF or Op.FToBits or Op.FExt or Op.FTrunc or
                Op.SIntToF or Op.UIntToF or Op.FToSInt or Op.FToUInt && value.In.Length == 1)
                return IndexedFrameScalar(value.In[0], start, end, at, active, depth + 1);
            if (value.Op is Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or Op.Shl or Op.ShrS or Op.ShrU or
                Op.Phi or Op.Select or Op.Concat or Op.Neg or Op.Not or Op.FAdd or Op.FSub or Op.FMul or Op.FDiv or
                Op.FNeg or Op.FAbs or Op.FSqrt or Op.FMin or Op.FMax)
                return value.In.All(input => IndexedFrameScalar(input, start, end, at, active, depth + 1));
            return false;
        }
        finally { active.Remove(value); }
    }

    // A raw projection's width or floating register does not prove that its bits are not a split GC
    // reference. Every listed managed target must return unmanaged storage through this exact result.
    private bool IndexedFrameScalarReturn(Node projection)
    {
        if (projection.In.Length != 1 || projection.In[0] is not
            { Op: Op.Call, Aux: CallInfo { Indirect: false, Intrinsic: null } call }) return false;
        var target = _p.Resolve(call.Target);
        var signatures = target.Methods.Select(method => _p.Abi.For(method, [], []))
            .Concat(target.Insts.Select(instance => _p.Abi.For(instance))).ToArray();
        return signatures.Length > 0 && signatures.All(Scalar);

        bool Scalar(MethodAbi abi)
        {
            if (!abi.Known || !RuntimeIndependentStorage(abi.ReturnType, unmanaged: true)) return false;
            long part = projection.Imm;
            if (abi.Return is ReturnKind.Integer or ReturnKind.StructInRegister)
                return part == CallResult.IntReturn;
            if (abi.Return == ReturnKind.StructInRegisterPair)
                return part is CallResult.IntReturn or CallResult.IntReturn2;
            if (abi.Return == ReturnKind.Float) return part == CallResult.FloatLane0;
            if (abi.Return == ReturnKind.Double) return part is CallResult.FloatLane0 or CallResult.FloatLane1;
            if (abi.Return != ReturnKind.FloatAggregate) return false;
            int member = part switch
            {
                CallResult.FloatLane0 or CallResult.FloatLane1 => 0,
                CallResult.Float1Lane0 or CallResult.Float1Lane1 => 1,
                CallResult.Float2Lane0 or CallResult.Float2Lane1 => 2,
                CallResult.Float3Lane0 or CallResult.Float3Lane1 => 3,
                _ => -1,
            };
            bool upper = part is CallResult.FloatLane1 or CallResult.Float1Lane1 or CallResult.Float2Lane1 or CallResult.Float3Lane1;
            return member >= 0 && member < abi.ReturnCount && (!upper || abi.ReturnIsDouble);
        }
    }

    private bool _planningIndexedFrameBuffers;
    private void PlanIndexedFrameBuffers()
    {
        _planningIndexedFrameBuffers = true;
        try { PlanIndexedFrameBuffersCore(); }
        finally
        {
            _planningIndexedFrameBuffers = false;
            // PlanAddressSpills can subsequently establish new _refLoads. Never reuse a negative
            // frame-provenance result from the earlier planning phase while emitting consumers.
            _frameOffsetProofs.Clear();
        }
    }

    // Consecutive native zero stores establish a logical extent independently of an inferred array type.
    // Every later access must fit that extent, and no address may escape to an unproved observer.
    private void PlanIndexedFrameBuffersCore()
    {
        if (NoStackBuffers || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 || _m.Image.Format != ImageFormat.Elf ||
            _fn.TryRegions.Count != 0 || _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 }) return;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Nodes).Where(node => !node.Dead).ToArray();
        // Spills have not been planned yet. A stored/returned frame address from anywhere in this
        // frame can later be reloaded and offset into a proposed interval; absence from _refLoads is
        // not an alias proof. Retain the native fallback until a separate whole-lifetime proof exists.
        if (nodes.Any(node => node.Op == Op.Store && node.In.Length == 2 && ContainsFixedFrame(node.In[1]) ||
            node.Op == Op.Return && node.In.Any(ContainsFixedFrame))) return;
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
                    // A finite ABI extent is not a non-retention contract: a lower base can be
                    // parked by the callee and later offset into this interval. Only a parameter
                    // proved not to consume an address is harmless here.
                    if (reach != 0) bad = true;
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
        return new PLocation(new HDeref(new HConv(HConvKind.U, pointer) { Type = _m.Sigs.Pointer(type) }) { Type = type, Unaligned = true }, type);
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
            locations[variable] = new HDeref(new HConv(HConvKind.U, pointer) { Type = _m.Sigs.Pointer(variable.Type) }) { Type = variable.Type, Unaligned = true };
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

    private readonly List<(int Start, int Size)> _indexedStackBuffers = [];

    private void PlanIndexedStackBuffers()
    {
        if (NoStackBuffers) return;
        var candidates = new List<(int Start, int Size)>();
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Nodes)
                if (!node.Dead && BlockCopies.Of(node, _p.Helpers, tail: true) is { IsCopy: false, Bytes: >= 8 and <= 65536 } fill &&
                    fill.Operand.IsConstValue(0) && IsFrameAddress(fill.Destination, out int start))
                    candidates.Add((start, fill.Bytes));
        // Compilers also expand a stackalloc clear into scalar stores. Derive
        // only their exact contiguous byte coverage, within the same block.
        // Keep the original stores and loop; allocation adds no initialization.
        foreach (Block block in _fn.Blocks)
        {
            var zeros = new List<(int Start, int Size)>();
            foreach (Node node in block.Nodes)
                if (!node.Dead && node.Op == Op.Store && node.In[1].IsConstValue(0) &&
                    IsFrameAddress(node.In[0], out int at) && node.In[1].Type.Bytes() is > 0 and <= 16)
                    zeros.Add((at, node.In[1].Type.Bytes()));
            candidates.AddRange(ContiguousStackClears(zeros));
        }
        foreach (var (start, size) in candidates.Distinct().OrderByDescending(x => x.Size))
        {
            long end = (long)start + size;
            if (_stackBuffers.Any(kv => start < (long)kv.Key + kv.Value.Size && kv.Key < end) ||
                _fakeBoxes.Any(kv => start < (long)kv.Key + _header + Math.Max(1, _p.Layouts.SizeOf(kv.Value).Size) && kv.Key < end)) continue;
            bool safe = true, indexed = false;
            foreach (var (offset, type) in _frameTypes)
            {
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known) { safe = false; break; }
                if (offset >= end || (long)offset + layout.Size <= start) continue;
                if (offset < start || (long)offset + layout.Size > end || !IsUnmanagedBlockType(type)) { safe = false; break; }
            }
            if (!safe) continue;
            foreach (Block block in _fn.Blocks)
            {
                foreach (Node node in block.Nodes)
                {
                    if (node.Dead) continue;
                    if (node.Op is Op.Load or Op.Store)
                    {
                        // Planning must not evaluate arbitrary loads or incomplete
                        // phis before DeclarePhis. Restrict discovery to original
                        // syntactic entry-SP addresses, keeping their scalar terms.
                        if (RawStackAnchor(node.In[0], 0) is not { } anchor) continue;
                        long at = anchor.Offset;
                        if (at < start || at >= end) continue;
                        if (anchor.Indexed) indexed = true;
                        int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                        if (at + width > end) { safe = false; break; }
                    }
                    if (node.Op is not (Op.Call or Op.TailCall) || node.Aux is not CallInfo info || BlockCopies.Of(node, _p.Helpers, tail: true) != null) continue;
                    for (int i = 0; i < node.In.Length && i < info.Slots.Count; i++)
                    {
                        if (!IsFrameAddress(node.In[i], out int handed) || handed < start || handed >= end) continue;
                        var slot = info.Slots[i];
                        int position = slot.Kind == ArgSlotKind.IntReg ? slot.Index :
                            slot.Kind == ArgSlotKind.Stack ? slot.Index + _fn.Regs.FirstStackPosition : -1;
                        // Calls on typed locals keep the ordinary struct route. This
                        // rule is deliberately restricted to pointer/native consumers.
                        if (position < 0 || ReferenceParameterAt(info, position) &&
                            !IsExactByteReferenceArgument(info, position))
                        {
                            if (position >= 0) NoteIndexedBufferReuse(start, size, node, handed);
                            safe = false;
                            break;
                        }
                    }
                    if (!safe) break;
                }
                if (!safe) break;
            }
            if (!safe || !indexed) continue;
            TypeSig pointer = _m.Sigs.Pointer(_byte);
            _stackBuffers[start] = (size, _h.NewLocal(pointer, "buffer"));
            _indexedStackBuffers.Add((start, size));
        }
    }

    internal static List<(int Start, int Size)> ContiguousStackClears(IEnumerable<(int Start, int Size)> stores)
    {
        var ranges = new List<(int Start, int Size)>();
        long begin = 0, end = 0;
        bool active = false;
        foreach (var (start, size) in stores.OrderBy(x => x.Start))
        {
            if (size <= 0 || (long)start + size > int.MaxValue) continue;
            if (!active || start > end)
            {
                if (active && end - begin is >= 8 and <= 65536) ranges.Add(((int)begin, (int)(end - begin)));
                begin = start; end = (long)start + size; active = true;
            }
            else end = Math.Max(end, (long)start + size);
        }
        if (active && end - begin is >= 8 and <= 65536) ranges.Add(((int)begin, (int)(end - begin)));
        return ranges;
    }

    private (long Offset, bool Indexed)? RawStackAnchor(Node node, int depth)
    {
        if (depth > 24) return null;
        if (StackOffsetOf(node, 0) is int fixedOffset) return (fixedOffset, false);
        if (node.Op == Op.Phi && node.Type == VT.I64)
        {
            // Identity-only phi cycles keep their original pointer. Traverse
            // the complete phi component and require every external input to
            // have the same independently established stack anchor. A closed
            // cycle with no external seed establishes nothing.
            var pending = new Stack<Node>();
            var seen = new HashSet<Node>();
            pending.Push(node);
            (long Offset, bool Indexed)? common = null;
            bool induction = false;
            while (pending.Count > 0)
            {
                Node incoming = pending.Pop();
                if (!seen.Add(incoming)) continue;
                if (incoming.Op == Op.Phi && incoming.Type == VT.I64)
                {
                    if (incoming.In.Length == 0) return null;
                    foreach (Node input in incoming.In) pending.Push(input);
                    continue;
                }
                // A pointer phi advanced by a constant retains the external
                // seed's frame anchor; the original phi is still the index.
                // Do not accept different bases, truncations or arbitrary cycles.
                if (incoming.Type == VT.I64 && incoming.Op == Op.Add && incoming.In.Length == 2 &&
                    ((ReferenceEquals(incoming.In[0], node) && incoming.In[1].IsConst) ||
                     (ReferenceEquals(incoming.In[1], node) && incoming.In[0].IsConst)))
                {
                    induction = true;
                    continue;
                }
                var anchor = RawStackAnchor(incoming, depth + 1);
                if (anchor == null || common != null && common.Value != anchor.Value) return null;
                common = anchor;
            }
            return common is { } seed ? (seed.Offset, seed.Indexed || induction) : null;
        }
        if (node.Type != VT.I64 || node.In.Length != 2 || node.Op is not (Op.Add or Op.Sub)) return null;
        var left = RawStackAnchor(node.In[0], depth + 1);
        var right = RawStackAnchor(node.In[1], depth + 1);
        if (left != null && right != null) return null;
        if (left is { } a)
        {
            if (node.In[1].IsConst) return (unchecked(a.Offset + (node.Op == Op.Add ? 1 : -1) * IrBuilder.SImm(node.In[1])), a.Indexed);
            return (a.Offset, true);
        }
        if (node.Op == Op.Add && right is { } b)
        {
            if (node.In[0].IsConst) return (unchecked(b.Offset + IrBuilder.SImm(node.In[0])), b.Indexed);
            return (b.Offset, true);
        }
        return null;
    }

    private HExpr? FixedStackBufferPointer(AddressParts parts)
    {
        if (parts.BaseSem is not SFrame frame || parts.Scale < 0) return null;
        long offset = (long)frame.Offset + parts.Offset;
        if (offset < int.MinValue || offset > int.MaxValue) return null;
        HExpr? pointer = BufferAddress((int)offset);
        if (pointer == null && parts.Index != null)
        {
            // The reverse walk of an existing raw allocation may start at its
            // legal one-past endpoint. Keep the original byte index unchanged;
            // this does not create a new allocation or enlarge its extent.
            var ending = _stackBuffers.Where(pair => (long)pair.Key + pair.Value.Size == offset).ToArray();
            if (ending.Length == 1)
            {
                var buffer = ending[0].Value;
                pointer = new HBinary(HBinaryOp.Add,
                    new HLocal(buffer.Pointer) { Type = buffer.Pointer.Type },
                    new HConst(buffer.Size, _int)) { Type = buffer.Pointer.Type };
            }
        }
        if (pointer == null) return null;
        if (parts.Index == null) return pointer;
        HExpr index = new HConv(HConvKind.I8, Value(parts.Index)) { Type = _long };
        if (parts.Scale != 1) index = new HBinary(HBinaryOp.Mul, index, new HConst(parts.Scale, _long)) { Type = _long };
        return new HBinary(HBinaryOp.Add, pointer, index) { Type = pointer.Type };
    }
}
