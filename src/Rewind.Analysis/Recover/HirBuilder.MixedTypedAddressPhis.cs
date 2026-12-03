using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A native pointer-width phi can choose either a private frame snapshot or
    // the same NativeArray<T> element. T comes from BOTH original declarations;
    // neither an eight-byte access nor a copy's byte count invents its owner.
    private sealed record MixedTypedAddressPhi(TypeSig Owner, int Size, int Frame,
        Node Native, bool[] FrameWays);
    private readonly Dictionary<Node, MixedTypedAddressPhi> _mixedTypedAddressPhis = [];

    private void PlanMixedTypedAddressPhis()
    {
        if (NoPieceCopies || _ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            _fn.Blocks.Any(b => b.Scope != -1)) return;
        foreach (Node phi in _fn.Blocks.SelectMany(b => b.Phis))
        {
            if (phi.Dead || phi.Type != VT.I64 || phi.Block is not { } join ||
                phi.In.Length is < 2 or > 8 || phi.In.Length != join.Preds.Count ||
                !_cfg.IsReachable(join) || _mixedTypedAddressPhis.ContainsKey(phi)) continue;
            var nativeWays = phi.In.Where(n => StackOffsetOf(n, 0) == null).Distinct().ToArray();
            var frames = phi.In.Select(n => StackOffsetOf(n, 0)).Where(n => n.HasValue)
                .Select(n => n!.Value).Distinct().ToArray();
            if (nativeWays.Length != 1 || frames.Length != 1 ||
                !MixedNativeElementAddress(nativeWays[0], out TypeSig owner, out int size)) continue;
            int frame = frames[0];
            if (frame >= 0 || (long)frame + size > 0 ||
                !MixedFrameViewsCompatible(frame, size, owner)) continue;
            Node native = nativeWays[0];
            var ways = new bool[phi.In.Length];
            var initializers = new HashSet<PieceCopy>();
            bool safe = true;
            for (int edge = 0; edge < phi.In.Length; edge++)
            {
                Node incoming = phi.In[edge];
                if (incoming.Block is not { } at || at.Scope != -1 ||
                    !_cfg.Dominates(at, join.Preds[edge])) { safe = false; break; }
                if (ReferenceEquals(incoming, native)) continue;
                if (StackOffsetOf(incoming, 0) != frame) { safe = false; break; }
                ways[edge] = true;
                PieceCopy[] candidates = _pieceCopies.Values.Where(c => c.Size == size &&
                    ReferenceEquals(c.From, native) && StackOffsetOf(c.To, 0) == frame &&
                    MixedInitializationReaches(c, join.Preds[edge], join)).ToArray();
                if (candidates.Length != 1) { safe = false; break; }
                initializers.Add(candidates[0]);
            }
            if (!safe || !ways.Any(w => w) || ways.All(w => w)) continue;
            foreach (var destination in _frameTypes.Where(p => p.Value.Key == owner.Key).ToArray())
            {
                int target = destination.Key;
                if (target >= 0 || (long)target + size > 0 ||
                    (long)target < (long)frame + size && frame < (long)target + size ||
                    !MixedReassembledCopy(phi, target, owner, size, out PieceCopy copy, out var addresses) ||
                    !MixedPrivateFrameSafe(frame, size, phi, initializers, copy, addresses) ||
                    !MixedDestinationPaddingUnobserved(target, size, owner, copy) ||
                    _pieceCopies.Values.Any(old => old.Members.Any(copy.Members.Contains) &&
                        old.Members.Any(n => !copy.Members.Contains(n))) ||
                    copy.Members.Any(n => _forwardedCopies.ContainsKey(n) || _fillMembers.Contains(n) ||
                        _referenceSnapshotStores.Contains(n))) continue;

                // All rejection paths above are read-only. Only one frame owner
                // changes, and the compatibility check duplicates its full gate.
                if (!_frameTypes.TryGetValue(frame, out TypeSig? held) || held.Key != owner.Key)
                    if (!PromoteCompatibleFrameOwner(frame, size, owner, refine: false))
                        throw new InvalidOperationException("Proven mixed-address frame owner changed during planning");
                foreach (Node old in _pieceCopies.Where(p => p.Value.Members.Any(copy.Members.Contains))
                    .Select(p => p.Key).ToArray()) _pieceCopies.Remove(old);
                Node completes = copy.Members.Last(n => n.Op == Op.Store);
                _pieceCopies[completes] = copy;
                _pieceMembers.UnionWith(copy.Members);
                _mixedTypedAddressPhis.Add(phi, new(owner, size, frame, native, ways));
                _materialize.Add(native); // Snapshot the original address once, at its own node.
                foreach (Node address in addresses) _materialize.Remove(address);
                foreach (Node incoming in phi.In.Where(n => !ReferenceEquals(n, native)))
                    _materialize.Remove(incoming);
                break;
            }
        }
    }

    // Inspect original bound storage only. Evaluating a future buffer load here
    // would move its snapshot before its actual native program point.
    private bool MixedNativeElementAddress(Node address, out TypeSig owner, out int size)
    {
        owner = null!; size = 0;
        if (address.Op != Op.Add || address.Type != VT.I64 || address.In.Length != 2) return false;
        foreach (int side in new[] { 0, 1 })
        {
            Node buffer = address.In[side], cursor = address.In[1 - side];
            if (buffer.Op != Op.Load || buffer.Type != VT.I64 || buffer.In.Length != 1 ||
                buffer.Block == null || !ReferenceEquals(buffer.Block, address.Block) ||
                !_position.TryGetValue(buffer, out int loadAt) || !_position.TryGetValue(address, out int addressAt) ||
                loadAt >= addressAt || buffer.Block.Nodes.Skip(loadAt + 1).Take(addressAt - loadAt - 1)
                    .Any(n => !n.Dead && n.IsEffect)) continue;
            var (root, offset) = SplitAddress(buffer.In[0]);
            if (root.Op != Op.Param || offset < 0 || offset > int.MaxValue ||
                !_sem.TryGetValue(root, out Sem? meaning) || meaning is not SRef reference ||
                !IsStructType(reference.Type) || Open(reference.Type)) continue;
            HExpr location = reference.Location;
            TypeSig type = reference.Type;
            int inside = (int)offset;
            for (int depth = 0; depth < 12; depth++)
            {
                TypeLayout layout = _p.Layouts.Of(type);
                if (!layout.Known) break;
                FieldSlot[] fields = layout.Fields.Where(f => !f.Field.IsStatic && f.Size > 0 &&
                    f.Offset <= inside && (long)inside + _ptr <= (long)f.Offset + f.Size).ToArray();
                if (fields.Length != 1) break;
                FieldSlot field = fields[0];
                var value = new HField { Object = location, Field = field.Field, DeclaringType = type, Type = field.Type };
                int rest = inside - field.Offset;
                if (rest == 0 && field.Size == _ptr && NativeArrayBufferElement(value) is { } element &&
                    MixedNumericLayout(element, 0) &&
                    _p.Layouts.SizeOf(element) is { Known: true, Size: > 8 and <= 4096 } extent &&
                    MixedWholeElementCursor(cursor, extent.Size, address.Block))
                {
                    owner = element; size = extent.Size; return true;
                }
                if (!IsStructType(field.Type) || Open(field.Type)) break;
                location = value; type = field.Type; inside = rest;
            }
        }
        return false;
    }

    private bool MixedNumericLayout(TypeSig type, int depth)
    {
        if (depth > 12 || !ArrayAddressNumericLayout(type, depth)) return false;
        if (type is PrimitiveSig) return true;
        TypeLayout layout = _p.Layouts.Of(type);
        long end = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Offset < end || _p.Layouts.SizeOf(field.Type) is not { Known: true } extent ||
                extent.Size != field.Size || !MixedNumericLayout(field.Type, depth + 1)) return false;
            end = (long)field.Offset + field.Size;
        }
        return end <= layout.Size; // Padding stays inside a whole typed copy.
    }

    // An induction of multiples alone would silently accept an overflowing
    // native cursor. Match the bounded positive-I32 count loop as well.
    private bool MixedWholeElementCursor(Node cursor, int size, Block? use)
    {
        if (use == null) return false;
        if (cursor.IsConst) return IrBuilder.SImm(cursor) >= 0 &&
            cursor.UImm <= int.MaxValue && cursor.UImm % (ulong)size == 0;
        if (cursor.Op != Op.Phi || cursor.Type != VT.I64 || cursor.In.Length != 2 ||
            cursor.Block is not { } header || header.Preds.Count != 2 || !_cfg.Dominates(header, use)) return false;
        for (int seedEdge = 0; seedEdge < 2; seedEdge++)
        {
            Node initial = cursor.In[seedEdge], next = cursor.In[1 - seedEdge];
            Block seed = header.Preds[seedEdge], back = header.Preds[1 - seedEdge];
            if (!initial.IsConstValue(0) || next.Op != Op.Add || next.Type != VT.I64 || next.In.Length != 2 ||
                !ReferenceEquals(next.In[0], cursor) || !next.In[1].IsConstValue(size) ||
                !ReferenceEquals(next.Block, back) || back.Succs.Count != 2 ||
                !ReferenceEquals(back.Succs[0], header) ||
                back.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                branch.In[0] is not { Op: Op.CmpNe, In.Length: 2 } compare) continue;
            Node? end = ReferenceEquals(compare.In[1], next) ? compare.In[0] :
                ReferenceEquals(compare.In[0], next) ? compare.In[1] : null;
            if (end is not { Op: Op.Mul, Type: VT.I64, In.Length: 2 } ||
                !end.In[1].IsConstValue(size) ||
                end.In[0] is not { Op: Op.ZExt, Type: VT.I64, In.Length: 1 } extend ||
                extend.In[0].Type != VT.I32 || end.Block == null ||
                !_cfg.Dominates(end.Block, seed) || _cfg.Dominates(header, seed)) continue;
            Node count = extend.In[0];
            foreach (Block guard in _cfg.ReversePostOrder)
                if (guard.Succs.Count == 2 && guard.Terminator is { Op: Op.Branch, In.Length: 1 } test &&
                    test.In[0] is { Op: Op.CmpLtS, In.Length: 2 } less &&
                    ArrayAddressSameIndex(count, less.In[0]) && less.In[1].IsConstValue(1) &&
                    _cfg.Dominates(guard.Succs[1], seed) && _cfg.Dominates(guard.Succs[1], header))
                    return true;
        }
        return false;
    }

    // Record where each byte came from, including overlapping native loads.
    // Concat has high input 0 and low input 1. No arithmetic, shifts, masks,
    // constants or changed lanes qualify as an identity copy.
    private bool MixedCopyBytes(Node value, Node source, Block block, int size,
        HashSet<Node> members, out int[] bytes, int depth = 0)
    {
        bytes = [];
        int width = value.Type.Bytes();
        if (depth > 12 || value.Dead || !ReferenceEquals(value.Block, block) ||
            !value.Type.IsInt() || value.Type == VT.I1 || width is not (1 or 2 or 4 or 8)) return false;
        if (value.Op == Op.Load && value.In.Length == 1)
        {
            var (root, offset) = SplitAddress(value.In[0]);
            if (!ReferenceEquals(root, source) || offset < 0 || offset + width > size) return false;
            bytes = Enumerable.Range((int)offset, width).ToArray();
        }
        else if (value.Op == Op.Trunc && value.In.Length == 1 && value.In[0].Type.Bytes() > width &&
            MixedCopyBytes(value.In[0], source, block, size, members, out int[] original, depth + 1))
            bytes = original.Take(width).ToArray();
        else if (value.Op == Op.Concat && value.In.Length == 2 &&
            value.In[0].Type.Bytes() == width / 2 && value.In[1].Type.Bytes() == width / 2 &&
            MixedCopyBytes(value.In[1], source, block, size, members, out int[] low, depth + 1) &&
            MixedCopyBytes(value.In[0], source, block, size, members, out int[] high, depth + 1))
            bytes = low.Concat(high).ToArray();
        else return false;
        members.Add(value);
        return bytes.Length == width;
    }

    private bool MixedReassembledCopy(Node phi, int target, TypeSig owner, int size,
        out PieceCopy copy, out HashSet<Node> addresses)
    {
        copy = null!; addresses = [];
        Block block = phi.Block!;
        var members = new HashSet<Node>();
        var coverage = new bool[size];
        Node? to = null;
        foreach (Node store in block.Nodes.Where(n => !n.Dead && n.Op == Op.Store && n.In.Length == 2))
        {
            if (StackOffsetOf(store.In[0], 0) is not int at || at < target || at >= (long)target + size) continue;
            var part = new HashSet<Node>();
            if (!MixedCopyBytes(store.In[1], phi, block, size, part, out int[] bytes) ||
                (long)at + bytes.Length > (long)target + size) return false;
            for (int i = 0; i < bytes.Length; i++)
            {
                if (bytes[i] != at - target + i) return false;
                coverage[bytes[i]] = true;
            }
            part.Add(store); members.UnionWith(part);
            if (at == target) to = store.In[0];
        }
        if (to == null || !coverage.All(b => b) || members.Count > 128 ||
            !RebasedFrameConsumers(phi, out var accesses, out addresses) ||
            accesses.Any(a => a.Memory.Op != Op.Load || !members.Contains(a.Memory) ||
                a.Offset < 0 || (long)a.Offset + a.Width > size)) return false;
        foreach (Node value in members.Where(n => n.Op != Op.Store))
            if (!_uses.TryGetValue(value, out List<Node>? users) ||
                users.Any(n => !n.Dead && !members.Contains(n))) return false;
        if (members.Any(n => !_position.ContainsKey(n))) return false;
        Node[] loads = members.Where(n => n.Op == Op.Load).ToArray();
        Node[] stores = members.Where(n => n.Op == Op.Store).ToArray();
        if (loads.Length == 0 || stores.Length == 0 ||
            loads.Max(n => _position[n]) >= stores.Min(n => _position[n])) return false;
        foreach (Node value in members.Where(n => n.Op is Op.Trunc or Op.Concat or Op.Store))
            foreach (Node input in value.In.Where(members.Contains))
                if (_position[input] >= _position[value]) return false;
        int first = loads.Min(n => _position[n]), last = stores.Max(n => _position[n]);
        for (int index = first; index <= last; index++)
        {
            Node node = block.Nodes[index];
            if (!node.Dead && !members.Contains(node) &&
                (node.IsEffect || node.Op is Op.DivS or Op.DivU or Op.RemS or Op.RemU or Op.Undef))
                return false;
        }
        var ordered = members.OrderBy(n => _position[n]).ToList();
        copy = new PieceCopy { To = to, From = phi, Size = size, Members = ordered, Address = block.Nodes[last].Addr };
        return true;
    }

    private bool MixedInitializationReaches(PieceCopy copy, Block predecessor, Block join)
    {
        Node complete = copy.Members.Last();
        if (complete.Op != Op.Store || complete.Block is not { } initialized ||
            !_position.TryGetValue(complete, out int position) || !_cfg.Dominates(initialized, predecessor)) return false;
        var active = new HashSet<Block>();
        var done = new HashSet<Block>();
        bool Visit(Block block)
        {
            if (done.Contains(block)) return true;
            if (ReferenceEquals(block, join) || block.Scope != -1 || active.Count >= 32 || !active.Add(block)) return false;
            int first = ReferenceEquals(block, initialized) ? position + 1 : 0;
            for (int index = first; index < block.Nodes.Count; index++)
                if (!block.Nodes[index].Dead && block.Nodes[index].Op is Op.Load or Op.Store or Op.Call or Op.TailCall)
                    return false;
            if (!ReferenceEquals(block, initialized) &&
                (block.Preds.Count == 0 || block.Preds.Any(p => !_cfg.Dominates(initialized, p) || !Visit(p)))) return false;
            active.Remove(block); done.Add(block); return true;
        }
        return Visit(predecessor);
    }

    private bool MixedFrameViewsCompatible(int start, int size, TypeSig owner)
    {
        long end = (long)start + size;
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var (at, type) in views)
            {
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known || layout.Size <= 0) return false;
                if (at >= end || start >= (long)at + layout.Size) continue;
                if (at < start || (long)at + layout.Size > end ||
                    !CompatibleCopiedFrameView(owner, at - start, type, layout.Size)) return false;
            }
        foreach (var (key, variable) in _frameVars)
        {
            var layout = _p.Layouts.SizeOf(variable.Type);
            if (!layout.Known || layout.Size <= 0) return false;
            if (key.Offset < end && start < (long)key.Offset + layout.Size &&
                (key.Offset != start || variable.Type.Key != owner.Key)) return false;
        }
        return !_rawCells.Any(p => p.Value <= 0 || p.Key < end && start < (long)p.Key + p.Value) &&
            !_stackBuffers.Any(p => p.Key < end && start < (long)p.Key + p.Value.Size) &&
            !_fakeBoxes.Any(p => p.Key < end && start < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size));
    }

    private bool MixedFrameDependent(Node node, HashSet<Node> seen)
    {
        if (!seen.Add(node)) return false;
        if (seen.Count > 4096) return true;
        if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(node, sp)) return true;
        if (node.Op is Op.Load or Op.Call or Op.Proj) return false;
        return node.In.Any(input => MixedFrameDependent(input, seen));
    }

    private bool MixedPrivateFrameSafe(int start, int size, Node phi, HashSet<PieceCopy> initializers,
        PieceCopy consumer, HashSet<Node> addresses)
    {
        long end = (long)start + size;
        var range = Enumerable.Range(start, size).Select(p => (long)p).ToArray();
        var writes = initializers.SelectMany(c => c.Members).Where(n => n.Op == Op.Store).ToHashSet();
        foreach (Node node in _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead))
        {
            if (node.Op is Op.Load or Op.Store)
            {
                Node address = node.In[0];
                if (StackOffsetOf(address, 0) is int at)
                {
                    int width = (node.Op == Op.Load ? node.Type : node.In[1].Type).Bytes();
                    if (at < end && start < (long)at + width &&
                        (node.Op != Op.Store || width is not (1 or 2 or 4 or 8) ||
                         at < start || (long)at + width > end ||
                         !writes.Contains(node) && !node.In[1].IsConstValue(0))) return false;
                }
                else if (!addresses.Contains(address) && MixedFrameDependent(address, []) &&
                    !MixedAddressAvoidsFrame(address, (node.Op == Op.Load ? node.Type : node.In[1].Type).Bytes(), start, size, [])) return false;
            }
            if (node.Op == Op.Store && MixedFrameDependent(node.In[1], [])) return false;
            if (node.Op == Op.Return && node.In.Any(n => MixedFrameDependent(n, []))) return false;
            for (int input = 0; input < node.In.Length; input++)
            {
                Node value = node.In[input];
                if (node.Op is Op.Call or Op.TailCall)
                {
                    if (StackOffsetOf(value, 0) is int at)
                    {
                        if (!KnownStackCallAvoidsPadding(node, input, at, range)) return false;
                    }
                    else if (MixedFrameDependent(value, [])) return false;
                }
                if (StackOffsetOf(value, 0) is not int inside || inside < start || inside >= end) continue;
                if (ReferenceEquals(node, phi) || node.Op is Op.Load or Op.Store && input == 0 ||
                    node.Op is Op.Add or Op.Sub && StackOffsetOf(node, 0).HasValue) continue;
                return false;
            }
        }
        return true;
    }

    // Every derivation of the destination address must remain within the same
    // original frame object. Unknown phi/index/call/return/store escapes cannot
    // borrow the exact direct-field observations below.
    private bool MixedDestinationPaddingUnobserved(int start, int size, TypeSig owner, PieceCopy consumer)
    {
        var padding = Enumerable.Range(0, size).Where(i => IsPadding(owner, i, 1))
            .Select(i => (long)start + i).ToArray();
        foreach (Node node in _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead))
        {
            if (node.Op == Op.Load && !consumer.Members.Contains(node))
            {
                if (StackOffsetOf(node.In[0], 0) is int at)
                {
                    if (padding.Any(p => p >= at && p < (long)at + node.Type.Bytes())) return false;
                }
                else if (MixedFrameDependent(node.In[0], []) &&
                    !MixedAddressAvoidsFrame(node.In[0], node.Type.Bytes(), start, size, [])) return false;
            }
            for (int input = 0; input < node.In.Length; input++)
            {
                if (StackOffsetOf(node.In[input], 0) is not int at) continue;
                if (node.Op is Op.Call or Op.TailCall)
                {
                    if (!KnownStackCallAvoidsPadding(node, input, at, padding) &&
                        !MixedWholeValueCall(node, input, at, start, owner)) return false;
                }
                if (at < start || at >= (long)start + size) continue;
                if (node.Op is Op.Add or Op.Sub && StackOffsetOf(node, 0) is int next &&
                    next >= start && next < (long)start + size) continue;
                if (node.Op is Op.Load or Op.Store && input == 0)
                {
                    int width = (node.Op == Op.Load ? node.Type : node.In[1].Type).Bytes();
                    if (width > 0 && (long)at + width <= (long)start + size) continue;
                }
                if (node.Op is Op.Call or Op.TailCall &&
                    MixedWholeValueCall(node, input, at, start, owner)) continue;
                return false;
            }
        }
        return true;
    }

    // The only extra alternative needed for a different, already typed local
    // is a finite phi of exact frame offsets and original bound byref inputs.
    // A cycle, dynamic displacement or raw pointer load is never a disjointness
    // proof. Caller-owned managed references cannot denote this invocation's
    // private negative-offset frame, and stay within their declared extent.
    private bool MixedAddressAvoidsFrame(Node address, int width, int start, int size,
        HashSet<Node> active, long displacement = 0)
    {
        if (width <= 0 || active.Count >= 32 || !active.Add(address)) return false;
        try
        {
            if (StackOffsetOf(address, 0) is int at)
            {
                long actual = at + displacement;
                return actual >= (long)start + size || actual + width <= start;
            }
            if (address.Op == Op.Param && _sem.TryGetValue(address, out Sem? known) && known is SRef bound &&
                _p.Layouts.SizeOf(bound.Type) is { Known: true, Size: > 0 } extent)
                return displacement >= 0 && displacement + width <= extent.Size;
            if (address.Op == Op.Phi && address.Block is { } block && address.In.Length == block.Preds.Count &&
                address.In.Length is >= 2 and <= 8)
                return address.In.All(n => MixedAddressAvoidsFrame(n, width, start, size, active, displacement));
            if (address.Op is Op.Add or Op.Sub && address.In.Length == 2 && address.In[1].IsConst)
            {
                long delta = IrBuilder.SImm(address.In[1]);
                if (delta is < -1048576 or > 1048576) return false;
                long next = displacement + (address.Op == Op.Add ? delta : -delta);
                return next is >= -1048576 and <= 1048576 &&
                    MixedAddressAvoidsFrame(address.In[0], width, start, size, active, next);
            }
            return false;
        }
        finally { active.Remove(address); }
    }

    private bool MixedWholeValueCall(Node call, int input, int at, int ownerStart, TypeSig owner)
    {
        if (at != ownerStart || call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
            input >= info.Slots.Count) return false;
        int position = _p.Abi.Regs.IntPositionOfSlot(info.Slots[input]);
        var target = _p.Resolve(info.Target);
        if (position < 0 || !target.IsManaged || info.Slots[input].Kind != ArgSlotKind.IntReg ||
            info.Slots[input].Index < 0 || info.Slots[input].Index > 7) return false;
        bool any = false;
        bool Match(MethodAbi abi)
        {
            any = true;
            return abi.Known && NativeMethodInfoReadProof.ReturnExcludesRegister(abi, (byte)info.Slots[input].Index) &&
                abi.Params.Any(p => p.Position == position && p.Pass == PassKind.Indirect &&
                p.Role == ParamRole.Argument && p.Type?.Key == owner.Key);
        }
        foreach (MethodDef method in target.Methods) if (!Match(_p.Abi.For(method, [], []))) return false;
        foreach (MethodInst instance in target.Insts) if (!Match(_p.Abi.For(instance))) return false;
        return any && info.Slots[input].Kind == ArgSlotKind.IntReg &&
            MixedLeafReadsDeclaredFields(info.Target, info.Slots[input].Index, owner);
    }

    // A typed by-value ABI alone does not prove that padding is unobserved:
    // an unsafe callee could inspect it. This deliberately small native leaf
    // certificate follows the original argument register without lifting or
    // recovering another method. Any pointer copy/change, call, unknown opcode,
    // non-field read or external/backward transfer invalidates the certificate.
    private bool MixedLeafReadsDeclaredFields(ulong target, int pointer, TypeSig owner)
    {
        if (_m.Image.Arch != Rewind.Binary.CpuArch.Arm64 || pointer is < 0 or > 7 ||
            _p.RangeOf(target) is not { } range || range.Start != target ||
            range.End <= range.Start || range.End - range.Start > 1024 ||
            (range.End - range.Start) % 4 != 0) return false;
        var instructions = new A64Instruction[(int)((range.End - range.Start) / 4)];
        for (int index = 0; index < instructions.Length; index++)
        {
            ulong address = range.Start + (ulong)index * 4;
            instructions[index] = A64Decoder.Decode(_m.Image.U32(address), address);
        }
        return MixedLeafInstructionsReadDeclaredFields(instructions, pointer, owner);
    }

    // Pure bounded instruction predicate for the original leaf certificate and
    // its rejection fixtures. It neither changes IR nor invokes Lift/Recover.
    private bool MixedLeafInstructionsReadDeclaredFields(IReadOnlyList<A64Instruction> instructions,
        int pointer, TypeSig owner)
    {
        if (pointer is < 0 or > 7 || instructions.Count is <= 0 or > 256) return false;
        ulong start = instructions[0].Address, end = start + (ulong)instructions.Count * 4;
        if ((start & 3) != 0 || end <= start) return false;
        bool observed = false, returned = false;
        bool Within(ulong address, ulong destination) =>
            destination > address && destination < end && destination >= start && (destination - start) % 4 == 0;
        for (int index = 0; index < instructions.Count; index++)
        {
            A64Instruction instruction = instructions[index];
            ulong address = start + (ulong)index * 4;
            if (instruction.Address != address) return false;
            switch (instruction.Op)
            {
                case A64Op.Ldr: case A64Op.Ldp: case A64Op.Str: case A64Op.Stp:
                {
                    bool load = instruction.Op is A64Op.Ldr or A64Op.Ldp;
                    bool pair = instruction.Op is A64Op.Ldp or A64Op.Stp;
                    if (instruction.Size is not (1 or 2 or 4 or 8 or 16) ||
                        instruction.Mode == A64Mode.RegOffset ||
                        instruction.Mode != A64Mode.Offset && instruction.Rn != A64Instruction.Sp)
                        return false;
                    // GP loads could replace the tracked pointer, and GP stores
                    // could make an alias even when their base is unrelated.
                    if (!instruction.Vector && (instruction.Rd == pointer || pair && instruction.Ra == pointer))
                        return false;
                    if (instruction.Rn == pointer)
                    {
                        int width = instruction.Size * (pair ? 2 : 1);
                        if (!load || instruction.Mode != A64Mode.Offset ||
                            instruction.Imm < 0 || instruction.Imm > int.MaxValue ||
                            !NumericFrameRange(owner, (int)instruction.Imm, width, 0)) return false;
                        observed = true;
                    }
                    break;
                }
                case A64Op.MovZ: case A64Op.MovN: case A64Op.MovK:
                    if (instruction.Rd == pointer) return false;
                    break;
                case A64Op.AddImm: case A64Op.SubImm:
                    if (instruction.Rd == pointer || instruction.Rn == pointer) return false;
                    break;
                case A64Op.AddReg: case A64Op.SubReg: case A64Op.AddExt: case A64Op.SubExt:
                case A64Op.And: case A64Op.Bic: case A64Op.Orr: case A64Op.Orn:
                case A64Op.Eor: case A64Op.Eon:
                    if (instruction.Rd == pointer || instruction.Rn == pointer || instruction.Rm == pointer) return false;
                    break;
                case A64Op.Cbz: case A64Op.Cbnz: case A64Op.Tbz: case A64Op.Tbnz:
                    if (instruction.Rd == pointer || !Within(address, instruction.Target)) return false;
                    break;
                case A64Op.B: case A64Op.BCond:
                    if (!Within(address, instruction.Target)) return false;
                    break;
                case A64Op.Ret:
                    if (instruction.Rn != 30) return false;
                    returned = true;
                    break;
                case A64Op.FMovToGp: case A64Op.FMovToGpHigh: case A64Op.FCvtToInt:
                case A64Op.Umov: case A64Op.Smov:
                    if (instruction.Rd == pointer) return false;
                    break;
                case A64Op.FMovFromGp: case A64Op.FMovFromGpHigh: case A64Op.Scvtf: case A64Op.Ucvtf:
                case A64Op.DupGp: case A64Op.InsGp:
                    if (instruction.Rn == pointer) return false;
                    break;
                // These decoded operations have exclusively FP/vector operands.
                // A64Op.Vector/Unknown are intentionally absent.
                case A64Op.FMov: case A64Op.FMovImm: case A64Op.FAbs: case A64Op.FNeg:
                case A64Op.FSqrt: case A64Op.FCvt: case A64Op.FRint:
                case A64Op.FAdd: case A64Op.FSub: case A64Op.FMul: case A64Op.FDiv:
                case A64Op.FMax: case A64Op.FMin: case A64Op.FMaxNm: case A64Op.FMinNm:
                case A64Op.FNMul: case A64Op.FMAdd: case A64Op.FMSub: case A64Op.FNMAdd: case A64Op.FNMSub:
                case A64Op.FCmp: case A64Op.FCmpe: case A64Op.FCcmp: case A64Op.FCcmpe: case A64Op.FCsel:
                case A64Op.Movi: case A64Op.VMov: case A64Op.Dup: case A64Op.DupScalar: case A64Op.Ins:
                case A64Op.VAnd: case A64Op.VOrr: case A64Op.VEor: case A64Op.VBic:
                case A64Op.VOrImm: case A64Op.VBicImm:
                case A64Op.VFAdd: case A64Op.VFSub: case A64Op.VFMul: case A64Op.VFDiv:
                case A64Op.Nop:
                    break;
                // A64Op.VecOp is an extensible family. Only these explicitly
                // reviewed arithmetic/rearrangement kinds have no GP operands.
                case A64Op.VecOp when instruction.ElemSize is 1 or 2 or 4 or 8 &&
                    (VecKind)instruction.Imm is VecKind.Ext or VecKind.Rev64 or VecKind.Zip1 or VecKind.Uzp1 or
                        VecKind.FAdd or VecKind.FSub or VecKind.FMul or VecKind.FMulElem:
                    break;
                default:
                    return false;
            }
        }
        return observed && returned && instructions[^1].Op == A64Op.Ret;
    }

    private bool TryDeclareMixedTypedAddressPhi(Node phi)
    {
        if (!_mixedTypedAddressPhis.TryGetValue(phi, out MixedTypedAddressPhi? plan)) return false;
        TypeSig reference = _m.Sigs.ByRef(plan.Owner);
        HVar variable = _h.NewLocal(reference, "m");
        _phiVar[phi] = variable; _phiOfVar[variable] = phi;
        _sem[phi] = new SVal(new HLocal(variable) { Type = reference });
        PhiTypes[phi] = reference;
        return true;
    }

    private bool TryMixedTypedAddressPhiCopy(Node phi, int edge, HVar variable, List<HAssign> copies)
    {
        if (!_mixedTypedAddressPhis.TryGetValue(phi, out MixedTypedAddressPhi? plan)) return false;
        HExpr location;
        if (plan.FrameWays[edge])
        {
            if (!_frameTypes.TryGetValue(plan.Frame, out TypeSig? held) || held.Key != plan.Owner.Key)
                throw new InvalidOperationException("Proven mixed-address frame owner changed at its incoming edge");
            location = new HLocal(FrameVar(plan.Frame, plan.Owner)) { Type = plan.Owner };
        }
        else
        {
            // Value uses the original buffer/address snapshot at its native
            // location. This must not reread the NativeArray field on the edge.
            HExpr pointer = new HConv(HConvKind.U, Value(plan.Native)) { Type = _m.Sigs.Pointer(plan.Owner) };
            location = new HDeref(pointer) { Type = plan.Owner };
        }
        copies.Add(new HAssign(new HLocal(variable) { Type = variable.Type },
            new HAddressOf(location) { Type = variable.Type }));
        return true;
    }
}
