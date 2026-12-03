using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed class PrefixedNativeHeaderCopy
    {
        public required int Source, Destination;
        public required TypeSig HeaderType, DestinationType;
        public required FieldSlot HeaderField;
        public required FieldSlot[] PrefixFields;
        public required List<RepresentedCopyPadding> Padding;
        public required Node Zero, PrefixStore;
        public required Node[] Reads, Stores;
        public HVar? ZeroValue, Snapshot;
    }
    private sealed class SPrefixedNativeHeaderRead : Sem { }
    private readonly Dictionary<Node, PrefixedNativeHeaderCopy> _prefixedNativeHeaderCopies = [];

    // This optional proof accepts only original, full-width constant address
    // expressions. Do not inherit a truncating int displacement or guess an
    // unresolved phi/index term when certifying a private byte range.
    private static bool PrefixedHeaderAddress(Node address, out Node basis, out long offset)
    {
        basis = address; offset = 0;
        try
        {
            for (int depth = 0; depth < 16; depth++)
            {
                if (basis.Type != VT.I64) return false;
                if (basis.Op is not (Op.Add or Op.Sub)) return true;
                if (basis.In.Length != 2 || basis.In[0].Type != VT.I64 || basis.In[1].Type != VT.I64) return false;
                if (basis.In[1].IsConst)
                {
                    long amount = IrBuilder.SImm(basis.In[1]);
                    offset = basis.Op == Op.Add ? checked(offset + amount) : checked(offset - amount);
                    basis = basis.In[0];
                }
                else if (basis.Op == Op.Add && basis.In[0].IsConst)
                {
                    offset = checked(offset + IrBuilder.SImm(basis.In[0])); basis = basis.In[1];
                }
                else return false;
            }
        }
        catch (OverflowException) { return false; }
        return false;
    }

    private bool PrefixedHeaderFrameAddress(Node address, out int offset)
    {
        offset = 0;
        if (!PrefixedHeaderAddress(address, out Node basis, out long at) || at is < int.MinValue or > int.MaxValue ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) || !ReferenceEquals(basis, sp)) return false;
        offset = (int)at;
        return true;
    }

    // A native copy can begin seven bytes before an aligned header. The source
    // zero word overlaps its first byte, but a later complete header assignment
    // replaces that byte before any observation. The remaining seven original
    // zero bytes are independent of the actual pointer value. Never turn the
    // whole crossing word into zero or reinterpret a partial pointer as a number.
    private bool PrefixedNativeHeaderLayout(TypeSig type)
    {
        if (_ptr != 8 || type is not GenericInstSig { Arguments.Length: 1 } array || Open(type) ||
            array.Definition is not { IsValueType: true } definition ||
            definition.Assembly.Name != "UnityEngine.CoreModule" ||
            definition.ReflectionName != "Unity.Collections.NativeArray`1" ||
            !ReferenceEquals(_m.FindType(definition.ReflectionName), definition)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size != 16 || layout.Align != 8 || layout.Fields.Length != 3) return false;
        FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
        return fields.All(f => ReferenceEquals(f.Field.DeclaringType, definition) && !f.Field.IsStatic) &&
            fields[0] is { Offset: 0, Size: 8, Field.Name: "m_Buffer", Type: PointerSig pointer } &&
            pointer.ElementType.Key == _void.Key &&
            fields[1] is { Offset: 8, Size: 4, Field.Name: "m_Length" } && fields[1].Type.Key == _int.Key &&
            fields[2] is { Offset: 12, Size: 4, Field.Name: "m_AllocatorLabel" } &&
            fields[2].Type.Definition is { IsEnum: true, ReflectionName: "Unity.Collections.Allocator" } allocator &&
            allocator.Assembly.Name == "UnityEngine.CoreModule" &&
            _p.Layouts.SizeOf(fields[2].Type) is { Known: true, Size: 4 };
    }

    // A complete user value may consist of several consecutive original
    // NativeArray headers. No padding, scalar, reference, or unknown leaf may
    // be silently transported as a partial header.
    private int PrefixedNativeValueSize(TypeSig type)
    {
        if (PrefixedNativeHeaderLayout(type)) return 16;
        if (!IsStructType(type) || Open(type) || type.Definition is not { } definition ||
            !ReferenceEquals(definition.Assembly, _method.DeclaringType.Assembly)) return 0;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Align != 8 || layout.Size is <= 16 or > 256 ||
            layout.Size % 16 != 0 || layout.Fields.Length != layout.Size / 16) return 0;
        FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
        return fields.Where((field, index) => field.Offset != index * 16 || field.Size != 16 ||
            !ReadablePrefixedHeaderField(field) || !PrefixedNativeHeaderLayout(field.Type)).Any() ? 0 : layout.Size;
    }

    private void PlanPrefixedNativeHeaderCopies()
    {
        if (_cfg == null || _ptr != 8) return;
        Node[] nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        foreach (var (source, headerType) in _frameTypes.ToArray())
        {
            int valueSize = PrefixedNativeValueSize(headerType), wordCount = valueSize / 8;
            if (valueSize == 0 || source < int.MinValue + 7 || source > int.MaxValue - valueSize) continue;
            int begin = source - 7, end = source + valueSize, copySize = valueSize + 7;
            if (end > 0) continue;
            Node[] accesses = nodes.Where(n => n.Op is Op.Load or Op.Store && n.In.Length >= 1 &&
                PrefixedHeaderFrameAddress(n.In[0], out int at) && at < end &&
                (long)at + (n.Op == Op.Load ? n.Type : n.In[1].Type).Bytes() > begin).ToArray();
            Node[] writes = accesses.Where(n => n.Op == Op.Store).ToArray();
            Node[] reads = accesses.Where(n => n.Op == Op.Load).ToArray();
            if (writes.Length != wordCount + 1 || reads.Length != wordCount + 1 || reads.Any(n => n.Type != VT.I64) ||
                writes.Any(n => n.In.Length != 2 || n.In[1].Type != VT.I64)) continue;
            var orderedWrites = writes.Select(n => { PrefixedHeaderFrameAddress(n.In[0], out int at); return (Node: n, At: at); })
                .OrderBy(w => w.At).ToArray();
            if (orderedWrites[0].At != begin || orderedWrites.Skip(1).Where((entry, index) =>
                    entry.At != source + index * 8).Any()) continue;
            Node zero = orderedWrites[0].Node;
            Node[] initializedWords = orderedWrites.Skip(1).Select(entry => entry.Node).OrderBy(n => _position[n]).ToArray();
            Node initFirst = initializedWords[0], initLast = initializedWords[^1];
            if (!zero.In[1].IsConstValue(0) || zero.Block is not { Scope: -1 } sourceBlock ||
                initFirst.Block is not { Scope: -1 } initBlock ||
                initializedWords.Any(n => !ReferenceEquals(n.Block, initBlock)) ||
                !_cfg.Dominates(sourceBlock, initBlock) ||
                ReferenceEquals(sourceBlock, initBlock) && _position[zero] >= _position[initFirst] ||
                !_pieceCopies.TryGetValue(initLast, out PieceCopy? initialization) || initialization.Size != valueSize ||
                !PrefixedHeaderFrameAddress(initialization.To, out int initialized) || initialized != source ||
                !PrefixedHeaderInitializerSource(initialization.From, headerType) ||
                initialization.Members.Count != wordCount * 2 || initializedWords.Any(n => !initialization.Members.Contains(n)) ||
                _fillMembers.Contains(zero) || _pieceMembers.Contains(zero)) continue;
            if (reads.Any(n => n.Block == null || n.Block.Scope != -1)) continue;
            Block copyBlock = reads[0].Block!;
            if (!_cfg.Dominates(initBlock, copyBlock) ||
                reads.Any(n => !ReferenceEquals(n.Block, copyBlock))) continue;
            reads = reads.OrderBy(n => _position[n]).ToArray();
            if (ReferenceEquals(initBlock, copyBlock) && _position[initLast] >= _position[reads[0]]) continue;
            int[] expected = Enumerable.Range(0, wordCount).Select(index => begin + index * 8)
                .Append(end - 8).Order().ToArray();
            int[] observed = reads.Select(n => { PrefixedHeaderFrameAddress(n.In[0], out int at); return at; }).Order().ToArray();
            if (!observed.SequenceEqual(expected)) continue;
            var stores = new List<Node>();
            foreach (Node read in reads)
            {
                if (!_uses.TryGetValue(read, out List<Node>? users) || users.Count != 1 || users[0] is not { Dead: false, Op: Op.Store } store ||
                    store.In.Length != 2 || !ReferenceEquals(store.In[1], read) || !ReferenceEquals(store.Block, copyBlock) ||
                    _position[store] <= _position[read] || !PrefixedHeaderFrameAddress(store.In[0], out _)) break;
                stores.Add(store);
            }
            if (stores.Count != reads.Length) continue;
            int prefixIndex = Array.FindIndex(reads, n => PrefixedHeaderFrameAddress(n.In[0], out int at) && at == begin);
            Node prefixStore = stores[prefixIndex];
            if (!PrefixedHeaderFrameAddress(prefixStore.In[0], out int destinationBegin) ||
                destinationBegin > int.MaxValue - copySize || (long)destinationBegin + copySize > 0) continue;
            long delta = (long)destinationBegin - begin;
            if (stores.Where((n, i) => !PrefixedHeaderFrameAddress(n.In[0], out int at) ||
                    !PrefixedHeaderFrameAddress(reads[i].In[0], out int readAt) || at != readAt + delta).Any() ||
                destinationBegin < end && begin < (long)destinationBegin + copySize) continue;
            stores = stores.OrderBy(n => _position[n]).ToList();
            long destinationHeader = (long)destinationBegin + 7;
            var targets = _frameTypes.SelectMany(owner => _p.Layouts.Of(owner.Value).Fields
                .Where(f => (long)owner.Key + f.Offset == destinationHeader && f.Size == valueSize && f.Type.Key == headerType.Key)
                .Select(f => (Start: owner.Key, Type: owner.Value, Field: f))).ToArray();
            if (targets.Length != 1) continue;
            var target = targets[0];
            if (!IsStructType(target.Type) || Open(target.Type) || target.Type.Definition == null ||
                !ReferenceEquals(target.Type.Definition.Assembly, _method.DeclaringType.Assembly) ||
                !WritablePrefixedHeaderField(target.Field)) continue;
            TypeLayout layout = _p.Layouts.Of(target.Type);
            int prefixAt = target.Field.Offset - 7;
            if (!layout.Known || prefixAt < 0 || (long)target.Field.Offset + valueSize > layout.Size) continue;
            FieldSlot[] prefixFields = layout.Fields.Where(f => f.Offset < target.Field.Offset &&
                (long)f.Offset + f.Size > prefixAt).OrderBy(f => f.Offset).ToArray();
            bool boolPrefix = prefixFields.Length == 3 && !prefixFields.Where((f, i) => f.Offset != prefixAt + i ||
                f.Size != 1 || f.Type.Key != _bool.Key || !WritablePrefixedHeaderField(f)).Any();
            if (!(boolPrefix && IsPadding(target.Type, prefixAt + 3, 4)) &&
                !(prefixFields.Length == 0 && IsPadding(target.Type, prefixAt, 7))) continue;
            // No established overlapping view may be discarded as a side effect
            // of this optional proof. The otherwise untyped zero word is exactly
            // the view that normal lowering would incorrectly invent later.
            if (_frameTypes.Concat(RefinedFrameTypes).Any(pair =>
                    (pair.Key != source || pair.Value.Key != headerType.Key) &&
                    _p.Layouts.SizeOf(pair.Value) is { Known: true, Size: > 0 } extent &&
                    pair.Key < end && (long)pair.Key + extent.Size > begin) ||
                _frameVars.Any(pair => _p.Layouts.SizeOf(pair.Value.Type) is { Known: true, Size: > 0 } extent &&
                    pair.Key.Item1 < end && (long)pair.Key.Item1 + extent.Size > begin &&
                    (pair.Key.Item1 != source || pair.Value.Type.Key != headerType.Key))) continue;
            var accepted = accesses.ToHashSet();
            if (!PrefixedHeaderPrivateSource(begin, copySize, accepted, nodes) ||
                !PrefixedHeaderDestinationSafe(destinationBegin, copySize, stores[0], stores[^1], stores.ToHashSet(), nodes)) continue;
            // All original words cover the same complete range with one-byte
            // overlap and one displacement. They may be interleaved in native
            // order, but no source mutation or destination observation is allowed.
            var copyNodes = reads.Concat(stores).ToHashSet();
            var oldCopies = _pieceCopies.Where(pair => pair.Value.Members.Any(copyNodes.Contains)).ToArray();
            var removableMembers = oldCopies.SelectMany(pair => pair.Value.Members).ToHashSet();
            if (oldCopies.Any(pair => pair.Value.Size > copySize || pair.Value.Members.Any(n => !copyNodes.Contains(n))) ||
                copyNodes.Any(n => _fillMembers.Contains(n) || _prefixedNativeHeaderCopies.ContainsKey(n) ||
                    _pieceMembers.Contains(n) && !removableMembers.Contains(n) || _referenceSnapshotStores.Contains(n) ||
                    _spillStores.Contains(n) || _caughtStores.Contains(n)) ||
                _referenceSnapshotStores.Contains(zero) || _spillStores.Contains(zero) || _caughtStores.Contains(zero) ||
                _prefixedNativeHeaderCopies.ContainsKey(zero)) continue;
            List<RepresentedCopyPadding>? padding = PlanOriginalPaddingCopy(target.Type, prefixAt, 7, prefixFields,
                (offset, bytes) => offset >= 0 && bytes > 0 && offset + bytes <= 7);
            if (padding == null) continue;
            var plan = new PrefixedNativeHeaderCopy { Source = source, HeaderType = headerType,
                Destination = target.Start, DestinationType = target.Type, HeaderField = target.Field,
                PrefixFields = prefixFields, Padding = padding, Zero = zero, PrefixStore = prefixStore,
                Reads = reads, Stores = stores.ToArray() };
            foreach (var old in oldCopies)
            {
                _pieceCopies.Remove(old.Key);
                foreach (Node member in old.Value.Members) _pieceMembers.Remove(member);
            }
            foreach (Node node in copyNodes.Append(zero)) _prefixedNativeHeaderCopies.Add(node, plan);
        }
    }

    private bool ReadablePrefixedHeaderField(FieldSlot field) => !field.Field.IsStatic &&
        ((field.Field.Attrs & FieldDef.AccessMask) == 6 || ReferenceEquals(field.Field.DeclaringType, _method.DeclaringType) ||
            (field.Field.Attrs & FieldDef.AccessMask) is 3 or 5 &&
            ReferenceEquals(field.Field.DeclaringType.Assembly, _method.DeclaringType.Assembly));

    private bool WritablePrefixedHeaderField(FieldSlot field) => ReadablePrefixedHeaderField(field) &&
        (field.Field.Attrs & FieldDef.InitOnly) == 0;

    // The original initializer must itself be one exact typed value. A loaded
    // receiver is proved from its original field-load identity, never evaluated
    // again or replaced with the field's possibly later value.
    private bool PrefixedHeaderInitializerSource(Node address, TypeSig headerType)
    {
        if (!PrefixedHeaderAddress(address, out Node basis, out long offset) ||
            offset < 0 || offset > int.MaxValue || PrefixedHeaderReferenceType(basis, 0) is not { } owner) return false;
        TypeLayout layout = _p.Layouts.Of(owner);
        int bytes = PrefixedNativeValueSize(headerType);
        return bytes != 0 && layout.Known && layout.Fields.Count(f => f.Offset == offset && f.Size == bytes &&
            f.Type.Key == headerType.Key && ReadablePrefixedHeaderField(f)) == 1;
    }

    private TypeSig? PrefixedHeaderReferenceType(Node value, int depth)
    {
        if (value.Dead || depth > 4 || value.Type != VT.I64) return null;
        if (value.Op == Op.Param && _sem.TryGetValue(value, out Sem? source) &&
            source is SVal { Expr: HArg { Type: { } argumentType } } && IsReference(argumentType)) return argumentType;
        if (value.Op != Op.Load || value.In.Length != 1 ||
            !PrefixedHeaderAddress(value.In[0], out Node basis, out long offset) || offset < 0 || offset > int.MaxValue ||
            PrefixedHeaderReferenceType(basis, depth + 1) is not { } owner) return null;
        TypeLayout layout = _p.Layouts.Of(owner);
        if (!layout.Known) return null;
        FieldSlot[] fields = layout.Fields.Where(f => f.Offset == offset && f.Size == 8 &&
            IsReference(f.Type) && ReadablePrefixedHeaderField(f)).ToArray();
        return fields.Length == 1 ? fields[0].Type : null;
    }

    private bool PrefixedHeaderPrivateSource(int start, int bytes, HashSet<Node> accepted, IEnumerable<Node> nodes)
    {
        long end = (long)start + bytes;
        long[] range = Enumerable.Range(start, bytes).Select(p => (long)p).ToArray();
        foreach (Node node in nodes)
        {
            if (node.Op is Op.Load or Op.Store)
            {
                int width = (node.Op == Op.Load ? node.Type : node.In[1].Type).Bytes();
                if (width <= 0) return false;
                if (PrefixedHeaderFrameAddress(node.In[0], out int at))
                {
                    if (at < end && start < (long)at + width && !accepted.Contains(node)) return false;
                }
                else if (MixedFrameDependent(node.In[0], [])) return false;
            }
            if (node.Op == Op.Store && MixedFrameDependent(node.In[1], [])) return false;
            if (node.Op == Op.Return && node.In.Any(n => MixedFrameDependent(n, []))) return false;
            for (int input = 0; input < node.In.Length; input++)
            {
                Node value = node.In[input];
                if (node.Op is Op.Call or Op.TailCall)
                {
                    if (PrefixedHeaderFrameAddress(value, out int at))
                    {
                        var memory = BlockCopies.Of(node, _p.Helpers, tail: true);
                        if (memory is { Bytes: > 0 } operation &&
                            (input == operation.DestinationInput || operation.IsCopy && input == operation.OperandInput))
                        {
                            if (at < end && start < (long)at + operation.Bytes) return false;
                        }
                        else if (!KnownStackCallAvoidsPadding(node, input, at, range)) return false;
                    }
                    else if (MixedFrameDependent(value, [])) return false;
                }
                if (!PrefixedHeaderFrameAddress(value, out int inside) || inside < start || inside >= end) continue;
                if (node.Op is Op.Load or Op.Store && input == 0 ||
                    node.Op is Op.Add or Op.Sub && PrefixedHeaderFrameAddress(node, out _)) continue;
                return false;
            }
        }
        return true;
    }

    private bool PrefixedHeaderDestinationSafe(int start, int bytes, Node first, Node last,
        HashSet<Node> stores, IEnumerable<Node> nodes)
    {
        if (first.Block is not { } block || _cfg == null) return false;
        long end = (long)start + bytes;
        long[] range = Enumerable.Range(start, bytes).Select(p => (long)p).ToArray();
        // A heap/argument load between destination stores cannot alias a private
        // frame range unless an earlier call received that range. Check every
        // predecessor, including non-dominating paths, for such escapes.
        var before = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(block);
        while (pending.Count > 0)
        {
            Block next = pending.Pop();
            if (!before.Add(next)) continue;
            if (before.Count > 4096 || next.Scope != -1) return false;
            foreach (Block pred in next.Preds) pending.Push(pred);
        }
        if (block.Succs.Any(before.Contains)) return false;
        foreach (Node node in nodes.Where(n => n.Op is Op.Call or Op.TailCall && n.Block != null && before.Contains(n.Block) &&
            (!ReferenceEquals(n.Block, block) || _position[n] <= _position[last])))
        {
            var memory = BlockCopies.Of(node, _p.Helpers, tail: true);
            for (int input = 0; input < node.In.Length; input++)
            {
                if (PrefixedHeaderFrameAddress(node.In[input], out int at))
                {
                    if (memory is { Bytes: > 0 } operation &&
                        (input == operation.DestinationInput || operation.IsCopy && input == operation.OperandInput)) continue;
                    if (!KnownStackCallAvoidsPadding(node, input, at, range)) return false;
                }
                else if (MixedFrameDependent(node.In[input], [])) return false;
            }
        }
        foreach (Node node in block.Nodes.Skip(_position[first]).Take(_position[last] - _position[first] + 1))
        {
            if (node.Dead || stores.Contains(node)) continue;
            if (node.Op is Op.Const or Op.Add or Op.Sub or Op.Proj or Op.Trunc or Op.ZExt or Op.SExt) continue;
            if (node.Op == Op.Load && node.Type.Bytes() > 0)
            {
                if (PrefixedHeaderFrameAddress(node.In[0], out int at))
                {
                    if (at >= end || (long)at + node.Type.Bytes() <= start) continue;
                }
                else if (!MixedFrameDependent(node.In[0], [])) continue;
            }
            // Interleaved stores to other original frame ranges retain their
            // positions. A store through a heap/argument/unknown pointer might
            // alias this range after escape, so it is not admitted here.
            if (node.Op == Op.Store && node.In.Length == 2 && node.In[1].Type.Bytes() > 0 &&
                PrefixedHeaderFrameAddress(node.In[0], out int written) &&
                (written >= end || (long)written + node.In[1].Type.Bytes() <= start) &&
                !MixedFrameDependent(node.In[1], [])) continue;
            return false;
        }
        return true;
    }

    private bool EmitPrefixedNativeHeaderCopyNode(Node node)
    {
        if (!_prefixedNativeHeaderCopies.TryGetValue(node, out PrefixedNativeHeaderCopy? plan)) return false;
        if (ReferenceEquals(node, plan.Zero))
        {
            plan.ZeroValue = _h.NewLocal(_long, "prefixZero");
            Emit(new HAssign(new HLocal(plan.ZeroValue) { Type = _long }, Value(node.In[1])), node.Addr);
        }
        else if (node.Op == Op.Load)
        {
            if (ReferenceEquals(node, plan.Reads[0]))
                plan.Snapshot = SnapshotOf(new HLocal(FrameVar(plan.Source, plan.HeaderType)) { Type = plan.HeaderType },
                    plan.HeaderType, node.Addr);
            _sem[node] = new SPrefixedNativeHeaderRead();
        }
        else
        {
            if (plan.ZeroValue == null || plan.Snapshot == null)
            {
                Problem("original prefixed native header copy missing its dominating capture");
                return true;
            }
            var destination = new HLocal(FrameVar(plan.Destination, plan.DestinationType)) { Type = plan.DestinationType };
            if (ReferenceEquals(node, plan.PrefixStore))
            {
                HExpr originalBits = BitsOfValue(new HLocal(plan.ZeroValue) { Type = _long }, 8);
                for (int i = 0; i < plan.PrefixFields.Length; i++)
                {
                    FieldSlot field = plan.PrefixFields[i];
                    Emit(new HAssign(new HField { Object = destination, DeclaringType = plan.DestinationType,
                        Field = field.Field, Type = field.Type }, ExtractPart(originalBits, i, 1, field.Type)), node.Addr);
                }
                EmitOriginalPaddingCopyWrites(destination, plan.DestinationType, plan.Padding, node.Addr);
            }
            if (ReferenceEquals(node, plan.Stores[^1]))
                Emit(new HAssign(new HField { Object = destination, DeclaringType = plan.DestinationType,
                    Field = plan.HeaderField.Field, Type = plan.HeaderType },
                    new HLocal(plan.Snapshot) { Type = plan.HeaderType }), node.Addr);
        }
        return true;
    }
}

