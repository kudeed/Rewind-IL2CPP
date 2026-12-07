namespace Rewind.Analysis.Ir;

/// <summary>
/// A private local carrying the low word a native callee-saved register has on a
/// particular exception edge. It is not an address in the machine's stack frame.
/// Only the lifter can create one; only its exact ordered captures and landing
/// load may use its address. A broken certificate leaves the register lost.
/// </summary>
internal sealed partial class ExceptionScalarState
{
    internal readonly Function Owner;
    internal readonly int Region, Register;
    internal readonly Node Address;
    internal Node? Read { get; private set; }
    internal bool ReadNeeded => Read != null && Live(Read);
    private readonly Func<bool> _nativeCurrent;
    private readonly HashSet<ulong> _expectedCalls;
    private readonly List<Capture> _captures = [];
    private TryRegionInfo[] _regions = [];
    private (int Index, int Outer, ulong Funclet)[] _regionValues = [];
    private bool _sealed, _refused;

    private sealed class Capture(Node store, Node call, CallInfo info)
    {
        internal readonly Node Store = store, Call = call;
        internal readonly CallInfo Info = info;
        internal readonly ulong Pc = call.Addr, Target = info.Target;
        internal readonly bool Indirect = info.Indirect, NoReturn = info.NoReturn;
        internal readonly string? Intrinsic = info.Intrinsic;
        internal ScalarValueWitness? Value;
    }

    internal ExceptionScalarState(Function owner, int region, int register,
        IEnumerable<ulong> calls, Func<bool> nativeCurrent)
    {
        Owner = owner; Region = region; Register = register;
        _expectedCalls = calls.ToHashSet(); _nativeCurrent = nativeCurrent;
        Address = owner.NewNode(Op.Idiom, VT.I64, null);
        Address.Imm = (long)IdiomKind.ExceptionScalarAddress;
        Address.Aux = this;
    }

    internal void Record(Node store, Node call)
    {
        if (_sealed || call.Aux is not CallInfo info || !_expectedCalls.Contains(call.Addr) ||
            _captures.Any(c => c.Pc == call.Addr)) { _refused = true; return; }
        _captures.Add(new(store, call, info));
    }

    internal void RecordRead(Node read)
    {
        if (Read != null || _sealed) _refused = true;
        else Read = read;
    }

    // SSA's actual trivial-phi rewrite has finished when this is called. Later
    // scalar phi/conversion simplifications are checked by value, not guessed
    // from a replacement register number or from a similar printed expression.
    internal void Seal()
    {
        if (_sealed) { _refused = true; return; }
        _sealed = true;
        _regions = Owner.TryRegions.ToArray();
        _regionValues = _regions.Select(r => (r.Index, r.Outer, r.Funclet)).ToArray();
        if (_captures.Count != _expectedCalls.Count || Read == null) _refused = true;
        foreach (Capture capture in _captures)
        {
            if (capture.Store.In.Length != 2 || capture.Store.In[1].Type != VT.I32 ||
                !ScalarValueWitness.TryCapture(Owner, capture.Store.In[1], out ScalarValueWitness? witness))
                _refused = true;
            else capture.Value = witness;
        }
    }

    internal IEnumerable<Node> NativeLoads => _captures.Where(c => c.Value != null)
        .SelectMany(c => c.Value!.Loads).Distinct();

    internal bool OwnsRead(Node node) => ReferenceEquals(node, Read) &&
        node is { Dead: false, Op: Op.Load, Type: VT.I32, In.Length: 1, Aux: null } &&
        ReferenceEquals(node.In[0], Address);

    internal bool OwnsStore(Node node, out bool active)
    {
        Capture? capture = _captures.FirstOrDefault(c => ReferenceEquals(c.Store, node));
        active = capture != null && Live(capture.Call);
        return capture != null;
    }

    private bool Live(Node node) => !node.Dead && node.Block is { } b &&
        Owner.Blocks.Contains(b) && b.Nodes.Contains(node);

    private int CatchOwner(int scope)
    {
        var seen = new HashSet<int>();
        while (scope >= 0 && seen.Add(scope) && (scope >> 1) < Owner.TryRegions.Count)
        {
            if ((scope & 1) == 0) return scope >> 1;
            scope = Owner.TryRegions[scope >> 1].Outer;
        }
        return -1;
    }

    internal bool Current(out string why)
    {
        bool current = CurrentCore(out why, out Capture? failure);
        _lastCurrentFailure = failure; _lastCurrentReason = why; _lastCurrentResult = current;
        _currentCheckOrdinal++;
        return current;
    }

    private bool CurrentCore(out string why, out Capture? failure)
    {
        failure = null;
        why = "unsealed-or-native-state-changed";
        if (!_sealed || _refused || !ReferenceEquals(Address.Aux, this) ||
            Address.Op != Op.Idiom || Address.Type != VT.I64 || Address.In.Length != 0 ||
            Address.Imm != (long)IdiomKind.ExceptionScalarAddress) return false;
        try { if (!_nativeCurrent()) return false; }
        catch { return false; }
        why = "exception-scope-changed";
        if (Owner.TryRegions.Count != _regions.Length || Region < 0 || Region >= _regions.Length) return false;
        for (int i = 0; i < _regions.Length; i++)
            if (!ReferenceEquals(Owner.TryRegions[i], _regions[i]) ||
                _regions[i].Index != _regionValues[i].Index || _regions[i].Outer != _regionValues[i].Outer ||
                _regions[i].Funclet != _regionValues[i].Funclet) return false;
        why = "landing-load-changed";
        if (Read == null || !OwnsRead(Read) || !Live(Read) || Read.Block!.Scope != 2 * Region + 1) return false;
        why = "exception-search-transfer-changed";
        if (_searchTransfers.Any(transfer => !transfer.Current())) return false;

        var liveCalls = new HashSet<Node>();
        foreach (Block block in Owner.Blocks)
            foreach (Node node in block.Phis.Concat(block.Nodes))
            {
                if (node.Dead) continue;
                why = "private-address-escaped";
                if (node.In.Any(input => ReferenceEquals(input, Address)) &&
                    !ReferenceEquals(node, Read) && !_captures.Any(c => ReferenceEquals(c.Store, node))) return false;
                if (node.Op is Op.Call or Op.TailCall && CatchOwner(block.Scope) == Region) liveCalls.Add(node);
            }
        why = "uncovered-current-throw-point";
        if (liveCalls.Count == 0 || liveCalls.Any(call => !_captures.Any(c => ReferenceEquals(c.Call, call)))) return false;

        foreach (Capture capture in _captures)
        {
            Node call = capture.Call, store = capture.Store;
            failure = capture;
            // Dead is not a no-throw certificate: normalizing a helper can
            // replace its call with a load, interface lookup or other throwing
            // expression. Until an exact replacement contract is recorded, a
            // removed original call invalidates this complete edge proof.
            if (!Live(call))
            {
                why = "original-throw-point-removed-without-contract";
                if (_lookupTransfers.TryGetValue(capture, out InterfaceSearchTransfer? transfer) &&
                    transfer.Current()) continue;
                return false;
            }
            why = "capture-call-identity-changed";
            if (!CaptureInfoCurrent(capture)) return false;
            why = "capture-value-or-owner-changed";
            if (!liveCalls.Contains(call) || !Live(store) || !ReferenceEquals(store.Block, call.Block) ||
                store.Op != Op.Store || store.Type != VT.None || store.Aux != null ||
                store.Addr != capture.Pc || store.In.Length != 2 ||
                !ReferenceEquals(store.In[0], Address) || store.In[1].Type != VT.I32 ||
                capture.Value == null || !capture.Value.Current(store.In[1])) return false;
            Block block = call.Block!;
            int before = block.Nodes.IndexOf(store), at = block.Nodes.IndexOf(call);
            why = "capture-moved-past-call-or-effect";
            if (before < 0 || at <= before) return false;
            for (int i = before + 1; i < at; i++)
            {
                Node between = block.Nodes[i];
                if (between.Dead || between.Op is Op.Const or Op.Param or Op.Add or Op.Sub or Op.Mul or
                    Op.And or Op.Or or Op.Xor or Op.Shl or Op.ShrS or Op.ShrU or Op.Not or Op.Neg or
                    Op.ZExt or Op.SExt or Op.Trunc) continue;
                if (between is { Op: Op.Store, In.Length: 2 } &&
                    between.In[0].Aux is ExceptionScalarState sibling &&
                    ReferenceEquals(sibling.Owner, Owner) && sibling._captures.Any(c =>
                        ReferenceEquals(c.Store, between) && ReferenceEquals(c.Call, call))) continue;
                return false;
            }
        }
        failure = null;
        why = "exact-throw-point-state";
        return true;
    }

    /// <summary>
    /// The bounded scalar SSA value at a capture. Loads/parameters remain the
    /// same leaves; integer low-word copies and all-equal phis may simplify.
    /// Unknown values, call results and memory-address substitutions do not
    /// acquire a scalar meaning from this certificate.
    /// </summary>
    internal sealed partial class ScalarValueWitness
    {
        private sealed record Frozen(Node Node, Op Op, VT Type, long Imm, object? Aux,
            ulong Addr, Node[] Inputs, Block? Block, Block[] Preds);
        private readonly Function _owner;
        private readonly Node _root;
        private readonly Dictionary<Node, Frozen> _values = [];
        private readonly Dictionary<Node, Frozen> _addresses = [];
        private readonly Dictionary<Node, LoadOrder> _loadOrder = [];
        internal readonly HashSet<Node> Loads = [];
        private ScalarValueWitness(Function owner, Node root) { _owner = owner; _root = root; }

        private static Frozen Freeze(Node node) => new(node, node.Op, node.Type, node.Imm,
            node.Aux, node.Addr, [.. node.In], node.Block, node.Block?.Preds.ToArray() ?? []);

        internal static bool TryCapture(Function owner, Node value, out ScalarValueWitness? proof)
        {
            var candidate = new ScalarValueWitness(owner, value);
            bool ok = candidate.Take(value, false, 0) && candidate._values.Values.Any(v =>
                v.Op is Op.Const or Op.Param or Op.Load);
            proof = ok ? candidate : null;
            return ok;
        }

        private bool Take(Node node, bool address, int depth)
        {
            if (depth > 96 || _values.Count + _addresses.Count >= 2048 || node.Dead ||
                node.Type is not (VT.I32 or VT.I64)) return false;
            Dictionary<Node, Frozen> seen = address ? _addresses : _values;
            if (seen.ContainsKey(node)) return true;
            seen.Add(node, Freeze(node));
            switch (node.Op)
            {
                case Op.Const:
                    return node.In.Length == 0 && node.Aux == null;
                case Op.Param:
                    return node.In.Length == 0 && node.Aux == null &&
                        _owner.Params.TryGetValue((int)node.Imm, out Node? parameter) && ReferenceEquals(parameter, node);
                case Op.Load when !address && node.Type == VT.I32 && node.In.Length == 1 && node.Aux == null && node.Addr != 0:
                    Loads.Add(node);
                    if (node.In[0].Aux is ExceptionScalarState || !Take(node.In[0], true, depth + 1) ||
                        !LoadOrder.TryCapture(_owner, node, out LoadOrder? order)) return false;
                    _loadOrder.Add(node, order!);
                    return true;
                case Op.Phi:
                    return node.Block != null && node.In.Length != 0 && node.In.Length == node.Block.Preds.Count &&
                        node.Aux == null && node.In.All(input => Take(input, address, depth + 1));
                case Op.ZExt or Op.SExt or Op.Trunc:
                    return node.In.Length == 1 && node.In[0].Type.Bits() >= 32 && node.Aux == null && Take(node.In[0], address, depth + 1);
                case Op.Add or Op.Sub or Op.And or Op.Or or Op.Xor or Op.Mul:
                    return (address || node.Type == VT.I32) && node.In.Length == 2 && node.Aux == null &&
                        node.In.All(input => Take(input, address, depth + 1));
                default:
                    return false;
            }
        }

        private bool AddressCurrent(Node node, HashSet<Node> seen)
        {
            if (!seen.Add(node)) return true;
            if (!_addresses.TryGetValue(node, out Frozen? old) || node.Dead ||
                node.Op != old.Op || node.Type != old.Type || node.Imm != old.Imm ||
                node.Addr != old.Addr || !ReferenceEquals(node.Aux, old.Aux) ||
                node.In.Length != old.Inputs.Length || !node.In.SequenceEqual(old.Inputs)) return false;
            if (node.Op == Op.Phi && (node.Block == null || !node.Block.Preds.SequenceEqual(old.Preds))) return false;
            if (node.Op == Op.Param && (!_owner.Params.TryGetValue((int)node.Imm, out Node? p) || !ReferenceEquals(p, node))) return false;
            return node.In.All(input => AddressCurrent(input, seen));
        }

        internal bool Current(Node value) => CurrentObserved(value, out _);

        internal bool CurrentObserved(Node value, out RetainedCaptureObservation observation)
        {
            observation = default;
            return SameObserved(_root, value, new HashSet<(Node, Node)>(), 0, false, ref observation);
        }

        // This is used only inside the already proved whole-search transaction.
        // The caller must retain every original Load and its native address, and
        // validate the exact permitted IR changes before freezing a new order.
        internal bool SameValueForSearchTransfer(Node value) =>
            Same(_root, value, new HashSet<(Node, Node)>(), 0, true);

        private static Node Strip(Node value)
        {
            var seen = new HashSet<Node>();
            while (seen.Add(value) && value.Op is Op.ZExt or Op.SExt or Op.Trunc &&
                   value.In.Length == 1 && value.Type.Bits() >= 32 && value.In[0].Type.Bits() >= 32)
                value = value.In[0];
            return value;
        }

        private bool Same(Node expected, Node current, HashSet<(Node, Node)> visiting, int depth, bool transferringSearch)
        {
            RetainedCaptureObservation observation = default;
            return SameObserved(expected, current, visiting, depth, transferringSearch, ref observation);
        }

        private static bool RefuseValue(ref RetainedCaptureObservation observation, string clause,
            Node expected, Node current)
        {
            observation.Clause = clause; observation.Fact = current; observation.ComparedWith = expected;
            return false;
        }

        private bool SameObserved(Node expected, Node current, HashSet<(Node, Node)> visiting, int depth,
            bool transferringSearch, ref RetainedCaptureObservation observation)
        {
            if (depth > 128) return RefuseValue(ref observation, "value-depth", expected, current);
            if (!_values.TryGetValue(expected, out Frozen? old)) return RefuseValue(ref observation, "value-frozen-missing", expected, current);
            if (current.Dead) return RefuseValue(ref observation, "value-dead", expected, current);
            current = Strip(current);
            if (current.Dead) return RefuseValue(ref observation, "value-stripped-dead", expected, current);
            if (old.Op is Op.ZExt or Op.SExt or Op.Trunc && old.Inputs.Length == 1)
                return SameObserved(old.Inputs[0], current, visiting, depth + 1, transferringSearch, ref observation);
            if (!visiting.Add((expected, current)))
                return old.Op == Op.Phi && current.Op == Op.Phi || RefuseValue(ref observation, "value-cycle", expected, current);
            try
            {
                if (old.Op == Op.Const)
                    return current.Op == Op.Const && current.Type.IsInt() && (uint)current.Imm == (uint)old.Imm ||
                        RefuseValue(ref observation, "value-constant", expected, current);
                if (old.Op == Op.Param)
                    return ReferenceEquals(expected, current) && current.Op == old.Op && current.Type == old.Type &&
                        current.Imm == old.Imm && current.In.Length == 0 && current.Aux == null &&
                        _owner.Params.TryGetValue((int)old.Imm, out Node? parameter) && ReferenceEquals(parameter, current) ||
                        RefuseValue(ref observation, "value-parameter", expected, current);
                if (old.Op == Op.Load)
                {
                    if (!(ReferenceEquals(expected, current) && current.Op == Op.Load && current.Type == VT.I32 &&
                        current.Addr == old.Addr && current.In.Length == 1 && current.Aux == null &&
                        current.Block != null && _owner.Blocks.Contains(current.Block) && current.Block.Nodes.Contains(current)))
                        return RefuseValue(ref observation, "value-load-identity", expected, current);
                    if (!ReferenceEquals(current.In[0], old.Inputs[0]))
                        return RefuseValue(ref observation, "value-load-address", old.Inputs[0], current.In[0]);
                    if (!AddressCurrent(current.In[0], []))
                        return RefuseValue(ref observation, "value-address-current", old.Inputs[0], current.In[0]);
                    if (!_loadOrder.TryGetValue(expected, out LoadOrder? order))
                        return RefuseValue(ref observation, "value-load-order-missing", expected, current);
                    return transferringSearch || order.Current() || RefuseValue(ref observation, "value-load-order", expected, current);
                }
                if (old.Op == Op.Phi)
                {
                    if (current.Op == Op.Phi && current.Block != null && _owner.Blocks.Contains(current.Block) &&
                        current.Block.Phis.Contains(current) &&
                        current.Block.Preds.SequenceEqual(old.Preds) && current.In.Length == old.Inputs.Length)
                    {
                        foreach (var pair in old.Inputs.Zip(current.In))
                            if (!SameObserved(pair.First, pair.Second, visiting, depth + 1, transferringSearch, ref observation)) return false;
                        return true;
                    }
                    Node[] nonSelf = old.Inputs.Where(input => !ReferenceEquals(input, expected)).ToArray();
                    if (nonSelf.Length == 0) return RefuseValue(ref observation, "value-phi-no-source", expected, current);
                    foreach (Node input in nonSelf)
                        if (!SameObserved(input, current, visiting, depth + 1, transferringSearch, ref observation)) return false;
                    return true;
                }
                if (!(current.Op == old.Op && current.Type == VT.I32 && current.Aux == null &&
                    current.In.Length == old.Inputs.Length)) return RefuseValue(ref observation, "value-operation", expected, current);
                foreach (var pair in old.Inputs.Zip(current.In))
                    if (!SameObserved(pair.First, pair.Second, visiting, depth + 1, transferringSearch, ref observation)) return false;
                return true;
            }
            finally { visiting.Remove((expected, current)); }
        }

        /// <summary>
        /// A load stays at the same place among original observable operations.
        /// Only same-scope, unique-edge linear block concatenation is accepted.
        /// In particular retaining a Node object does not authorize moving its
        /// memory read past a call, store, branch or newly introduced operation.
        /// </summary>
        internal sealed partial class LoadOrder
        {
            private sealed record Part(Block Block, int Scope, Block[] Preds, Block[] Succs,
                Node[] Ordered, Dictionary<Node, Op> Operations);
            private readonly Function _owner;
            private readonly Node _load;
            private readonly Part[] _parts;

            private LoadOrder(Function owner, Node load, Part[] parts)
            { _owner = owner; _load = load; _parts = parts; }

            internal static bool Ordered(Node node) => node.Op is not
                (Op.Const or Op.Param or Op.Undef or Op.SlotValue or Op.Phi or Op.Proj or
                 Op.Add or Op.Sub or Op.Mul or Op.MulHiS or Op.MulHiU or Op.And or Op.Or or Op.Xor or
                 Op.Shl or Op.ShrU or Op.ShrS or Op.Rol or Op.Ror or Op.Neg or Op.Not or
                 Op.Bswap or Op.Popcnt or Op.Lzcnt or Op.Tzcnt or Op.CmpEq or Op.CmpNe or
                 Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU or Op.AddOvfS or Op.AddOvfU or
                 Op.SubOvfS or Op.SubOvfU or Op.MulOvfS or Op.MulOvfU or Op.ZExt or Op.SExt or Op.Trunc or
                 Op.Concat or Op.Select or Op.Flags or Op.FlagCond);

            private static bool Linear(Block from, Block to) =>
                from.Scope == to.Scope && from.Terminator?.Op == Op.Jump &&
                from.Succs.Count == 1 && ReferenceEquals(from.Succs[0], to) &&
                to.Preds.Count == 1 && ReferenceEquals(to.Preds[0], from);

            internal static bool TryCapture(Function owner, Node load, out LoadOrder? result)
            {
                result = null;
                if (load.Block is not { } home || !owner.Blocks.Contains(home) || !home.Nodes.Contains(load)) return false;
                var chain = new LinkedList<Block>();
                var seen = new HashSet<Block> { home };
                chain.AddFirst(home);
                Block first = home;
                while (first.Preds.Count == 1 && Linear(first.Preds[0], first))
                {
                    first = first.Preds[0];
                    if (!owner.Blocks.Contains(first) || !seen.Add(first) || seen.Count > 256) return false;
                    chain.AddFirst(first);
                }
                Block last = home;
                while (last.Succs.Count == 1 && Linear(last, last.Succs[0]))
                {
                    last = last.Succs[0];
                    if (!owner.Blocks.Contains(last) || !seen.Add(last) || seen.Count > 256) return false;
                    chain.AddLast(last);
                }
                if (chain.Sum(block => block.Nodes.Count) > 8192) return false;
                var parts = chain.Select(block => new Part(block, block.Scope, [.. block.Preds], [.. block.Succs],
                    block.Nodes.Where(node => !node.Dead && Ordered(node)).ToArray(),
                    block.Nodes.Where(node => !node.Dead && Ordered(node)).ToDictionary(node => node, node => node.Op))).ToArray();
                result = new(owner, load, parts);
                return true;
            }

            internal bool Current() => CurrentWithPrologue(null);

            private bool CurrentWithPrologue(PrologueTransfer? pending)
            {
                PrologueTransfer[] moves = pending == null ? [.. _prologueTransfers] : [.. _prologueTransfers, pending];
                if (moves.Any(move => !move.Current())) return false;
                if (_load.Block is not { } current || !_owner.Blocks.Contains(current) ||
                    !current.Nodes.Contains(_load) || _load.Dead) return false;
                int first = Array.FindIndex(_parts, part => ReferenceEquals(part.Block, current));
                if (first < 0 || current.Scope != _parts[first].Scope) return false;
                int last = first;
                while (last + 1 < _parts.Length && !_owner.Blocks.Contains(_parts[last + 1].Block)) last++;

                Block? Representative(Block block)
                {
                    foreach (PrologueTransfer move in moves)
                        if (ReferenceEquals(block, move.OriginalGate)) return move.CurrentGate;
                    if (_owner.Blocks.Contains(block)) return block;
                    int position = Array.FindIndex(_parts, part => ReferenceEquals(part.Block, block));
                    return position >= first && position <= last ? current : null;
                }
                if (!current.Preds.SequenceEqual(_parts[first].Preds.Select(Representative)) ||
                    !current.Succs.SequenceEqual(_parts[last].Succs.Select(Representative))) return false;

                var expected = new List<Node>();
                for (int at = first; at <= last; at++)
                {
                    Part part = _parts[at];
                    if (part.Scope != current.Scope) return false;
                    foreach (Node node in part.Ordered)
                    {
                        if (node.Dead) continue;
                        if (moves.Any(move => move.WasMovedFrom(part.Block, node))) continue;
                        bool live = node.Block is { } block && _owner.Blocks.Contains(block) && block.Nodes.Contains(node);
                        // MergeLinearBlocks removes the intermediate original
                        // jump without marking it dead. No other absent live
                        // ordered operation receives this exception.
                        if (at < last && part.Operations[node] == Op.Jump && !live) continue;
                        if (!live || !ReferenceEquals(node.Block, current) || node.Op != part.Operations[node]) return false;
                        expected.Add(node);
                    }
                }
                return current.Nodes.Where(node => !node.Dead && Ordered(node)).SequenceEqual(expected);
            }
        }
    }
}
