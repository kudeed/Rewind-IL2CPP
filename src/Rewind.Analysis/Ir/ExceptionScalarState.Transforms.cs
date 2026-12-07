namespace Rewind.Analysis.Ir;

internal sealed partial class ExceptionScalarState
{
    // A successful ABI proof may project a CallInfo's physical snapshot into
    // its actual argument slots. This records that representation transition;
    // it does not authorize dropping an argument or a deferred evaluation.
    private readonly Dictionary<Capture, CallInfoProjection> _callInfoProjections = [];

    internal struct RetainedCaptureObservation
    {
        internal bool? IsCapture;
        internal string? Clause;
        internal Node? Fact, ComparedWith;
    }

    // Always false: label the next original predicate, without re-running it.
    private static bool CaptureAt(ref RetainedCaptureObservation observation, string clause,
        Node? fact = null, Node? comparedWith = null)
    {
        observation.Clause = clause; observation.Fact = fact; observation.ComparedWith = comparedWith;
        return false;
    }

    private bool CaptureHeaderCurrent()
    {
        RetainedCaptureObservation observation = default;
        return CaptureHeaderObserved(ref observation);
    }

    private bool CaptureHeaderObserved(ref RetainedCaptureObservation observation)
    {
        if (CaptureAt(ref observation, "header-unsealed", Address) || !_sealed ||
            CaptureAt(ref observation, "header-refused", Address) || _refused ||
            CaptureAt(ref observation, "header-address-owner", Address) || !ReferenceEquals(Address.Aux, this) ||
            CaptureAt(ref observation, "header-address-op", Address) || Address.Op != Op.Idiom ||
            CaptureAt(ref observation, "header-address-type", Address) || Address.Type != VT.I64 ||
            CaptureAt(ref observation, "header-address-inputs", Address) || Address.In.Length != 0 ||
            CaptureAt(ref observation, "header-address-kind", Address) || Address.Imm != (long)IdiomKind.ExceptionScalarAddress ||
            CaptureAt(ref observation, "header-region-count") || Owner.TryRegions.Count != _regions.Length ||
            CaptureAt(ref observation, "header-region-index") || Region < 0 || Region >= _regions.Length ||
            CaptureAt(ref observation, "header-read-missing") || Read == null ||
            CaptureAt(ref observation, "header-read-identity", Read) || !OwnsRead(Read) ||
            CaptureAt(ref observation, "header-read-live", Read) || !Live(Read) ||
            CaptureAt(ref observation, "header-read-scope", Read) || Read.Block!.Scope != 2 * Region + 1)
            return false;
        CaptureAt(ref observation, "header-native");
        try { if (!_nativeCurrent()) return false; }
        catch { CaptureAt(ref observation, "header-native-throw"); return false; }
        for (int i = 0; i < _regions.Length; i++)
            if (CaptureAt(ref observation, "header-region-identity") || !ReferenceEquals(Owner.TryRegions[i], _regions[i]) ||
                CaptureAt(ref observation, "header-region-number") || _regions[i].Index != _regionValues[i].Index ||
                CaptureAt(ref observation, "header-region-outer") || _regions[i].Outer != _regionValues[i].Outer ||
                CaptureAt(ref observation, "header-region-funclet") || _regions[i].Funclet != _regionValues[i].Funclet) return false;
        if (CaptureAt(ref observation, "header-search-transfers") || _searchTransfers.Any(transfer => !transfer.Current())) return false;
        foreach (Block block in Owner.Blocks)
            foreach (Node node in block.Phis.Concat(block.Nodes).Where(n => !n.Dead))
                if (node.In.Any(input => ReferenceEquals(input, Address)) && !ReferenceEquals(node, Read) &&
                    !_captures.Any(c => ReferenceEquals(c.Store, node)))
                { CaptureAt(ref observation, "header-address-escaped", node, Address); return false; }
        return true;
    }

    private bool CaptureInfoCurrent(Capture capture)
    {
        RetainedCaptureObservation observation = default;
        return CaptureInfoObserved(capture, ref observation);
    }

    private bool CaptureInfoObserved(Capture capture, ref RetainedCaptureObservation observation)
    {
        Node call = capture.Call;
        if (CaptureAt(ref observation, "info-call-op", call) || call.Op != Op.Call ||
            CaptureAt(ref observation, "info-call-pc", call) || call.Addr != capture.Pc ||
            CaptureAt(ref observation, "info-call-descriptor", call) || call.Aux is not CallInfo info ||
            CaptureAt(ref observation, "info-original-target", call) || capture.Info.Target != capture.Target ||
            CaptureAt(ref observation, "info-original-indirect", call) || capture.Info.Indirect != capture.Indirect ||
            CaptureAt(ref observation, "info-original-noreturn", call) || capture.Info.NoReturn != capture.NoReturn ||
            CaptureAt(ref observation, "info-original-intrinsic", call) || capture.Info.Intrinsic != capture.Intrinsic)
            return false;
        if (ReferenceEquals(info, capture.Info)) return true;
        if (CaptureAt(ref observation, "info-projection-missing", call) ||
            !_callInfoProjections.TryGetValue(capture, out CallInfoProjection? projection)) return false;
        CaptureAt(ref observation, "info-projection-current", call);
        return projection.Current();
    }

    private bool LiveCaptureCurrent(Capture capture)
    {
        RetainedCaptureObservation observation = default;
        return LiveCaptureObserved(capture, ref observation);
    }

    private bool LiveCaptureObserved(Capture capture, ref RetainedCaptureObservation observation)
    {
        Node call = capture.Call, store = capture.Store;
        if (!CaptureInfoObserved(capture, ref observation) ||
            CaptureAt(ref observation, "live-call", call) || !Live(call) ||
            CaptureAt(ref observation, "live-store", store) || !Live(store) ||
            CaptureAt(ref observation, "live-catch-owner", call) || CatchOwner(call.Block!.Scope) != Region ||
            CaptureAt(ref observation, "live-same-block", store, call) || !ReferenceEquals(store.Block, call.Block) ||
            CaptureAt(ref observation, "store-op", store) || store.Op != Op.Store ||
            CaptureAt(ref observation, "store-type", store) || store.Type != VT.None ||
            CaptureAt(ref observation, "store-aux", store) || store.Aux != null ||
            CaptureAt(ref observation, "store-pc", store) || store.Addr != capture.Pc ||
            CaptureAt(ref observation, "store-inputs", store) || store.In.Length != 2 ||
            CaptureAt(ref observation, "store-address", store.In[0], Address) || !ReferenceEquals(store.In[0], Address) ||
            CaptureAt(ref observation, "store-value-width", store.In[1]) || store.In[1].Type != VT.I32 ||
            CaptureAt(ref observation, "value-proof-missing", store.In[1]) || capture.Value == null) return false;
        if (!capture.Value.CurrentObserved(store.In[1], out RetainedCaptureObservation scalar))
        {
            observation.Clause = scalar.Clause; observation.Fact = scalar.Fact;
            observation.ComparedWith = scalar.ComparedWith;
            return false;
        }
        Block block = call.Block;
        int before = block.Nodes.IndexOf(store), at = block.Nodes.IndexOf(call);
        if (CaptureAt(ref observation, "store-membership", store) || before < 0 ||
            CaptureAt(ref observation, "store-before-call", store, call) || at <= before) return false;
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
            CaptureAt(ref observation, "store-intervening-effect", between, call); return false;
        }
        return true;
    }

    /// <summary>
    /// One exact lifter-created auxiliary write, retained at its original call.
    /// This is a local obligation, not a claim that every other original throw
    /// point has survived normalization. The search must keep this Store until
    /// a separate complete exception-edge transfer has been committed.
    /// </summary>
    internal static bool RetainedCaptureCurrent(Function owner, Node store, Node call)
        => RetainedCaptureObserved(owner, store, call, out _);

    internal static bool RetainedCaptureObserved(Function owner, Node store, Node call,
        out RetainedCaptureObservation observation)
    {
        observation = new() { IsCapture = false };
        if (CaptureAt(ref observation, "capture-store-shape", store) ||
            store is not { Dead: false, Op: Op.Store, In.Length: 2 } ||
            CaptureAt(ref observation, "capture-address-state", store.In[0]) || store.In[0].Aux is not ExceptionScalarState state ||
            CaptureAt(ref observation, "capture-function-owner", store) || !ReferenceEquals(state.Owner, owner) ||
            CaptureAt(ref observation, "capture-address-identity", store.In[0], state.Address) ||
            !ReferenceEquals(store.In[0], state.Address)) return false;
        Capture? capture = state._captures.FirstOrDefault(c => ReferenceEquals(c.Store, store) &&
            ReferenceEquals(c.Call, call));
        if (CaptureAt(ref observation, "capture-call-identity", store, call) || capture == null) return false;
        observation.IsCapture = true;
        if (!state.CaptureHeaderObserved(ref observation) || !state.LiveCaptureObserved(capture, ref observation)) return false;
        observation.Clause = null; observation.Fact = null; observation.ComparedWith = null;
        return true;
    }

    internal sealed class CallInfoProjection
    {
        private readonly Function _owner;
        private readonly Node _call;
        private readonly CallInfo _before;
        private readonly Node[] _beforeInputArray, _beforeInputs, _afterInputs;
        private readonly List<ArgSlot> _beforeSlotList;
        private readonly ArgSlot[] _beforeSlots, _afterSlots;
        private readonly (ExceptionScalarState State, Capture Capture, CallInfoProjection? Previous)[] _captures;
        private readonly EqualPhi[] _equalPhis;
        private readonly ulong _pc, _target;
        private readonly Op _op;
        private readonly bool _indirect, _noReturn;
        private readonly string? _intrinsic;
        private readonly Block _block;
        private readonly int _scope;
        private CallInfo? _after;
        private Node[]? _afterInputArray;
        private List<ArgSlot>? _afterSlotList;
        private bool _committed;

        private sealed class EqualPhi(Node phi, Node value)
        {
            private readonly Node[] _inputs = phi.In;
            private readonly Node[] _values = [.. phi.In];
            private readonly Block _block = phi.Block!;
            private readonly VT _type = phi.Type;
            private readonly ulong _pc = phi.Addr;
            internal bool Current() => phi.Op == Op.Phi && phi.Type == _type && phi.Aux == null &&
                phi.Addr == _pc && ReferenceEquals(phi.Block, _block) && ReferenceEquals(phi.In, _inputs) &&
                _inputs.SequenceEqual(_values) && _values.Length == 2 && _values.All(input => ReferenceEquals(input, value));
        }

        private CallInfoProjection(Function owner, Node call, CallInfo before, Node[] inputs, ArgSlot[] slots,
            (ExceptionScalarState State, Capture Capture, CallInfoProjection? Previous)[] captures, EqualPhi[] equalPhis)
        {
            _owner = owner; _call = call; _before = before; _beforeInputArray = call.In;
            _beforeInputs = [.. call.In]; _beforeSlotList = before.Slots;
            _beforeSlots = [.. before.Slots]; _afterInputs = inputs; _afterSlots = slots; _captures = captures;
            _equalPhis = equalPhis;
            _pc = call.Addr; _target = before.Target; _indirect = before.Indirect;
            _op = call.Op;
            _noReturn = before.NoReturn; _intrinsic = before.Intrinsic;
            _block = call.Block!; _scope = _block.Scope;
        }

        internal static CallInfoProjection? Prepare(Function owner, Node call,
            IReadOnlyList<Node> inputs, IReadOnlyList<ArgSlot> slots,
            IReadOnlyDictionary<Node, Node>? provedEqualJoinPhis = null)
        {
            if (call is not { Dead: false, Op: Op.Call or Op.TailCall, Block: { } block, Aux: CallInfo before } ||
                !owner.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
                before.Slots.Count != call.In.Length || before.Slots.Distinct().Count() != before.Slots.Count ||
                slots.Count != inputs.Count || slots.Distinct().Count() != slots.Count || slots.Count > before.Slots.Count)
                return null;
            if (before.Indirect && !slots.Contains(new ArgSlot(ArgSlotKind.Target, 0))) return null;
            var equalPhis = new List<EqualPhi>();
            int previous = -1;
            for (int i = 0; i < slots.Count; i++)
            {
                int at = before.Slots.IndexOf(slots[i]);
                if (at <= previous) return null;
                if (!ReferenceEquals(call.In[at], inputs[i]))
                {
                    Node original = call.In[at];
                    if (provedEqualJoinPhis == null || !provedEqualJoinPhis.TryGetValue(original, out Node? value) ||
                        !ReferenceEquals(value, inputs[i]) || original is not { Dead: false, Op: Op.Phi, Aux: null, In.Length: 2 } ||
                        !ReferenceEquals(original.Block, block) || !block.Phis.Contains(original) || block.Preds.Count != 2 ||
                        original.Type != value.Type || original.In.Any(input => !ReferenceEquals(input, value))) return null;
                    equalPhis.Add(new(original, value));
                }
                previous = at;
            }
            var captures = new List<(ExceptionScalarState, Capture, CallInfoProjection?)>();
            foreach (Node store in block.Nodes.Take(block.Nodes.IndexOf(call)))
                if (store is { Dead: false, Op: Op.Store, In.Length: 2 } &&
                    store.In[0].Aux is ExceptionScalarState state && ReferenceEquals(state.Owner, owner))
                {
                    Capture? capture = state._captures.FirstOrDefault(c => ReferenceEquals(c.Store, store) &&
                        ReferenceEquals(c.Call, call));
                    if (capture == null) continue;
                    if (!RetainedCaptureCurrent(owner, store, call)) return null;
                    state._callInfoProjections.TryGetValue(capture, out CallInfoProjection? old);
                    captures.Add((state, capture, old));
                }
            return new(owner, call, before, inputs.ToArray(), slots.ToArray(), captures.ToArray(), equalPhis.ToArray());
        }

        private bool BeforeDescriptorCurrent() => _before.Target == _target && _before.Indirect == _indirect &&
            _before.NoReturn == _noReturn && _before.Intrinsic == _intrinsic &&
            ReferenceEquals(_before.Slots, _beforeSlotList) && _before.Slots.SequenceEqual(_beforeSlots) &&
            _beforeInputArray.SequenceEqual(_beforeInputs) &&
            _equalPhis.All(phi => phi.Current()) &&
            _captures.All(pair => pair.Previous == null || pair.Previous.FrozenCurrent());

        internal bool FrozenCurrent() => _committed && _after != null && BeforeDescriptorCurrent() &&
            _after.Target == _target && _after.Indirect == _indirect && _after.NoReturn == _noReturn &&
            _after.Intrinsic == _intrinsic && ReferenceEquals(_after.Slots, _afterSlotList) &&
            _after.Slots.SequenceEqual(_afterSlots) && _afterInputArray != null &&
            _afterInputArray.SequenceEqual(_afterInputs);

        internal bool TryApply(CallInfo after)
        {
            if (_committed || !ReferenceEquals(_call.Aux, _before) ||
                !ReferenceEquals(_call.In, _beforeInputArray) || !BeforeDescriptorCurrent() ||
                _captures.Any(pair => !RetainedCaptureCurrent(_owner, pair.Capture.Store, _call))) return false;
            _call.In = [.. _afterInputs]; _call.Aux = after;
            if (Commit()) return true;
            // No state receives a certificate until every participant passed.
            // Restore the exact original containers on a refused commitment.
            _call.In = _beforeInputArray; _call.Aux = _before;
            return false;
        }

        private bool Commit()
        {
            if (_committed || !BeforeDescriptorCurrent() || _call.Aux is not CallInfo after ||
                ReferenceEquals(after, _before) || after.Target != _target || after.Indirect != _indirect ||
                after.NoReturn != _noReturn || after.Intrinsic != _intrinsic ||
                !after.Slots.SequenceEqual(_afterSlots) || !_call.In.SequenceEqual(_afterInputs) ||
                _call.Op != _op || _call.Addr != _pc || _call.Dead || !ReferenceEquals(_call.Block, _block) ||
                !_owner.Blocks.Contains(_block) || !_block.Nodes.Contains(_call) || _block.Scope != _scope)
                return false;
            foreach (var (state, capture, old) in _captures)
                if (!state.CaptureHeaderCurrent() ||
                    (state._callInfoProjections.TryGetValue(capture, out CallInfoProjection? current) ?
                        !ReferenceEquals(current, old) : old != null)) return false;
            _after = after; _afterInputArray = _call.In; _afterSlotList = after.Slots; _committed = true;
            foreach (var (state, capture, _) in _captures) state._callInfoProjections[capture] = this;
            return true;
        }

        internal void Rollback()
        {
            if (!_committed) return;
            // The enclosing whole-search transaction is the only user of this
            // reversal. No subsequent projection may have consumed this token.
            if (_captures.Any(pair => !pair.State._callInfoProjections.TryGetValue(pair.Capture, out var current) ||
                    !ReferenceEquals(current, this)))
                throw new InvalidOperationException("exception call projection consumed before rollback");
            foreach (var (state, capture, previous) in _captures)
                if (previous == null) state._callInfoProjections.Remove(capture);
                else state._callInfoProjections[capture] = previous;
            _call.In = _beforeInputArray; _call.Aux = _before; _committed = false;
        }

        internal bool Current() => FrozenCurrent() && _after != null &&
            _after.Target == _target && _after.Indirect == _indirect && _after.NoReturn == _noReturn &&
            _after.Intrinsic == _intrinsic && ReferenceEquals(_after.Slots, _afterSlotList) &&
            _after.Slots.SequenceEqual(_afterSlots) && ReferenceEquals(_call.In, _afterInputArray) &&
            _call.Op == _op && !_call.Dead && _call.Addr == _pc && ReferenceEquals(_call.Aux, _after) &&
            _call.In.SequenceEqual(_afterInputs) && ReferenceEquals(_call.Block, _block) &&
            _owner.Blocks.Contains(_block) && _block.Nodes.Contains(_call) && _block.Scope == _scope;
    }
}
