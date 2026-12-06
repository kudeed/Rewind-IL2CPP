namespace Rewind.Analysis.Ir;

internal sealed partial class ExceptionScalarState
{
    private readonly List<InterfaceSearchTransfer> _searchTransfers = [];
    private readonly Dictionary<Capture, InterfaceSearchTransfer> _lookupTransfers = [];

    // Only TypedInterfaceSearchCollapse's complete native search + closed
    // callvirt proof may consume this token. An isolated helper is not pure.
    // Preparation does not modify a capture, a CallInfo, or an exception edge.
    internal sealed class InterfaceSearchTransfer
    {
        private sealed record ValueBefore(ExceptionScalarState State, Capture Capture,
            ScalarValueWitness Proof);
        private sealed record Pair(ExceptionScalarState State, Capture Lookup, Capture Dispatch,
            ScalarValueWitness LookupValue);
        private sealed class RemovedCall
        {
            private readonly Node _call, _store;
            private readonly CallInfo _info;
            private readonly Capture _origin;
            private readonly CallInfoProjection? _projection;
            private readonly Node[] _inputs, _inputValues, _storeInputs, _storeValues;
            private readonly List<ArgSlot> _slots;
            private readonly ArgSlot[] _slotValues;
            private readonly ulong _pc, _target;
            private readonly bool _indirect, _noReturn;
            private readonly string? _intrinsic;
            private readonly Block _block;
            private readonly int _scope;

            internal RemovedCall(ExceptionScalarState state, Capture capture)
            {
                _origin = capture; state._callInfoProjections.TryGetValue(capture, out _projection);
                _call = capture.Call; _store = capture.Store; _info = (CallInfo)_call.Aux!;
                _inputs = _call.In; _inputValues = [.. _inputs]; _storeInputs = _store.In;
                _storeValues = [.. _storeInputs]; _slots = _info.Slots; _slotValues = [.. _slots];
                _pc = _call.Addr; _target = _info.Target; _indirect = _info.Indirect;
                _noReturn = _info.NoReturn; _intrinsic = _info.Intrinsic;
                _block = _call.Block!; _scope = _block.Scope;
            }

            internal bool Current(Function owner) => !owner.Blocks.Contains(_block) &&
                _origin.Info.Target == _origin.Target && _origin.Info.Indirect == _origin.Indirect &&
                _origin.Info.NoReturn == _origin.NoReturn && _origin.Info.Intrinsic == _origin.Intrinsic &&
                (_projection == null ? ReferenceEquals(_info, _origin.Info) : _projection.FrozenCurrent()) &&
                _block.Scope == _scope && ReferenceEquals(_call.Block, _block) &&
                ReferenceEquals(_store.Block, _block) && _call.Op == Op.Call && _call.Addr == _pc &&
                ReferenceEquals(_call.Aux, _info) && _info.Target == _target &&
                _info.Indirect == _indirect && _info.NoReturn == _noReturn && _info.Intrinsic == _intrinsic &&
                ReferenceEquals(_info.Slots, _slots) && _slots.SequenceEqual(_slotValues) &&
                ReferenceEquals(_call.In, _inputs) && _inputs.SequenceEqual(_inputValues) &&
                _store.Op == Op.Store && _store.Type == VT.None && _store.Aux == null && _store.Addr == _pc &&
                ReferenceEquals(_store.In, _storeInputs) && _storeInputs.SequenceEqual(_storeValues);
        }

        private readonly Function _owner;
        private readonly Node _lookup, _dispatch;
        private readonly Pair[] _pairs;
        private readonly ValueBefore[] _values;
        private readonly ExceptionScalarState[] _states;
        private readonly RemovedCall[] _removedCalls;
        private readonly Func<bool> _closedContractCurrent;
        private Func<bool>? _replacementCurrent;
        private bool _committed;

        private InterfaceSearchTransfer(Function owner, Node lookup, Node dispatch, Pair[] pairs,
            ValueBefore[] values, ExceptionScalarState[] states, Func<bool> closedContractCurrent)
        {
            _owner = owner; _lookup = lookup; _dispatch = dispatch; _pairs = pairs; _values = values;
            _states = states; _closedContractCurrent = closedContractCurrent;
            _removedCalls = pairs.Select(pair => new RemovedCall(pair.State, pair.Lookup)).ToArray();
        }

        internal bool HasCaptures => _states.Length != 0;

        internal static InterfaceSearchTransfer? Prepare(Function owner, Node lookup, Node dispatch,
            Func<bool> closedContractCurrent)
        {
            if (!closedContractCurrent() || lookup.Block == null || dispatch.Block == null ||
                lookup.Block.Scope != dispatch.Block.Scope) return null;
            var states = owner.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes))
                .SelectMany(node => node.In).Where(input => input.Aux is ExceptionScalarState)
                .Select(input => (ExceptionScalarState)input.Aux!).Distinct()
                .Where(state => ReferenceEquals(state.Owner, owner) && state._captures.Any(capture =>
                    ReferenceEquals(capture.Call, lookup) || ReferenceEquals(capture.Call, dispatch))).ToArray();
            var pairs = new List<Pair>(); var values = new List<ValueBefore>();
            foreach (ExceptionScalarState state in states)
            {
                if (!state.CaptureHeaderCurrent()) return null;
                Capture? source = state._captures.SingleOrDefault(c => ReferenceEquals(c.Call, lookup));
                Capture? destination = state._captures.SingleOrDefault(c => ReferenceEquals(c.Call, dispatch));
                if (source != null)
                {
                    if (destination == null || !state.LiveCaptureCurrent(source) ||
                        !state.LiveCaptureCurrent(destination) || source.Value == null || destination.Value == null ||
                        !source.Value.Current(destination.Store.In[1]) || !destination.Value.Current(source.Store.In[1]))
                        return null;
                    pairs.Add(new(state, source, destination, source.Value));
                }
                else if (destination == null || !state.LiveCaptureCurrent(destination)) return null;
                // A known search rewrite may change the ordered-node sequence of
                // a retained original load. Every affected value must be current
                // before that rewrite. The complete transaction, never an equal
                // Node name, authorizes freezing its resulting order afterwards.
                foreach (Capture capture in state._captures.Where(c => state.Live(c.Store)))
                {
                    if (capture.Value == null || capture.Store.In.Length != 2 ||
                        !capture.Value.Current(capture.Store.In[1])) return null;
                    values.Add(new(state, capture, capture.Value));
                }
            }
            return new(owner, lookup, dispatch, pairs.ToArray(), values.ToArray(), states, closedContractCurrent);
        }

        internal bool AllowsStore(Node node) => _states.Any(state => state._captures.Any(capture =>
            ReferenceEquals(capture.Store, node) &&
            (ReferenceEquals(capture.Call, _lookup) || ReferenceEquals(capture.Call, _dispatch)) &&
            RetainedCaptureCurrent(_owner, node, capture.Call)));

        // Called only after the complete search transaction checked its exact
        // final graph and before any certificate is published. On false the
        // caller rolls back the entire graph and the CallInfo projection.
        internal bool Commit(Func<bool> replacementCurrent)
        {
            if (_committed || !_closedContractCurrent() || !replacementCurrent()) return false;
            var after = new Dictionary<Capture, ScalarValueWitness>();
            foreach (ValueBefore value in _values)
            {
                Capture capture = value.Capture;
                if (!ReferenceEquals(capture.Value, value.Proof)) return false;
                if (!value.State.Live(capture.Store))
                {
                    if (!_pairs.Any(pair => ReferenceEquals(pair.Lookup, capture))) return false;
                    continue;
                }
                if (capture.Store.In.Length != 2 ||
                    !value.Proof.SameValueForSearchTransfer(capture.Store.In[1]) ||
                    !ScalarValueWitness.TryCapture(_owner, capture.Store.In[1], out ScalarValueWitness? proof) ||
                    !value.Proof.Loads.SetEquals(proof!.Loads)) return false;
                after.Add(capture, proof!);
            }
            foreach (Pair pair in _pairs)
            {
                if (pair.State.Live(pair.Lookup.Call) || pair.State.Live(pair.Lookup.Store) ||
                    !pair.State.Live(pair.Dispatch.Call) || !pair.State.Live(pair.Dispatch.Store) ||
                    pair.State.CatchOwner(pair.Dispatch.Call.Block!.Scope) != pair.State.Region ||
                    pair.Dispatch.Store.In.Length != 2 ||
                    !pair.LookupValue.SameValueForSearchTransfer(pair.Dispatch.Store.In[1]) ||
                    !after.ContainsKey(pair.Dispatch)) return false;
            }
            if (_removedCalls.Any(call => !call.Current(_owner))) return false;
            if (_pairs.Any(pair => pair.State._lookupTransfers.ContainsKey(pair.Lookup))) return false;
            _replacementCurrent = replacementCurrent;
            // Everything above is read-only. There is no partial publication on
            // any refusal, including a stale final descriptor or changed value.
            foreach (var (capture, proof) in after) capture.Value = proof;
            _committed = true;
            foreach (ExceptionScalarState state in _states) state._searchTransfers.Add(this);
            foreach (Pair pair in _pairs) pair.State._lookupTransfers.Add(pair.Lookup, this);
            return true;
        }

        private static Capture? CurrentCapture(ExceptionScalarState state, Capture original)
        {
            var seen = new HashSet<Capture>();
            while (seen.Add(original) && seen.Count <= 32)
            {
                if (state.Live(original.Store)) return original;
                if (!state._lookupTransfers.TryGetValue(original, out InterfaceSearchTransfer? transfer)) return null;
                Pair? pair = transfer._pairs.SingleOrDefault(pair => ReferenceEquals(pair.State, state) &&
                    ReferenceEquals(pair.Lookup, original));
                if (pair == null) return null;
                original = pair.Dispatch;
            }
            return null;
        }

        internal bool Current()
        {
            if (!_committed || _replacementCurrent == null || !_closedContractCurrent() ||
                !_replacementCurrent() || _removedCalls.Any(call => !call.Current(_owner))) return false;
            foreach (Pair pair in _pairs)
                if (!pair.State.LiveCaptureCurrent(pair.Dispatch) ||
                    !pair.LookupValue.SameValueForSearchTransfer(pair.Dispatch.Store.In[1])) return false;
            foreach (ValueBefore before in _values)
            {
                Capture? capture = CurrentCapture(before.State, before.Capture);
                if (capture == null || capture.Store.In.Length != 2 || capture.Value == null ||
                    !before.Proof.SameValueForSearchTransfer(capture.Store.In[1]) ||
                    !capture.Value.Current(capture.Store.In[1])) return false;
            }
            return true;
        }
    }
}
