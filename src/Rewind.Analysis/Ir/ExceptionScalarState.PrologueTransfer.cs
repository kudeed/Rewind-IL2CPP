namespace Rewind.Analysis.Ir;

internal sealed partial class ExceptionScalarState
{
    // Called only around TryPrologues' existing, complete prefix move. It does
    // not move a node, delete an effect, or recapture a subsequently changed
    // graph. Publication is all-or-none after the original move is checked.
    internal static PrologueTransfer? PreparePrologueTransfer(Function owner, Block gate,
        Block body, IReadOnlyList<Node> moved)
    {
        PrologueTransfer? transfer = PrologueTransfer.Prepare(owner, gate, body, moved);
        if (transfer == null) return null;
        var states = owner.Blocks.SelectMany(block => block.Nodes)
            .Where(node => !node.Dead).SelectMany(node => node.In)
            .Select(node => node.Aux).OfType<ExceptionScalarState>().Distinct().ToArray();
        foreach (ExceptionScalarState state in states)
        {
            if (!ReferenceEquals(state.Owner, owner)) return null;
            bool nativeChecked = false;
            foreach (Capture capture in state._captures)
            {
                if (capture.Value == null) continue;
                ScalarValueWitness.LoadOrder[] orders = capture.Value.PrologueOrders(transfer).ToArray();
                if (orders.Length == 0) continue;
                if (!state._sealed || state._refused || capture.Store.In.Length != 2 ||
                    !capture.Value.Current(capture.Store.In[1])) return null;
                if (!nativeChecked)
                {
                    try { if (!state._nativeCurrent()) return null; }
                    catch { return null; }
                    nativeChecked = true;
                }
                foreach (ScalarValueWitness.LoadOrder order in orders)
                    if (!transfer.Add(order)) return null;
            }
        }
        return transfer.HasOrders ? transfer : null;
    }

    internal sealed class PrologueTransfer
    {
        private sealed record Pinned(Node Node, Op Op, VT Type, long Imm, object? Aux, ulong Addr,
            Node[] Container, Node[] Inputs, Block? Block);
        private readonly Function _owner;
        internal readonly Block OriginalGate, Body;
        private readonly Block _handler;
        private readonly Node _branch, _entry, _sp;
        private readonly int _region, _outer, _stackVariable;
        private readonly TryRegionInfo _info;
        private readonly ulong _funclet;
        private readonly Node[] _moved, _ordered, _gateOrdered;
        private readonly HashSet<Node> _movedSet, _orderedSet;
        private readonly HashSet<Node> _entryStackAddresses = [];
        private readonly Dictionary<Node, Pinned> _pins = [];
        private readonly List<ScalarValueWitness.LoadOrder> _orders = [];
        private bool _commitAttempted;

        private PrologueTransfer(Function owner, Block gate, Block body, IReadOnlyList<Node> moved,
            Node branch, Node entry, Node sp, int region)
        {
            _owner = owner; OriginalGate = gate; Body = body; _handler = gate.Succs[0];
            _branch = branch; _entry = entry; _sp = sp; _region = region;
            _info = owner.TryRegions[region]; _outer = _info.Outer; _funclet = _info.Funclet;
            _stackVariable = owner.Regs.StackPointer;
            _moved = [.. moved]; _movedSet = _moved.ToHashSet();
            _ordered = _moved.Where(ScalarValueWitness.LoadOrder.Ordered).ToArray();
            _orderedSet = _ordered.ToHashSet();
            _gateOrdered = gate.Nodes.Where(n => !n.Dead && ScalarValueWitness.LoadOrder.Ordered(n)).ToArray();
        }

        internal bool HasOrders => _orders.Count != 0;
        internal bool OwnedBy(Function owner) => ReferenceEquals(owner, _owner);
        internal Block? CurrentGate => _branch.Block;
        internal Node[] OrderedPrefix => _ordered;
        internal bool Moves(Node node) => _movedSet.Contains(node);
        internal bool WasMovedFrom(Block block, Node node) => ReferenceEquals(block, Body) && _orderedSet.Contains(node);

        private static bool OnStack(Node address, Node sp) => ReferenceEquals(address, sp) ||
            address is { Op: Op.Add, Type: VT.I64, In.Length: 2, Aux: null } &&
            ReferenceEquals(address.In[0], sp) && address.In[1].IsConst;

        internal static PrologueTransfer? Prepare(Function owner, Block gate, Block body, IReadOnlyList<Node> moved)
        {
            if (moved.Count is 0 or > 256 || moved.Distinct().Count() != moved.Count ||
                !owner.Blocks.Contains(gate) || !owner.Blocks.Contains(body) || ReferenceEquals(gate, body) ||
                body.Phis.Count != 0 || body.Preds.Count != 1 || !ReferenceEquals(body.Preds[0], gate) ||
                gate.Succs.Count != 2 || !ReferenceEquals(gate.Succs[1], body) ||
                gate.Terminator is not { Op: Op.Branch, Type: VT.None, In.Length: 1, Aux: null } branch ||
                !Function.IsTryEntry(branch.In[0]) || branch.In[0].Aux is not int region ||
                region < 0 || region >= owner.TryRegions.Count || owner.TryRegions[region].Index != region ||
                body.Scope != 2 * region || gate.Scope != owner.TryRegions[region].Outer ||
                !owner.Params.TryGetValue(owner.Regs.StackPointer, out Node? sp) ||
                sp is not { Op: Op.Param, Type: VT.I64, In.Length: 0, Aux: null } ||
                sp.Imm != owner.Regs.StackPointer) return null;

            // Recheck the exact maximal prefix selected by the real pass, not
            // an arbitrary subset of stores with similar stack offsets.
            var expected = new List<Node>();
            var inside = body.Nodes.ToHashSet();
            foreach (Node node in body.Nodes)
            {
                if (node.Dead) continue;
                bool available = node.In.All(input => !inside.Contains(input) || expected.Contains(input));
                bool movable = available && (node is { Op: Op.Add, Type: VT.I64, In.Length: 2 } && node.In[1].IsConst ||
                    node.Op is Op.Store or Op.Load && node.In.Length > 0 && OnStack(node.In[0], sp));
                if (!movable) break;
                expected.Add(node);
                if (expected.Count > 256) return null;
            }
            if (!expected.SequenceEqual(moved) || !moved.Any(node => node.Op == Op.Store)) return null;
            var proof = new PrologueTransfer(owner, gate, body, moved, branch, branch.In[0], sp, region);
            // A lifter-created gate consists of its original TryEntry and its
            // branch. The certificate never absorbs an existing call, memory
            // access, or another gate's prefix as if it were bookkeeping.
            if (!proof._gateOrdered.SequenceEqual(new[] { proof._entry, branch }) ||
                !proof.BeforeEdges() || !proof.Pin(sp, 0)) return null;
            foreach (Node node in moved)
                if (!proof.Pin(node, 0)) return null;
            proof._pins[branch] = Freeze(branch);
            proof._pins[proof._entry] = Freeze(proof._entry);
            return proof;
        }

        private static Pinned Freeze(Node node) => new(node, node.Op, node.Type, node.Imm, node.Aux,
            node.Addr, node.In, [.. node.In], node.Block);

        // A real SUB SP prologue can define this exact SP+constant expression
        // before the try gate. TryPrologues reuses it without moving it. Only
        // that original, effect-free entry definition may be an external Add;
        // another block, another pointer root or a later definition is not a
        // substitute. The usual pin still binds its inputs, offset and owner.
        private bool EntryStackAddressCurrent(Node node)
        {
            Block entry = _owner.Entry;
            if (!ReferenceEquals(node.Block, entry) || !_owner.Blocks.Contains(entry) ||
                entry.Scope != -1 || entry.Preds.Count != 0 ||
                _owner.Blocks.Any(block => block.Succs.Contains(entry)) ||
                node is not { Op: Op.Add, Type: VT.I64, In.Length: 2, Aux: null } ||
                !ReferenceEquals(node.In[0], _sp) || !node.In[1].IsConst) return false;
            int at = entry.Nodes.IndexOf(node);
            if (at < 0 || entry.Nodes.Take(at).Any(n => !n.Dead && ScalarValueWitness.LoadOrder.Ordered(n)))
                return false;
            // When the original gate has merged into entry, the definition
            // must still precede each moved node that actually uses it.
            return _moved.Where(n => n.In.Contains(node) && ReferenceEquals(n.Block, entry))
                .All(n => entry.Nodes.IndexOf(n) > at);
        }

        private bool Pin(Node node, int depth)
        {
            if (depth > 48 || _pins.Count >= 1024 || node.Dead || node.Aux != null) return false;
            if (_pins.ContainsKey(node)) return true;
            bool entryAddress = !_movedSet.Contains(node) && node.Op == Op.Add && EntryStackAddressCurrent(node);
            if (!_movedSet.Contains(node) && node.Op is not (Op.Param or Op.Const) && !entryAddress) return false;
            bool shape = node.Op switch
            {
                Op.Const => node.In.Length == 0 && node.Type is VT.I32 or VT.I64,
                Op.Param => node.In.Length == 0 && node.Type is VT.I32 or VT.I64 && node.Imm is >= 0 and <= int.MaxValue &&
                    _owner.Params.TryGetValue((int)node.Imm, out Node? p) && ReferenceEquals(p, node),
                Op.Add => node.Type == VT.I64 && node.In.Length == 2 && node.In[1].IsConst,
                Op.Load => node.Type is VT.I32 or VT.I64 && node.In.Length == 1 && node.Addr != 0 && OnStack(node.In[0], _sp),
                Op.Store => node.Type == VT.None && node.In.Length == 2 && node.Addr != 0 &&
                    node.In[1].Type is VT.I32 or VT.I64 && OnStack(node.In[0], _sp),
                _ => false
            };
            if (!shape || _movedSet.Contains(node) && (!ReferenceEquals(node.Block, Body) || !Body.Nodes.Contains(node))) return false;
            _pins.Add(node, Freeze(node));
            if (entryAddress) _entryStackAddresses.Add(node);
            return node.In.All(input => Pin(input, depth + 1));
        }

        private bool BeforeEdges() =>
            OriginalGate.Succs.SequenceEqual(new[] { _handler, Body }) &&
            Body.Preds.SequenceEqual(new[] { OriginalGate }) &&
            _owner.Blocks.SelectMany(block => block.Succs.Select(to => (From: block, To: to)))
                .Where(edge => ReferenceEquals(edge.To, Body)).Select(edge => edge.From)
                .SequenceEqual(new[] { OriginalGate });

        internal bool Add(ScalarValueWitness.LoadOrder order)
        {
            if (_orders.Contains(order)) return true;
            if (!order.PreparePrologue(this)) return false;
            _orders.Add(order); return true;
        }

        internal bool Commit()
        {
            if (_commitAttempted) return false;
            _commitAttempted = true;
            if (_orders.Count == 0 || !Current() || _orders.Any(order => !order.CheckPrologueCommit(this))) return false;
            // No witness is changed until every affected load order accepted
            // this same exact after-state. Failed transactions remain held.
            foreach (ScalarValueWitness.LoadOrder order in _orders) order.PublishPrologue(this);
            return true;
        }

        internal bool Current()
        {
            Block? gate = CurrentGate;
            if (gate == null || !_owner.Blocks.Contains(gate) || !_owner.Blocks.Contains(Body) ||
                !_owner.Blocks.Contains(_handler) || ReferenceEquals(gate, Body) ||
                !ReferenceEquals(gate, OriginalGate) && _owner.Blocks.Contains(OriginalGate) ||
                _region >= _owner.TryRegions.Count || !ReferenceEquals(_owner.TryRegions[_region], _info) ||
                _info.Index != _region || _info.Outer != _outer || _info.Funclet != _funclet ||
                gate.Scope != _outer || Body.Scope != 2 * _region || _handler.Scope != 2 * _region + 1 ||
                !ReferenceEquals(gate.Terminator, _branch) ||
                !gate.Succs.SequenceEqual(new[] { _handler, Body }) ||
                !Body.Preds.SequenceEqual(new[] { gate }) ||
                _owner.Regs.StackPointer != _stackVariable ||
                !_owner.Params.TryGetValue(_stackVariable, out Node? sp) || !ReferenceEquals(sp, _sp)) return false;
            if (!_owner.Blocks.SelectMany(block => block.Succs.Select(to => (From: block, To: to)))
                    .Where(edge => ReferenceEquals(edge.To, Body)).Select(edge => edge.From)
                    .SequenceEqual(new[] { gate })) return false;
            if (_entryStackAddresses.Any(node => !EntryStackAddressCurrent(node))) return false;

            foreach (Pinned old in _pins.Values)
            {
                Node node = old.Node;
                if (node.Dead || node.Op != old.Op || node.Type != old.Type || node.Imm != old.Imm ||
                    node.Addr != old.Addr || !ReferenceEquals(node.Aux, old.Aux) ||
                    !ReferenceEquals(node.In, old.Container) || !node.In.SequenceEqual(old.Inputs)) return false;
                if (_movedSet.Contains(node) || ReferenceEquals(node, _branch) || ReferenceEquals(node, _entry))
                {
                    if (!ReferenceEquals(node.Block, gate) || !gate.Nodes.Contains(node)) return false;
                }
                else if (node.Op == Op.Param)
                {
                    if (!_owner.Params.TryGetValue((int)node.Imm, out Node? p) || !ReferenceEquals(p, node)) return false;
                }
                else if (!ReferenceEquals(node.Block, old.Block)) return false;
            }
            // Only the original gate anchor may be carried into a surviving
            // same-scope block. No extra live effect may precede or enter the
            // middle of this moved prefix, and its original branch stays last.
            Node[] expected = [.. _gateOrdered.Take(_gateOrdered.Length - 1), .. _ordered, _branch];
            return gate.Nodes.Where(node => !node.Dead && ScalarValueWitness.LoadOrder.Ordered(node)).SequenceEqual(expected);
        }
    }

    internal sealed partial class ScalarValueWitness
    {
        internal IEnumerable<LoadOrder> PrologueOrders(PrologueTransfer transfer) =>
            _loadOrder.Values.Where(order => order.AffectedByPrologue(transfer));

        internal sealed partial class LoadOrder
        {
            private readonly List<PrologueTransfer> _prologueTransfers = [];

            internal bool AffectedByPrologue(PrologueTransfer transfer) => _parts.Any(part =>
                ReferenceEquals(part.Block, transfer.Body) && part.Ordered.Any(node => transfer.WasMovedFrom(part.Block, node)));

            internal bool PreparePrologue(PrologueTransfer transfer)
            {
                if (!transfer.OwnedBy(_owner) || transfer.Moves(_load) ||
                    _prologueTransfers.Any(move => ReferenceEquals(move.OriginalGate, transfer.OriginalGate)) || !Current()) return false;
                Part? part = _parts.SingleOrDefault(part => ReferenceEquals(part.Block, transfer.Body));
                return part != null && part.Ordered.Take(transfer.OrderedPrefix.Length).SequenceEqual(transfer.OrderedPrefix);
            }

            internal bool CheckPrologueCommit(PrologueTransfer transfer) =>
                !_prologueTransfers.Any(move => ReferenceEquals(move.OriginalGate, transfer.OriginalGate)) && CurrentWithPrologue(transfer);

            internal void PublishPrologue(PrologueTransfer transfer) => _prologueTransfers.Add(transfer);
        }
    }
}
