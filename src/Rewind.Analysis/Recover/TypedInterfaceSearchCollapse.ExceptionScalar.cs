using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal sealed partial class TypedInterfaceSearchCollapse
{
    private bool ExceptionContractCurrent() => _binding.Unchanged() && _abi.Known &&
        !_abi.UsesFullySharedRuntime && !_abi.UsesFullySharedReturnBuffer && _abi.ReturnBuffer == null &&
        _abi.Params.SequenceEqual(_parameters) && _abi.Return == _return &&
        ReferenceEquals(_abi.ReturnType, _returnType) && _abi.ReturnSize == _returnSize &&
        _abi.ReturnCount == _returnCount && _binding.Method.Slot == _search.Slot &&
        InterfaceRegisterParameters.Proves(_binding.Method, _abi, _binding);

    // The whole-search rule already proved which metadata reads/helper effects
    // belong to this managed invocation. Its scalar certificate additionally
    // freezes the actual final route and call descriptor. It does not reuse a
    // pre-fold epoch after mutating that epoch's graph.
    private sealed class ExceptionSearchReplacement
    {
        private sealed record Pin(Node Node, Op Operation, VT Type, ulong Pc, long Imm, object? Aux,
            Node[] Inputs, Node[] Values, Block? Block)
        {
            internal static Pin Of(Node node) => new(node, node.Op, node.Type, node.Addr, node.Imm,
                node.Aux, node.In, [.. node.In], node.Block);
            internal bool Current() => Node.Op == Operation && Node.Type == Type && Node.Addr == Pc && Node.Imm == Imm &&
                ReferenceEquals(Node.Aux, Aux) && ReferenceEquals(Node.In, Inputs) && Inputs.SequenceEqual(Values) &&
                ReferenceEquals(Node.Block, Block);
            internal bool DeadValueAllowed => Operation is Op.Const or Op.Param or Op.Undef or Op.SlotValue or Op.Phi or Op.Proj or
                Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or Op.Shl or Op.ShrS or Op.ShrU or
                Op.Not or Op.Neg or Op.ZExt or Op.SExt or Op.Trunc or Op.CmpEq or Op.CmpNe;
        }

        private readonly Function _owner;
        private readonly Plan _plan;
        private readonly Node _slot, _entry;
        private readonly CallInfo _info;
        private readonly List<ArgSlot> _slotList;
        private readonly ArgSlot[] _slotValues;
        private readonly Node[] _callInputs, _callValues;
        private readonly Node[] _startNodes, _joinNodes;
        private readonly Pin[] _pins;
        private readonly int _scope;

        internal ExceptionSearchReplacement(Function owner, Plan plan, Node slot, Node entry, CallInfo info)
        {
            _owner = owner; _plan = plan; _slot = slot; _entry = entry; _info = info;
            _slotList = info.Slots; _slotValues = [.. info.Slots];
            _callInputs = plan.Proof._call.In; _callValues = [.. _callInputs]; _scope = plan.Join.Scope;
            _startNodes = plan.Proof._search.Start.Nodes.Where(node => !node.Dead).ToArray();
            _joinNodes = plan.Join.Nodes.Where(node => !node.Dead).ToArray();
            // These are the exact retained blocks touched by Apply. Ordinary
            // DCE of a known pure value is allowed; a new statement or changed
            // input/target cannot acquire the old transfer certificate.
            _pins = _startNodes.Concat(_joinNodes).Distinct().Select(Pin.Of).ToArray();
        }

        internal bool Current()
        {
            var proof = _plan.Proof; var search = proof._search; Node call = proof._call;
            Block start = search.Start, join = _plan.Join;
            if (!proof.ExceptionContractCurrent() || !_plan.CallProjection.Current() ||
                !_owner.Blocks.Contains(start) || !_owner.Blocks.Contains(join) ||
                _plan.Region.Any(_owner.Blocks.Contains) || start.Scope != _scope || join.Scope != _scope ||
                start.Terminator is not { Op: Op.Jump, In.Length: 0, Aux: null } ||
                !start.Succs.SequenceEqual(new[] { join }) || !join.Preds.SequenceEqual(new[] { start }) ||
                join.Phis.Any(node => !node.Dead) || !ReferenceEquals(call.Block, join) || call.Dead ||
                !ReferenceEquals(call.Aux, _info) || _info.Target != 0 || !_info.Indirect ||
                _info.NoReturn || _info.Intrinsic != null || !ReferenceEquals(_info.Slots, _slotList) ||
                !_slotList.SequenceEqual(_slotValues) || !ReferenceEquals(call.In, _callInputs) ||
                !_callInputs.SequenceEqual(_callValues) ||
                _slot.Dead || !_slot.IsConstValue(search.Slot) || _slot.Type != VT.I64 || _slot.Aux != null || _slot.In.Length != 0 ||
                _entry.Dead || _entry.Op != Op.Idiom || _entry.Imm != (long)IdiomKind.InterfaceEntry || _entry.Type != VT.I64 ||
                _entry.Aux != null || !_entry.In.SequenceEqual(new[] { search.Receiver, search.Interface, _slot }) ||
                _entry.Addr != call.Addr || _slot.Addr != call.Addr ||
                !start.Nodes.Where(node => !node.Dead).SequenceEqual(_startNodes.Where(node => !node.Dead)) ||
                !join.Nodes.Where(node => !node.Dead).SequenceEqual(_joinNodes.Where(node => !node.Dead)) ||
                _pins.Any(pin => pin.Node.Dead ? !pin.DeadValueAllowed : !pin.Current())) return false;
            int at = join.Nodes.IndexOf(call);
            return at >= 0 && join.Nodes.IndexOf(_entry) >= 0 && join.Nodes.IndexOf(_entry) < at &&
                join.Nodes.IndexOf(_slot) >= 0 && join.Nodes.IndexOf(_slot) < join.Nodes.IndexOf(_entry);
        }
    }

    private sealed class ExceptionSearchRollback
    {
        private sealed record SavedBlock(Block Block, Node[] Nodes, Node[] Phis, Block[] Preds, Block[] Succs);
        private sealed record SavedNode(Node Node, Op Op, VT Type, long Imm, object? Aux,
            Node[] Container, Node[] Inputs, Block? Block, ulong Pc, bool Dead);
        private readonly Function _owner;
        private readonly Block[] _blocks;
        private readonly SavedBlock[] _blockValues;
        private readonly SavedNode[] _nodes;
        private readonly int _nextId;

        internal ExceptionSearchRollback(Function owner)
        {
            _owner = owner; _blocks = [.. owner.Blocks]; _nextId = owner.NextId;
            _blockValues = _blocks.Select(block => new SavedBlock(block, [.. block.Nodes], [.. block.Phis],
                [.. block.Preds], [.. block.Succs])).ToArray();
            _nodes = _blocks.SelectMany(block => block.Phis.Concat(block.Nodes)).Distinct().Select(node =>
                new SavedNode(node, node.Op, node.Type, node.Imm, node.Aux, node.In, [.. node.In],
                    node.Block, node.Addr, node.Dead)).ToArray();
        }

        internal void Restore()
        {
            _owner.Blocks.Clear(); _owner.Blocks.AddRange(_blocks); _owner.NextId = _nextId;
            foreach (SavedBlock saved in _blockValues)
            {
                saved.Block.Nodes.Clear(); saved.Block.Nodes.AddRange(saved.Nodes);
                saved.Block.Phis.Clear(); saved.Block.Phis.AddRange(saved.Phis);
                saved.Block.Preds.Clear(); saved.Block.Preds.AddRange(saved.Preds);
                saved.Block.Succs.Clear(); saved.Block.Succs.AddRange(saved.Succs);
            }
            foreach (SavedNode saved in _nodes)
            {
                Node node = saved.Node;
                node.Op = saved.Op; node.Type = saved.Type; node.Imm = saved.Imm; node.Aux = saved.Aux;
                node.In = saved.Container; saved.Inputs.CopyTo(saved.Container, 0);
                node.Block = saved.Block; node.Addr = saved.Pc; node.Dead = saved.Dead;
            }
        }
    }
}
