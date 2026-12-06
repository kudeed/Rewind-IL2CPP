using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

[assembly: InternalsVisibleTo("TypedInterfaceIntegerSnapshotSmoke")]

namespace Rewind.Analysis.Recover;

/// <summary>
/// A completed typed interface invocation proves exactly which integer registers are
/// arguments. Unknown native calls also capture the other x0-x8 registers. Removing
/// only pure, non-argument captures lets ordinary DCE retire their stale return lanes
/// and phi cycles. No new call is selected here and no return-lane guard is weakened.
/// </summary>
internal sealed class TypedInterfaceIntegerSnapshot
{
    private readonly Function _function;
    private readonly Node _call;
    private readonly Block _block;
    private readonly ulong _address;
    private readonly CallInfo _info;
    private readonly Node[] _inputArray;
    private readonly Node[] _inputs;
    private readonly List<ArgSlot> _slotList;
    private readonly ArgSlot[] _slots;
    private readonly Dictionary<Node, (int Slot, Node Address)>? _stackOrigins;
    private readonly KeyValuePair<Node, (int Slot, Node Address)>[] _stackSnapshot;
    private readonly MethodDef _method;
    private readonly MethodAbi _abi;
    private readonly ClosedInterfaceDispatchContract? _binding;
    private readonly AbiParam[] _parameters;
    private readonly ReturnKind _return;
    private readonly TypeSig _returnType;
    private readonly int _returnSize;
    private readonly Func<bool> _stillSelected;
    private readonly Epoch _epoch;

    // One shared native-IR snapshot per builder, not one full copy per invocation.
    // BuildRounds returns its final builder immediately before Trim. Pinning this
    // epoch rejects stale successful choices if any internal edge, CFG membership,
    // call descriptor or native origin changed in that interval.
    internal sealed class Epoch
    {
        private readonly Function _function;
        private readonly RegisterModel _registers;
        private readonly ulong _address, _end;
        private readonly int _nextId;
        private readonly Block[] _blocks;
        private readonly (Block Block, ulong Start, ulong End, int Scope, Block[] Preds,
            Block[] Succs, Node[] Phis, Node[] Nodes)[] _blockShapes;
        private readonly KeyValuePair<int, Node>[] _parameters, _stackParameters;
        private readonly (TryRegionInfo Region, int Index, int Outer, ulong Funclet)[] _regions;
        private readonly NodeShape[] _nodes;

        private sealed record CallShape(CallInfo Info, ulong Target, bool Indirect,
            bool NoReturn, string? Intrinsic, List<ArgSlot> Slots, ArgSlot[] SlotValues,
            Dictionary<Node, (int Slot, Node Address)>? Origins,
            KeyValuePair<Node, (int Slot, Node Address)>[] OriginValues)
        {
            internal static CallShape Of(CallInfo info) => new(info, info.Target, info.Indirect,
                info.NoReturn, info.Intrinsic, info.Slots, [.. info.Slots], info.SpeculativeStackInputs,
                info.SpeculativeStackInputs?.ToArray() ?? []);
            internal bool Unchanged() => Info.Target == Target && Info.Indirect == Indirect &&
                Info.NoReturn == NoReturn && Info.Intrinsic == Intrinsic &&
                ReferenceEquals(Info.Slots, Slots) && Info.Slots.SequenceEqual(SlotValues) &&
                ReferenceEquals(Info.SpeculativeStackInputs, Origins) &&
                (Origins?.Count ?? 0) == OriginValues.Length &&
                OriginValues.All(p => Origins!.TryGetValue(p.Key, out var value) && value == p.Value);
        }

        private sealed record NodeShape(Node Node, Op Op, VT Type, long Imm, object? Aux,
            Block? Block, ulong Address, bool Dead, Node[] InputArray, Node[] Inputs,
            CallShape? Call, Block[]? SwitchTargets)
        {
            internal static NodeShape Of(Node node) => new(node, node.Op, node.Type, node.Imm,
                node.Aux, node.Block, node.Addr, node.Dead, node.In, [.. node.In],
                node.Aux is CallInfo info ? CallShape.Of(info) : null,
                node.Aux is List<Block> targets ? targets.ToArray() : null);
            internal bool Unchanged() => Node.Op == Op && Node.Type == Type && Node.Imm == Imm &&
                ReferenceEquals(Node.Aux, Aux) && ReferenceEquals(Node.Block, Block) &&
                Node.Addr == Address && Node.Dead == Dead && ReferenceEquals(Node.In, InputArray) &&
                Node.In.SequenceEqual(Inputs) && (Call == null || Call.Unchanged()) &&
                (SwitchTargets == null || Node.Aux is List<Block> targets && targets.SequenceEqual(SwitchTargets));
        }

        private Epoch(Function function, Node[] nodes)
        {
            _function = function; _registers = function.Regs;
            _address = function.Address; _end = function.End; _nextId = function.NextId;
            _blocks = [.. function.Blocks];
            _blockShapes = function.Blocks.Select(b => (b, b.Start, b.End, b.Scope,
                b.Preds.ToArray(), b.Succs.ToArray(), b.Phis.ToArray(), b.Nodes.ToArray())).ToArray();
            _parameters = function.Params.ToArray(); _stackParameters = function.StackParams.ToArray();
            _regions = function.TryRegions.Select(r => (r, r.Index, r.Outer, r.Funclet)).ToArray();
            _nodes = nodes.Select(NodeShape.Of).ToArray();
        }

        internal static Epoch? Capture(Function function)
        {
            var seen = new HashSet<Node>();
            var pending = new Stack<Node>(function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
                .Concat(function.Params.Values).Concat(function.StackParams.Values));
            while (pending.Count != 0)
            {
                Node node = pending.Pop();
                if (!seen.Add(node)) continue;
                if (seen.Count > 100000) return null;
                foreach (Node input in node.In) pending.Push(input);
            }
            return new(function, seen.ToArray());
        }

        // Passive diagnostics only. The caller evaluates this after diagnostic selection;
        // it does not rebase the proof or change any of the acceptance conditions below.
        // In particular, a detached allocation still invalidates the original epoch.
        internal object DescribeChanges(Function function)
        {
            bool blocks = function.Blocks.SequenceEqual(_blocks);
            bool parameters = function.Params.Count == _parameters.Length &&
                _parameters.All(p => function.Params.TryGetValue(p.Key, out Node? n) && ReferenceEquals(n, p.Value));
            bool stackParameters = function.StackParams.Count == _stackParameters.Length &&
                _stackParameters.All(p => function.StackParams.TryGetValue(p.Key, out Node? n) && ReferenceEquals(n, p.Value));
            bool regions = function.TryRegions.Count == _regions.Length &&
                _regions.Select(p => p.Region).SequenceEqual(function.TryRegions) &&
                _regions.All(p => p.Region.Index == p.Index && p.Region.Outer == p.Outer && p.Region.Funclet == p.Funclet);
            var changedBlocks = _blockShapes.Where(p => p.Block.Start != p.Start || p.Block.End != p.End ||
                p.Block.Scope != p.Scope || !p.Block.Preds.SequenceEqual(p.Preds) ||
                !p.Block.Succs.SequenceEqual(p.Succs) || !p.Block.Phis.SequenceEqual(p.Phis) ||
                !p.Block.Nodes.SequenceEqual(p.Nodes)).ToArray();
            NodeShape[] changedNodes = _nodes.Where(n => !n.Unchanged()).ToArray();
            return new
            {
                schema = "rewind.proof-epoch-difference.v1",
                same_function = ReferenceEquals(function, _function),
                same_register_model = ReferenceEquals(function.Regs, _registers),
                same_address = function.Address == _address,
                same_end = function.End == _end,
                captured_next_id = _nextId,
                current_next_id = function.NextId,
                same_next_id = function.NextId == _nextId,
                same_blocks = blocks,
                same_parameters = parameters,
                same_stack_parameters = stackParameters,
                same_regions = regions,
                changed_block_count = changedBlocks.Length,
                changed_node_count = changedNodes.Length,
                block_details_truncated = changedBlocks.Length > 16,
                node_details_truncated = changedNodes.Length > 16,
                changed_blocks = changedBlocks.Take(16).Select(p => new
                {
                    id = p.Block.Id,
                    same_extent = p.Block.Start == p.Start && p.Block.End == p.End,
                    same_scope = p.Block.Scope == p.Scope,
                    same_predecessors = p.Block.Preds.SequenceEqual(p.Preds),
                    same_successors = p.Block.Succs.SequenceEqual(p.Succs),
                    same_phis = p.Block.Phis.SequenceEqual(p.Phis),
                    same_nodes = p.Block.Nodes.SequenceEqual(p.Nodes)
                }).ToArray(),
                changed_nodes = changedNodes.Take(16).Select(p => new
                {
                    id = p.Node.Id,
                    captured_op = p.Op.ToString(),
                    current_op = p.Node.Op.ToString(),
                    captured_type = p.Type.ToString(),
                    current_type = p.Node.Type.ToString(),
                    same_immediate = p.Node.Imm == p.Imm,
                    same_auxiliary = ReferenceEquals(p.Node.Aux, p.Aux),
                    same_block = ReferenceEquals(p.Node.Block, p.Block),
                    same_address = p.Node.Addr == p.Address,
                    same_dead = p.Node.Dead == p.Dead,
                    same_input_array = ReferenceEquals(p.Node.In, p.InputArray),
                    same_inputs = p.Node.In.SequenceEqual(p.Inputs),
                    same_call = p.Call == null || p.Call.Unchanged(),
                    same_switch_targets = p.SwitchTargets == null ||
                        p.Node.Aux is List<Block> targets && targets.SequenceEqual(p.SwitchTargets)
                }).ToArray()
            };
        }

        private bool SameGraph(Function function) => ReferenceEquals(function, _function) &&
            ReferenceEquals(function.Regs, _registers) && function.Address == _address &&
            function.End == _end && function.Blocks.SequenceEqual(_blocks) &&
            function.Params.Count == _parameters.Length && function.StackParams.Count == _stackParameters.Length &&
            _parameters.All(p => function.Params.TryGetValue(p.Key, out Node? n) && ReferenceEquals(n, p.Value)) &&
            _stackParameters.All(p => function.StackParams.TryGetValue(p.Key, out Node? n) && ReferenceEquals(n, p.Value)) &&
            function.TryRegions.Count == _regions.Length && _regions.Select(p => p.Region).SequenceEqual(function.TryRegions) &&
            _regions.All(p => p.Region.Index == p.Index && p.Region.Outer == p.Outer && p.Region.Funclet == p.Funclet) &&
            _blockShapes.All(p => p.Block.Start == p.Start && p.Block.End == p.End && p.Block.Scope == p.Scope &&
                p.Block.Preds.SequenceEqual(p.Preds) && p.Block.Succs.SequenceEqual(p.Succs) &&
                p.Block.Phis.SequenceEqual(p.Phis) && p.Block.Nodes.SequenceEqual(p.Nodes)) &&
            _nodes.All(n => n.Unchanged());

        internal bool Unchanged(Function function) => function.NextId == _nextId && SameGraph(function);

        // During HIR construction, ValueFor may create detached scratch nodes in the
        // original Function solely to format a managed argument. They advance NextId
        // but do not alter any block, parameter, region or captured node. Rebase only
        // after Build completes, and only when every graph-shape check still matches.
        internal bool UnchangedExceptNextId(Function function) => function.NextId >= _nextId && SameGraph(function);
    }

    private TypedInterfaceIntegerSnapshot(Function function, Node call, MethodDef method,
        MethodAbi abi, Func<bool> stillSelected, Epoch epoch, ClosedInterfaceDispatchContract? binding)
    {
        _function = function; _call = call; _block = call.Block!; _address = call.Addr;
        _info = (CallInfo)call.Aux!; _inputArray = call.In; _inputs = [.. call.In];
        _slotList = _info.Slots; _slots = [.. _info.Slots];
        _stackOrigins = _info.SpeculativeStackInputs;
        _stackSnapshot = _stackOrigins?.ToArray() ?? [];
        _method = method; _abi = abi; _binding = binding; _parameters = [.. abi.Params];
        _return = abi.Return; _returnType = abi.ReturnType; _returnSize = abi.ReturnSize;
        _stillSelected = stillSelected;
        _epoch = epoch;
    }

    // The caller records this only after the existing complete search/receiver/ABI/
    // return-lane proofs and BuildCall succeeded without adding a problem.
    internal static TypedInterfaceIntegerSnapshot? CaptureSuccessfulInvocation(
        Function function, Node call, MethodDef method, MethodAbi abi, Func<bool> stillSelected,
        Epoch? epoch = null, ClosedInterfaceDispatchContract? binding = null)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || !stillSelected() ||
            !TypedInterfaceFloatingSnapshot.RegisterParameterScalarReturnAbi(method, abi, binding) ||
            !IntegerSnapshot(call) || call.Block is not { } block ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(call)) return null;
        epoch ??= Epoch.Capture(function);
        return epoch == null ? null : new(function, call, method, abi, stillSelected, epoch, binding);
    }

    // Kept separate from successful managed invocations. The original complete
    // lookup and zero-argument interface declaration prove only the native inputs.
    // Strict pure-use/epoch checks below keep every call, descriptor and side effect.
    internal static TypedInterfaceIntegerSnapshot? CaptureRetainedPhysicalAbi(
        Function function, RetainedInterfacePhysicalAbi physical, Epoch epoch)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            !physical.Current(function) || !IntegerSnapshot(physical.Call)) return null;
        return new(function, physical.Call, physical.Method, physical.Abi,
            () => physical.Current(function), epoch, physical.Binding);
    }

    /// <summary>
    /// x0-x8 still have the exact original order. Earlier proven FP/stack trimming
    /// may have removed some following slots; it cannot invent or reorder a slot.
    /// A partly trimmed integer capture is not a fresh witness for this rule.
    /// </summary>
    private static bool IntegerSnapshot(Node call)
    {
        if (call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: not null } ||
            call.Aux is not CallInfo { Target: 0, Indirect: true, NoReturn: false, Intrinsic: null } info ||
            call.In.Length is < 10 or > 30 || info.Slots.Count != call.In.Length) return false;
        int previous = -1;
        for (int i = 0; i < call.In.Length; i++)
        {
            ArgSlot slot = info.Slots[i];
            if (call.In[i].Dead) return false;
            if (i < 10)
            {
                ArgSlot expected = i == 0 ? new(ArgSlotKind.Target, 0) : new(ArgSlotKind.IntReg, i - 1);
                if (slot != expected || call.In[i].Type != VT.I64) return false;
                previous = i;
                continue;
            }
            int ordinal;
            if (slot.Kind == ArgSlotKind.FloatReg && slot.Index is >= 0 and <= 29 && slot.Index % 4 < 2)
            {
                ordinal = 10 + slot.Index / 4 * 2 + slot.Index % 4;
                if (call.In[i].Type != VT.I32) return false;
            }
            else if (slot.Kind == ArgSlotKind.Stack && slot.Index is >= 0 and < 4)
            {
                ordinal = 26 + slot.Index;
                if (call.In[i].Type != VT.I64) return false;
            }
            else return false;
            if (ordinal <= previous) return false;
            previous = ordinal;
        }
        return true;
    }

    /// <returns>Removed integer capture inputs, never calls, stores or ABI arguments.</returns>
    internal static int Trim(Function function, IEnumerable<TypedInterfaceIntegerSnapshot> captures)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64)) return 0;
        TypedInterfaceIntegerSnapshot[] proofs = captures.ToArray();
        // Validate all shared epochs before changing any call. Earlier trims in this
        // same batch can then affect only proved unused inputs; each later call's own
        // identity/ABI and its pure dependency graph are still rechecked below.
        var validEpochs = proofs.Select(p => p._epoch).Distinct()
            .Where(e => e.Unchanged(function)).ToHashSet();
        int removed = 0;
        foreach (TypedInterfaceIntegerSnapshot proof in proofs)
        {
            if (!validEpochs.Contains(proof._epoch) || !proof.Unchanged(function)) continue;
            var requiredRegisters = proof._parameters.Where(p => p.Pass == PassKind.Integer)
                .Select(p => p.Position).ToHashSet();
            var requiredSlots = proof._parameters.SelectMany(InterfaceRegisterParameters.Slots).ToHashSet();
            // Every exact ABI input and the target stay in this same call. Their
            // transitive producers remain live even if an extra register aliases one.
            var requiredValues = new HashSet<Node> { proof._inputs[0] };
            for (int i = 1; i < proof._inputs.Length; i++)
                if (requiredSlots.Contains(proof._slots[i])) requiredValues.Add(proof._inputs[i]);
            var cut = new HashSet<int>();
            for (int i = 1; i < 10; i++)
                if (!requiredRegisters.Contains(proof._slots[i].Index) &&
                    PureCaptureGraph(function, proof._inputs[i], requiredValues)) cut.Add(i);
            if (cut.Count == 0) continue;
            // Preserve the original target, receiver, arguments, MethodInfo, all FP
            // slots, all stack slots and their exact provenance object. A new CallInfo
            // makes this consumed witness stale and prevents its reuse.
            var info = new CallInfo
            {
                Target = proof._info.Target, Indirect = proof._info.Indirect,
                Intrinsic = proof._info.Intrinsic, NoReturn = proof._info.NoReturn,
                Slots = proof._slots.Where((_, i) => !cut.Contains(i)).ToList(),
                SpeculativeStackInputs = proof._stackOrigins,
            };
            Node[] retainedInputs = proof._inputs.Where((_, i) => !cut.Contains(i)).ToArray();
            var exceptionProjection = ExceptionScalarState.CallInfoProjection.Prepare(
                function, proof._call, retainedInputs, info.Slots);
            if (exceptionProjection == null || !exceptionProjection.TryApply(info)) continue;
            removed += cut.Count;
        }
        return removed;
    }

    private bool Unchanged(Function function) =>
        ReferenceEquals(function, _function) && ReferenceEquals(_call.Block, _block) &&
        function.Blocks.Contains(_block) && _block.Nodes.Contains(_call) && _call.Addr == _address &&
        ReferenceEquals(_call.Aux, _info) && ReferenceEquals(_call.In, _inputArray) &&
        _call.In.SequenceEqual(_inputs) && ReferenceEquals(_info.Slots, _slotList) &&
        _info.Slots.SequenceEqual(_slots) && IntegerSnapshot(_call) &&
        ReferenceEquals(_info.SpeculativeStackInputs, _stackOrigins) &&
        (_stackOrigins?.Count ?? 0) == _stackSnapshot.Length &&
        _stackSnapshot.All(p => _stackOrigins!.TryGetValue(p.Key, out var value) && value == p.Value) &&
        _stillSelected() && TypedInterfaceFloatingSnapshot.RegisterParameterScalarReturnAbi(_method, _abi, _binding) &&
        _abi.Params.SequenceEqual(_parameters) && _abi.Return == _return &&
        ReferenceEquals(_abi.ReturnType, _returnType) && _abi.ReturnSize == _returnSize;

    private static bool PureCaptureGraph(Function function, Node root, HashSet<Node> requiredValues)
    {
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>();
        pending.Push(root);
        while (pending.Count != 0)
        {
            Node node = pending.Pop();
            if (!seen.Add(node)) continue;
            if (seen.Count > 4096 || node.Dead || !node.Type.IsInt()) return false;
            // An identical input retained by the same call is an independent liveness
            // root. This admits a duplicate target pointer, not a different load whose
            // address merely looks similar.
            if (requiredValues.Contains(node)) continue;
            if (node.Aux != null) return false;
            if (node.Op == Op.Param)
            {
                if (node.In.Length != 0 || node.Imm is < 0 or > int.MaxValue ||
                    !function.Params.TryGetValue((int)node.Imm, out Node? parameter) ||
                    !ReferenceEquals(parameter, node)) return false;
                continue;
            }
            if (node.Op is Op.Const or Op.Undef or Op.SlotValue)
            {
                if (node.In.Length != 0 || node.Block != null &&
                    (!function.Blocks.Contains(node.Block) || !node.Block.Nodes.Contains(node))) return false;
                continue;
            }
            if (node.Block is not { } block || !function.Blocks.Contains(block)) return false;
            if (node.Op == Op.Phi)
            {
                if (!block.Phis.Contains(node) || node.In.Length == 0 ||
                    node.In.Length != block.Preds.Count || block.Preds.Distinct().Count() != block.Preds.Count ||
                    node.In.Any(n => n.Type != node.Type)) return false;
                foreach (Node input in node.In) pending.Push(input);
                continue;
            }
            if (!block.Nodes.Contains(node)) return false;
            if (node.Op == Op.Proj)
            {
                if (node.Type != VT.I64 || node.In.Length != 1 ||
                    node.Imm is not (CallResult.IntReturn or CallResult.IntReturn2) ||
                    node.In[0] is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0,
                        Aux: CallInfo { NoReturn: false } } producer ||
                    !ReferenceEquals(producer.Block, block) || producer.Addr != node.Addr) return false;
                int producerAt = block.Nodes.IndexOf(producer);
                if (producerAt < 0 || producerAt >= block.Nodes.IndexOf(node)) return false;
                // Calls are roots of DeadCode.Run. No producer input, native effect,
                // result used elsewhere or exception edge is removed by dropping this use.
                continue;
            }
            // Only total bit-vector operations. Reads, casts with runtime checks,
            // division, pointer dereferences and opaque intrinsics are not traversed.
            int arity = node.Op switch
            {
                Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or
                    Op.Shl or Op.ShrU or Op.ShrS => 2,
                Op.ZExt or Op.SExt or Op.Trunc or Op.Neg or Op.Not => 1,
                _ => 0,
            };
            if (arity == 0 || node.In.Length != arity || node.In.Any(n => !n.Type.IsInt())) return false;
            foreach (Node input in node.In) pending.Push(input);
        }
        return true;
    }
}
