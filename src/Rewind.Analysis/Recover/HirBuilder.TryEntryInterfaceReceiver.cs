using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<(Node Receiver, Block Search), TryEntryInterfaceReceiverWitness>
        _tryEntryInterfaceReceiverSources = [];

    private bool InterfaceSnapshotAcrossTryEntry(Node definition, RetainedInterfaceSearchProof.Match search)
    {
        var key = (search.Receiver, search.Start);
        if (_tryEntryInterfaceReceiverSources.TryGetValue(key, out var prior)) return prior.Current;
        bool Complete() => _fn.Problems.Count == 0 && !_h.Problems.Any(p =>
            p.StartsWith("lift: ", StringComparison.Ordinal) ||
            p.StartsWith("exception handling not reconstructed", StringComparison.Ordinal));
        TryEntryInterfaceReceiverWitness? proof = TryEntryInterfaceReceiverWitness.Capture(
            _fn, definition, search.Receiver, search.Start, Complete);
        if (proof == null) return false;
        _tryEntryInterfaceReceiverSources.Add(key, proof);
        return true;
    }
}

/// <summary>
/// A successful original call has already defined one immutable x0/local before
/// the original TryEntry. Reading that local in the protected normal body does
/// not reevaluate the producer or move its exceptions into the catch. The actual
/// HCall, fresh HLocal, closed return/ABI and consumer proofs remain separate.
/// </summary>
internal sealed class TryEntryInterfaceReceiverWitness
{
    private readonly Function _function;
    private readonly Node _definition, _receiver;
    private readonly Block _search, _gate, _normal, _handler;
    private readonly TryRegionInfo _region;
    private readonly int _index, _outer;
    private readonly ulong _funclet;
    private readonly Node[] _gateNodes;
    private readonly Func<bool> _complete;
    private readonly bool _capturedComplete;
    private readonly Func<bool>[] _origins;

    private TryEntryInterfaceReceiverWitness(Function function, Node definition, Node receiver,
        Block search, Func<bool> complete)
    {
        _function = function; _definition = definition; _receiver = receiver; _search = search;
        _gate = definition.Block!; _handler = _gate.Succs[0]; _normal = _gate.Succs[1];
        _index = search.Scope >> 1; _region = function.TryRegions[_index];
        _outer = _region.Outer; _funclet = _region.Funclet;
        _gateNodes = [.. _gate.Nodes]; _complete = complete; _capturedComplete = complete();
        _origins = [Freeze(definition), Freeze(receiver), Freeze(_gate.Terminator!.In[0]), Freeze(_gate.Terminator!)];
    }

    internal static TryEntryInterfaceReceiverWitness? Capture(Function function, Node definition,
        Node receiver, Block search, Func<bool> complete) =>
        complete() && ProvesEntry(function, definition, receiver, search)
            ? new(function, definition, receiver, search, complete) : null;

    internal bool Current => _capturedComplete && _complete() &&
        _index >= 0 && _index < _function.TryRegions.Count &&
        ReferenceEquals(_function.TryRegions[_index], _region) &&
        _region.Index == _index && _region.Outer == _outer && _region.Funclet == _funclet &&
        ReferenceEquals(_definition.Block, _gate) && _gate.Nodes.SequenceEqual(_gateNodes) &&
        _gate.Succs.SequenceEqual(new[] { _handler, _normal }) && _origins.All(p => p()) &&
        ProvesEntry(_function, _definition, _receiver, _search);

    // Pure native entry predicate exposed to boundary fixtures. It does not claim
    // the receiver has a managed type; the existing source checks must prove that.
    internal static bool ProvesEntry(Function function, Node definition, Node receiver, Block search)
    {
        if (function.Problems.Count != 0 ||
            definition is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0,
                Block: { Scope: -1 } gate, Aux: CallInfo { NoReturn: false } } ||
            receiver is not { Dead: false, Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1 } ||
            !ReferenceEquals(receiver.In[0], definition) || !ReferenceEquals(receiver.Block, gate) ||
            receiver.Addr != definition.Addr ||
            !DeclaredInterfaceDispatchProof.ImmutableSource(function, receiver) ||
            !ClosedInterfaceProducerReturn.UniqueProjection(function, receiver) ||
            search.Scope < 0 || (search.Scope & 1) != 0 ||
            function.Blocks.Count(b => ReferenceEquals(b, search)) != 1 ||
            gate.Terminator is not { Dead: false, Op: Op.Branch, In.Length: 1 } branch ||
            branch.In[0] is not { Dead: false, Op: Op.Idiom, Type: VT.I1, In.Length: 0,
                Aux: int index } enter || !Function.IsTryEntry(enter) ||
            index != (search.Scope >> 1) || index < 0 || index >= function.TryRegions.Count ||
            !ReferenceEquals(enter.Block, gate) || !ReferenceEquals(branch.Block, gate) ||
            gate.Succs.Count != 2 || ReferenceEquals(gate.Succs[0], gate.Succs[1])) return false;
        TryRegionInfo region = function.TryRegions[index];
        Block handler = gate.Succs[0], normal = gate.Succs[1];
        if (region.Index != index || region.Outer != -1 || region.Funclet == 0 ||
            handler.Scope != 2 * index + 1 || handler.Start != region.Funclet ||
            normal.Scope != 2 * index ||
            !function.Blocks.Contains(handler) || !function.Blocks.Contains(normal) ||
            !normal.Preds.SequenceEqual(new[] { gate }) || !handler.Preds.SequenceEqual(new[] { gate })) return false;
        var entries = function.TryGates().Where(g => g.Region == index).ToArray();
        if (entries.Length != 1 || !ReferenceEquals(entries[0].Gate, gate)) return false;
        int definedAt = gate.Nodes.IndexOf(definition), returnedAt = gate.Nodes.IndexOf(receiver),
            entryAt = gate.Nodes.IndexOf(enter), branchAt = gate.Nodes.IndexOf(branch);
        if (definedAt < 0 || returnedAt <= definedAt || entryAt <= returnedAt || branchAt <= entryAt)
            return false;
        var cfg = new Cfg(function);
        return cfg.IsReachable(gate) && cfg.IsReachable(normal) && cfg.IsReachable(search) &&
            cfg.Dominates(gate, normal) && cfg.Dominates(normal, search);
    }

    private static Func<bool> Freeze(Node node)
    {
        Op op = node.Op; VT type = node.Type; long immediate = node.Imm; object? auxiliary = node.Aux;
        Block? block = node.Block; ulong address = node.Addr; Node[] array = node.In, inputs = [.. node.In];
        Func<bool> callUnchanged = () => true;
        if (node.Aux is CallInfo info)
        {
            ulong target = info.Target; bool indirect = info.Indirect, noReturn = info.NoReturn;
            string? intrinsic = info.Intrinsic; List<ArgSlot> slots = info.Slots; ArgSlot[] values = [.. slots];
            var origins = info.SpeculativeStackInputs;
            KeyValuePair<Node, (int Slot, Node Address)>[] originValues = origins?.ToArray() ?? [];
            callUnchanged = () => info.Target == target && info.Indirect == indirect && info.NoReturn == noReturn &&
                info.Intrinsic == intrinsic && ReferenceEquals(info.Slots, slots) && info.Slots.SequenceEqual(values) &&
                ReferenceEquals(info.SpeculativeStackInputs, origins) && (origins?.Count ?? 0) == originValues.Length &&
                originValues.All(p => origins!.TryGetValue(p.Key, out var value) && value == p.Value);
        }
        return () => !node.Dead && node.Op == op && node.Type == type && node.Imm == immediate &&
            ReferenceEquals(node.Aux, auxiliary) && ReferenceEquals(node.Block, block) && node.Addr == address &&
            ReferenceEquals(node.In, array) && node.In.SequenceEqual(inputs) && callUnchanged();
    }
}
