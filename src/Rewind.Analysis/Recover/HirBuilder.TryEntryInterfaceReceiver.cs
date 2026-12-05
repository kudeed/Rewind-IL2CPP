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
    private readonly Block _search, _source, _gate;
    private readonly TryRegionInfo _region;
    private readonly int _index, _outer;
    private readonly ulong _funclet;
    private readonly Func<bool> _complete;
    private readonly bool _capturedComplete;
    private readonly Func<bool>[] _origins;

    private sealed record Entry(Block Source, Block Gate, Block Normal, Block Handler,
        Node Enter, Node Branch, Node? Transfer, int Index);

    private TryEntryInterfaceReceiverWitness(Function function, Node definition, Node receiver,
        Block search, Entry entry, Func<bool> complete)
    {
        _function = function; _definition = definition; _receiver = receiver; _search = search;
        _source = entry.Source; _gate = entry.Gate;
        _index = entry.Index; _region = function.TryRegions[_index];
        _outer = _region.Outer; _funclet = _region.Funclet;
        _complete = complete; _capturedComplete = complete();
        // A split entry is evidence about the retained original blocks, not licence
        // to relocate the producer. Keep its complete prefix and actual CFG edges.
        _origins = ReferenceEquals(_source, _gate)
            ? [FreezeBlock(_gate)] : [FreezeBlock(_source), FreezeBlock(_gate)];
    }

    internal static TryEntryInterfaceReceiverWitness? Capture(Function function, Node definition,
        Node receiver, Block search, Func<bool> complete) =>
        complete() && TryEntry(function, definition, receiver, search, out Entry entry)
            ? new(function, definition, receiver, search, entry, complete) : null;

    internal bool Current => _capturedComplete && _complete() &&
        _index >= 0 && _index < _function.TryRegions.Count &&
        ReferenceEquals(_function.TryRegions[_index], _region) &&
        _region.Index == _index && _region.Outer == _outer && _region.Funclet == _funclet &&
        ReferenceEquals(_definition.Block, _source) && _origins.All(p => p()) &&
        TryEntry(_function, _definition, _receiver, _search, out Entry entry) &&
        ReferenceEquals(entry.Source, _source) && ReferenceEquals(entry.Gate, _gate);

    // Pure native entry predicate exposed to boundary fixtures. It does not claim
    // the receiver has a managed type; the existing source checks must prove that.
    internal static bool ProvesEntry(Function function, Node definition, Node receiver, Block search) =>
        TryEntry(function, definition, receiver, search, out _);

    private static bool TryEntry(Function function, Node definition, Node receiver, Block search,
        out Entry entry)
    {
        entry = null!;
        if (function.Problems.Count != 0 ||
            definition is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0,
                Block: { Scope: -1 } source, Aux: CallInfo { NoReturn: false } } ||
            receiver is not { Dead: false, Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1 } ||
            !ReferenceEquals(receiver.In[0], definition) || !ReferenceEquals(receiver.Block, source) ||
            receiver.Addr != definition.Addr ||
            !DeclaredInterfaceDispatchProof.ImmutableSource(function, receiver) ||
            !ClosedInterfaceProducerReturn.UniqueProjection(function, receiver) ||
            search.Scope < 0 || (search.Scope & 1) != 0 ||
            function.Blocks.Count(b => ReferenceEquals(b, source)) != 1 ||
            function.Blocks.Count(b => ReferenceEquals(b, search)) != 1) return false;
        int index = search.Scope >> 1;
        if (index < 0 || index >= function.TryRegions.Count) return false;
        var entries = function.TryGates().Where(g => g.Region == index).ToArray();
        if (entries.Length != 1) return false;
        Block gate = entries[0].Gate;
        if (gate.Scope != -1 || function.Blocks.Count(b => ReferenceEquals(b, gate)) != 1 ||
            gate.Terminator is not { Dead: false, Op: Op.Branch, In.Length: 1 } branch ||
            branch.In[0] is not { Dead: false, Op: Op.Idiom, Type: VT.I1, In.Length: 0,
                Aux: int actualIndex } enter || !Function.IsTryEntry(enter) || actualIndex != index ||
            !ReferenceEquals(enter.Block, gate) || !ReferenceEquals(branch.Block, gate) ||
            gate.Succs.Count != 2 || ReferenceEquals(gate.Succs[0], gate.Succs[1])) return false;
        TryRegionInfo region = function.TryRegions[index];
        Block handler = gate.Succs[0], normal = gate.Succs[1];
        if (region.Index != index || region.Outer != -1 || region.Funclet == 0 ||
            handler.Scope != 2 * index + 1 || handler.Start != region.Funclet ||
            normal.Scope != 2 * index ||
            function.Blocks.Count(b => ReferenceEquals(b, handler)) != 1 ||
            function.Blocks.Count(b => ReferenceEquals(b, normal)) != 1 ||
            !normal.Preds.SequenceEqual(new[] { gate }) || !handler.Preds.SequenceEqual(new[] { gate })) return false;
        int definedAt = source.Nodes.IndexOf(definition), returnedAt = source.Nodes.IndexOf(receiver),
            entryAt = gate.Nodes.IndexOf(enter), branchAt = gate.Nodes.IndexOf(branch);
        if (definedAt < 0 || returnedAt <= definedAt || entryAt < 0 || branchAt <= entryAt) return false;

        Node? transfer = null;
        if (ReferenceEquals(source, gate))
        {
            if (entryAt <= returnedAt) return false;
        }
        else
        {
            // The real foreach entry may be split from the successful producer.
            // Accept only its immediate original jump to a pure TryEntry block.
            // Backedges may enter that gate; the producer must dominate them and
            // the gate, so none can provide an uninitialised or re-evaluated value.
            if (source.Terminator is not { Dead: false, Op: Op.Jump, Type: VT.None, In.Length: 0 } jump ||
                !ReferenceEquals(jump.Block, source) || source.Nodes.IndexOf(jump) <= returnedAt ||
                !source.Succs.SequenceEqual(new[] { gate }) ||
                gate.Preds.Count(p => ReferenceEquals(p, source)) != 1 ||
                gate.Preds.Any(p => function.Blocks.Count(b => ReferenceEquals(b, p)) != 1 ||
                    p.Succs.Count(b => ReferenceEquals(b, gate)) != 1) ||
                gate.Nodes.Any(n => !n.Dead && !ReferenceEquals(n, enter) && !ReferenceEquals(n, branch)) ||
                source.Nodes.Skip(returnedAt + 1).Any(n => !n.Dead && !ReferenceEquals(n, jump) &&
                    !(n is { Op: Op.Proj, In.Length: 1 } && ReferenceEquals(n.In[0], definition) &&
                      ReferenceEquals(n.Block, source) && n.Addr == definition.Addr))) return false;
            transfer = jump;
        }
        var cfg = new Cfg(function);
        if (!cfg.IsReachable(source) || !cfg.IsReachable(gate) || !cfg.IsReachable(normal) ||
            !cfg.IsReachable(search) || !cfg.Dominates(source, gate) ||
            !cfg.Dominates(gate, normal) || !cfg.Dominates(normal, search)) return false;
        entry = new(source, gate, normal, handler, enter, branch, transfer, index);
        return true;
    }

    private static Func<bool> FreezeBlock(Block block)
    {
        int scope = block.Scope; ulong start = block.Start, end = block.End;
        Node[] nodes = [.. block.Nodes], phis = [.. block.Phis];
        Block[] predecessors = [.. block.Preds], successors = [.. block.Succs];
        Func<bool>[] origins = phis.Concat(nodes).Select(Freeze).ToArray();
        return () => block.Scope == scope && block.Start == start && block.End == end &&
            block.Nodes.SequenceEqual(nodes) && block.Phis.SequenceEqual(phis) &&
            block.Preds.SequenceEqual(predecessors) && block.Succs.SequenceEqual(successors) &&
            origins.All(p => p());
    }

    private static Func<bool> Freeze(Node node)
    {
        bool dead = node.Dead; Op op = node.Op; VT type = node.Type; long immediate = node.Imm; object? auxiliary = node.Aux;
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
        return () => node.Dead == dead && node.Op == op && node.Type == type && node.Imm == immediate &&
            ReferenceEquals(node.Aux, auxiliary) && ReferenceEquals(node.Block, block) && node.Addr == address &&
            ReferenceEquals(node.In, array) && node.In.SequenceEqual(inputs) && callUnchanged();
    }
}
