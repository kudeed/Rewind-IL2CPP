using System.Collections.Frozen;

namespace Rewind.Analysis.Ir;

/// <summary>
/// The local landing region selected by each original native call. This function-owned input is consumed
/// immediately after lifting, while every potentially throwing helper is still present. Later queries
/// describe surviving original calls only; removed calls can project to managed throwing expressions.
/// This is not a no-throw claim: -1 means no local landing pad. Missing entries are unknown.
/// </summary>
internal sealed class NativeExceptionInputs
{
    internal readonly record struct Call(int Region, bool Indirect, ulong Target);
    private readonly Function _owner;
    private readonly ulong _start, _end;
    private Dictionary<Node, Call>? _bound;
    private readonly (int Index, int Outer, ulong Funclet)[] _regions;
    private readonly FrozenDictionary<ulong, Call> _calls;

    internal NativeExceptionInputs(Function owner, Dictionary<ulong, Call> calls)
    {
        _owner = owner;
        _start = owner.Address;
        _end = owner.End;
        _regions = owner.TryRegions.Select(r => (r.Index, r.Outer, r.Funclet)).ToArray();
        _calls = calls.ToFrozenDictionary();
    }

    private bool Current(Function owner) => ReferenceEquals(owner, _owner) && owner.Problems.Count == 0 && owner.Address == _start && owner.End == _end &&
        owner.TryRegions.Count == _regions.Length &&
        owner.TryRegions.Select(r => (r.Index, r.Outer, r.Funclet)).SequenceEqual(_regions);

    // Only the original nodes are admitted. An inline clone or a later synthesized call cannot borrow a
    // native call's handler merely by carrying the same source address.
    internal void Bind(Function owner)
    {
        if (_bound != null || !Current(owner)) return;
        _bound = [];
        foreach (Node call in owner.Blocks.SelectMany(block => block.Nodes))
            if (!call.Dead && Matches(call, out Call native)) _bound[call] = native;
    }

    private bool Matches(Node call, out Call native)
    {
        native = default;
        return call.Op is Op.Call or Op.TailCall && call.Aux is CallInfo { Intrinsic: null } info &&
            _calls.TryGetValue(call.Addr, out native) && native.Indirect == info.Indirect &&
            (info.Indirect || native.Target == info.Target);
    }

    internal bool TryHandler(Function owner, Node call, out int region)
    {
        region = -1;
        if (call.Dead || call.Block is not { } block || !owner.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
            !Current(owner) || _bound == null || !_bound.TryGetValue(call, out Call bound) ||
            !Matches(call, out Call current) || bound != current) return false;
        region = current.Region;
        return true;
    }

    /// <summary>
    /// Conservative observation edges: an unmatched typed catch can propagate to its protected outer
    /// handlers. This does not change the exact nearest native identity returned by TryHandler.
    /// </summary>
    internal bool MayReachHandler(Function owner, Node call, int region)
    {
        if (!TryHandler(owner, call, out int nearest)) return true;
        if (nearest < 0) return false;
        int scope = 2 * nearest;
        for (int depth = 0; scope >= 0 && depth < 64; depth++)
        {
            int index = scope >> 1;
            if ((uint)index >= (uint)owner.TryRegions.Count) return true;
            if ((scope & 1) == 0 && index == region) return true;
            scope = owner.TryRegions[index].Outer;
        }
        return scope >= 0; // An unbounded/invalid scope chain is not an exclusion proof.
    }

    /// <summary>Original PCs, including helpers later removed. Enumeration does not locate their managed projections.</summary>
    internal IReadOnlyDictionary<ulong, Call>? CallsFor(Function owner) => Current(owner) ? _calls : null;
}
