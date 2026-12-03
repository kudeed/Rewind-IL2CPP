using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record InvokerExceptionFlow(Dictionary<Block, Block[]> Handlers, Dictionary<Block, Block> TryBodies,
        Dictionary<Node, int> Calls, Dictionary<int, Block> Regions, bool UnlocatedProjections);

    // A try gate is a structural edge for reconstruction, not a possible throw before the protected
    // code starts. Packed-slot lifetimes instead enter a handler at the operations that can reach it.
    // Validate the complete scope graph first; incomplete native EH keeps the original representation.
    private InvokerExceptionFlow? InvokerFlow()
    {
        if (_fn.Problems.Any(problem => problem.StartsWith("exception handling", StringComparison.Ordinal))) return null;
        if (_fn.TryRegions.Count == 0)
            return _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 } || _fn.Blocks.Any(block => block.Scope != -1)
                ? null : new([], [], [], [], false);
        if (_fn.ExceptionInputs is not { } inputs || inputs.CallsFor(_fn) is not { } nativeCalls) return null;

        var members = _fn.Blocks.ToHashSet();
        var handlers = new Dictionary<int, Block>();
        var bodies = new Dictionary<Block, Block>();
        foreach (var (gate, region) in _fn.TryGates())
        {
            if (region < 0 || region >= _fn.TryRegions.Count || handlers.ContainsKey(region)) return null;
            TryRegionInfo info = _fn.TryRegions[region];
            Block handler = gate.Succs[0], body = gate.Succs[1];
            if (info.Index != region || info.Funclet == 0 || gate.Scope != info.Outer ||
                !members.Contains(handler) || !members.Contains(body) || ReferenceEquals(handler, body) ||
                handler.Scope != 2 * region + 1 || body.Scope != 2 * region ||
                !handler.Preds.Contains(gate) || !body.Preds.Contains(gate)) return null;
            handlers[region] = handler;
            bodies[gate] = body;
        }
        foreach (TryRegionInfo region in _fn.TryRegions)
            if (region.Funclet != 0 && !handlers.ContainsKey(region.Index)) return null;

        var exceptional = new Dictionary<Block, Block[]>();
        foreach (Block block in _fn.Blocks)
        {
            var pending = new List<Block>();
            var visited = new HashSet<int>();
            int scope = block.Scope;
            while (scope >= 0)
            {
                int region = scope >> 1;
                if (region >= _fn.TryRegions.Count || !visited.Add(region) ||
                    _fn.TryRegions[region].Index != region || !handlers.TryGetValue(region, out Block? handler)) return null;
                // A throw in a handler leaves that handler. It can still enter a protected outer region.
                // Conservative projection edges include every protected ancestor.
                if ((scope & 1) == 0) pending.Add(handler);
                scope = _fn.TryRegions[region].Outer;
            }
            if (scope != -1) return null;
            if (pending.Count != 0) exceptional[block] = pending.ToArray();
        }

        if (nativeCalls.Values.Any(call => call.Region < -1 || call.Region >= 0 && !handlers.ContainsKey(call.Region))) return null;
        var calls = new Dictionary<Node, int>();
        var present = new HashSet<ulong>();
        foreach (Node call in _fn.Blocks.SelectMany(block => block.Nodes))
        {
            if (call.Dead || call.Op is not (Op.Call or Op.TailCall) ||
                !inputs.TryHandler(_fn, call, out int region)) continue;
            if (region >= 0 && (!handlers.TryGetValue(region, out Block? handler) || call.Block == null ||
                !exceptional.TryGetValue(call.Block, out Block[]? active) || !active.Contains(handler))) return null;
            calls[call] = region;
            present.Add(call.Addr);
        }
        // Normalization can remove a native helper while retaining a managed expression that throws.
        // Its original PC alone does not locate that later evaluation. If any original call vanished,
        // keep all enclosing-handler observations possible at every live program point, including just
        // before a full overwrite. This is intentionally an over-approximation, never a no-throw proof.
        return new(exceptional, bodies, calls, handlers, nativeCalls.Keys.Any(pc => !present.Contains(pc)));
    }

    private bool InvokerProjectionMayThrow(Node node)
    {
        if (node.Op is Op.DivS or Op.DivU or Op.RemS or Op.RemU) return true;
        if (node.Op is Op.Load or Op.Store)
            return node.In.Length == 0 || !InvokerFrame(node.In[0], out _);
        return node.Op == Op.Idiom && node.Imm == (long)IdiomKind.InterfaceEntry ||
            node.Op is Op.Call or Op.TailCall && node.Aux is CallInfo { Intrinsic: not null };
    }

    private bool InvokerCapturesKeepExceptionPoint(InvokerPlan plan, InvokerExceptionFlow flow)
    {
        if (_fn.TryRegions.Count == 0) return true;
        if (plan.Call.Block == null || !flow.Calls.TryGetValue(plan.Call, out int nativeRegion)) return false;
        Block? nearest = flow.Handlers.TryGetValue(plan.Call.Block, out Block[]? active) ? active[0] : null;
        // The lowered managed call must still enter precisely the native call's nearest handler.
        // -1 is only "no local landing pad"; it never licenses deleting a throwing call.
        if (nativeRegion < 0 ? nearest != null : !ReferenceEquals(nearest, flow.Regions[nativeRegion])) return false;
        // Capturing a native argv word must remain nonthrowing. In particular do not introduce ldelema,
        // ldflda on a reference receiver, or a static initializer at the original packing store.
        // Already captured byrefs and inline fields of actual locals remain valid.
        bool Stable(InvokerStorage? storage) => storage?.Location == null || StableStorageAddress(storage.Location, 0);
        return Stable(plan.ReceiverStorage) && Stable(plan.Result) && plan.Arguments.All(argument => Stable(argument.Storage));
    }
}
