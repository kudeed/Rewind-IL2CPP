using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The fixed five-register runtime-invoker ABI writes one Boolean byte through r4.
/// This proof accounts for every original SP-derived address and every physical
/// output use before a builder may replace that invocation. A wide synthetic
/// snapshot is not a native read of the surrounding, possibly uninitialized bytes.
/// </summary>
internal sealed class BooleanReferenceInvokerCellProof
{
    internal sealed record Input(Node Call, Node Table, Node Result, Node Store, Node Argument,
        HashSet<Node> Snapshots);
    internal sealed record Cell(Input Input, int TableOffset, int ResultOffset, int WordOffset, Node? Read);

    private readonly Function _function;
    private readonly TypedInterfaceIntegerSnapshot.Epoch _epoch;
    private readonly Cell[] _cells;
    private BooleanReferenceInvokerCellProof(Function function, TypedInterfaceIntegerSnapshot.Epoch epoch, Cell[] cells)
    { _function = function; _epoch = epoch; _cells = cells; }
    internal IReadOnlyList<Cell> Cells => _cells;
    internal bool Unchanged(Function function) => ReferenceEquals(function, _function) && _epoch.Unchanged(function);

    internal static BooleanReferenceInvokerCellProof? Capture(Function function, IReadOnlyList<Input> inputs)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || function.TryRegions.Count != 0 ||
            inputs.Count is < 1 or > 16 || function.Blocks.Count is < 1 or > 128 ||
            !function.Params.TryGetValue(function.Regs.StackPointer, out Node? sp) ||
            sp is not { Dead: false, Op: Op.Param, Type: VT.I64, In.Length: 0, Aux: null } ||
            sp.Imm != function.Regs.StackPointer ||
            !AcyclicGraph(function)) return null;
        Node[] nodes = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        if (nodes.Length > 4096 || nodes.Distinct().Count() != nodes.Length || nodes.Sum(n => n.In.Length) > 16384) return null;
        var uses = new Dictionary<Node, List<Node>>();
        foreach (Node node in nodes)
            foreach (Node value in node.In)
            {
                if (!uses.TryGetValue(value, out List<Node>? users)) uses[value] = users = [];
                users.Add(node);
            }
        var byCall = new Dictionary<Node, Input>();
        var snapshots = new HashSet<Node>();
        foreach (Input input in inputs)
        {
            if (!byCall.TryAdd(input.Call, input) || !OriginalCall(function, input.Call) ||
                input.Store is not { Dead: false, Op: Op.Store, Type: VT.None, In.Length: 2, Aux: null, Addr: > 0 } ||
                !ReferenceEquals(input.Store.In[1], input.Argument) ||
                !ReferenceEquals(input.Store.Block, input.Call.Block) ||
                input.Argument is not { Dead: false, Type: VT.I64 } ||
                input.Argument.Op is not (Op.Param or Op.Const)) return null;
            List<Node> blockNodes = input.Call.Block!.Nodes;
            int stored = blockNodes.IndexOf(input.Store), called = blockNodes.IndexOf(input.Call);
            if (stored < 0 || stored >= called || blockNodes.Skip(stored + 1).Take(called - stored - 1)
                    .Any(n => !n.Dead && (n.Op is Op.Store or Op.Call || n.IsTerminator))) return null;
            foreach (Node snapshot in input.Snapshots)
            {
                if (!Synthetic(input.Call, snapshot, uses) || !snapshots.Add(snapshot)) return null;
            }
            for (int i = 26; i < 30; i++)
                if (!input.Snapshots.Contains(input.Call.In[i])) return null;
        }
        // An invoker returns through r4, never through an observed GP/FP projection.
        // Projections may survive only as unused physical captures of another fully
        // proved invocation in this group. No Phi or computed dependency is licensed.
        foreach (Input input in inputs)
        {
            if (uses.TryGetValue(input.Call, out List<Node>? callUsers))
                foreach (Node projection in callUsers.Distinct())
                    if (!PhysicalProjection(input.Call, projection) ||
                        uses.TryGetValue(projection, out List<Node>? projectionUsers) && projectionUsers.Any(user =>
                            !byCall.ContainsKey(user) || Enumerable.Range(0, user.In.Length)
                                .Any(i => ReferenceEquals(user.In[i], projection) && i < 6))) return null;
            for (int i = 6; i < 10; i++)
            {
                Node capture = input.Call.In[i];
                if (i == 9 && ReferenceEquals(capture, input.Call.In[0])) continue;
                if (capture is not { Dead: false, Op: Op.Const, Type: VT.I64, In.Length: 0, Aux: null }) return null;
            }
            for (int i = 10; i < 26; i++)
            {
                Node capture = input.Call.In[i];
                if (capture.Dead || capture.Type != VT.I32 || capture.Aux != null) return null;
                if (capture.Op is Op.Const or Op.Undef && capture.In.Length == 0) continue;
                if (capture.Op == Op.Param && capture.In.Length == 0 && capture.Imm is >= 0 and <= int.MaxValue &&
                    function.Params.TryGetValue((int)capture.Imm, out Node? original) && ReferenceEquals(original, capture)) continue;
                if (capture.Op == Op.Proj && capture.In.Length == 1 && byCall.ContainsKey(capture.In[0]) &&
                    PhysicalProjection(capture.In[0], capture)) continue;
                return null;
            }
        }

        var addresses = new Dictionary<Node, long> { [sp] = 0 };
        var pending = new Queue<Node>(); pending.Enqueue(sp);
        var memory = new List<(Node Node, long Offset)>();
        var callAddresses = new List<(Node Call, Node Address, long Offset)>();
        while (pending.TryDequeue(out Node? address))
        {
            if (addresses.Count > 512) return null;
            if (!uses.TryGetValue(address, out List<Node>? users)) continue;
            long at = addresses[address];
            foreach (Node use in users.Distinct())
            {
                if (use is { Op: Op.Add or Op.Sub, Type: VT.I64, In.Length: 2, Aux: null } &&
                    ReferenceEquals(use.In[0], address) &&
                    use.In[1] is { Dead: false, Op: Op.Const, Type: VT.I64, In.Length: 0, Aux: null } constant)
                {
                    long delta = IrBuilder.SImm(constant);
                    if (delta is < -1048576 or > 1048576) return null;
                    long next = use.Op == Op.Add ? at + delta : at - delta;
                    if (next is < -1048576 or > 1048576) return null;
                    if (addresses.TryGetValue(use, out long prior)) { if (prior != next) return null; }
                    else { addresses.Add(use, next); pending.Enqueue(use); }
                    continue;
                }
                if (use.Op == Op.Call && byCall.ContainsKey(use))
                { callAddresses.Add((use, address, at)); continue; }
                if (use.Op is not (Op.Load or Op.Store) || use.In.Length != (use.Op == Op.Load ? 1 : 2) ||
                    !ReferenceEquals(use.In[0], address) || use.In.Skip(1).Contains(address)) return null;
                memory.Add((use, at));
            }
        }
        var locations = new Dictionary<Node, (int Table, int Result, int Word)>();
        var resultOffsets = new HashSet<int>();
        foreach (Input input in inputs)
        {
            if (!addresses.TryGetValue(input.Table, out long table) || table is < -1048576 or > -8 || (table & 7) != 0 ||
                !addresses.TryGetValue(input.Result, out long result) || result is < -1048576 or > -1 ||
                !addresses.TryGetValue(input.Store.In[0], out long stored) || stored != table ||
                !resultOffsets.Add((int)result)) return null;
            int word = (int)result & ~7;
            if (Overlaps(table, 8, word, 8)) return null;
            locations.Add(input.Call, ((int)table, (int)result, word));
        }
        foreach (var use in callAddresses)
        {
            var info = (CallInfo)use.Call.Aux!;
            var location = locations[use.Call];
            for (int i = 0; i < use.Call.In.Length; i++)
                if (ReferenceEquals(use.Call.In[i], use.Address) &&
                    !(info.Slots[i] == new ArgSlot(ArgSlotKind.IntReg, 3) && use.Offset == location.Table) &&
                    !(info.Slots[i] == new ArgSlot(ArgSlotKind.IntReg, 4) && use.Offset == location.Result)) return null;
        }
        var reads = new Dictionary<Node, Node>();
        var initializers = new Dictionary<int, Node>();
        foreach (var access in memory.Distinct())
        {
            Node node = access.Node;
            if (snapshots.Contains(node)) continue;
            int size = (node.Op == Op.Load ? node.Type : node.In[1].Type).Bytes();
            if (size is <= 0 or > 16 || node.Aux != null) return null;
            foreach (var pair in locations)
            {
                var location = pair.Value;
                if (Overlaps(access.Offset, size, location.Table, 8) &&
                    !(node.Op == Op.Store && byCall.Values.Any(input => ReferenceEquals(input.Store, node)) &&
                        access.Offset == location.Table && size == 8)) return null;
                if (!Overlaps(access.Offset, size, location.Word, 8)) continue;
                // An actual wide read would observe bytes this ABI did not write.
                // Keep it explicit; only exact lifter snapshots were excluded above.
                if (node.Op == Op.Load)
                {
                    var owners = locations.Where(p => p.Value.Result == access.Offset).ToArray();
                    if (size != 1 || node.Type != VT.I8 || node.Addr == 0 || owners.Length != 1 ||
                        !ReferenceEquals(node.Block, owners[0].Key.Block)) return null;
                    Node producer = owners[0].Key; List<Node> blockNodes = producer.Block!.Nodes;
                    int from = blockNodes.IndexOf(producer), to = blockNodes.IndexOf(node);
                    if (from < 0 || to <= from || blockNodes.Skip(from + 1).Take(to - from - 1)
                        .Any(n => !n.Dead && n.IsEffect)) return null;
                    if (reads.TryGetValue(producer, out Node? prior) && !ReferenceEquals(prior, node)) return null;
                    reads[producer] = node;
                }
                else
                {
                    // Preserve a real constant initialization if one exists. No
                    // initializer is inferred from a generated HIR local default.
                    if (size != 8 || access.Offset != location.Word ||
                        node.In[1] is not { Op: Op.Const, Type: VT.I64, In.Length: 0, Aux: null } ||
                        !ReferenceEquals(node.Block, function.Blocks[0])) return null;
                    if (initializers.TryGetValue(location.Word, out Node? prior) && !ReferenceEquals(prior, node)) return null;
                    initializers[location.Word] = node;
                    foreach (var owner in locations.Where(p => p.Value.Word == location.Word))
                        if (ReferenceEquals(owner.Key.Block, node.Block) &&
                            node.Block!.Nodes.IndexOf(node) >= node.Block.Nodes.IndexOf(owner.Key)) return null;
                }
            }
        }
        // An unknown-address store could otherwise alias the return cell. This
        // narrow family writes only the private frame; object field stores stay out.
        if (nodes.Any(n => n.Op == Op.Store && (n.In.Length != 2 || !addresses.ContainsKey(n.In[0])))) return null;
        var cells = inputs.Select(input => new Cell(input, locations[input.Call].Table,
            locations[input.Call].Result, locations[input.Call].Word, reads.GetValueOrDefault(input.Call))).ToArray();
        if (cells.All(cell => cell.Read == null) || TypedInterfaceIntegerSnapshot.Epoch.Capture(function) is not { } epoch) return null;
        return new(function, epoch, cells);
    }

    private static bool Overlaps(long at, int size, long other, int width) => at < other + width && other < at + size;

    private static bool OriginalCall(Function function, Node call)
    {
        if (call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: { Scope: < 0 } block } ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(call) || call.In.Length != 30 ||
            call.Aux is not CallInfo { Target: 0, Indirect: true, NoReturn: false, Intrinsic: null } info ||
            info.Slots.Count != 30) return false;
        for (int i = 0; i < 30; i++)
        {
            ArgSlot expected = i == 0 ? new(ArgSlotKind.Target, 0) : i < 10 ? new(ArgSlotKind.IntReg, i - 1) :
                i < 26 ? new(ArgSlotKind.FloatReg, (i - 10) / 2 * 4 + (i - 10) % 2) : new(ArgSlotKind.Stack, i - 26);
            if (info.Slots[i] != expected || call.In[i].Dead || call.In[i].Type != (i is >= 10 and < 26 ? VT.I32 : VT.I64)) return false;
        }
        return true;
    }

    private static bool Synthetic(Node call, Node load, Dictionary<Node, List<Node>> uses)
    {
        var info = (CallInfo)call.Aux!;
        return load is { Dead: false, Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } &&
            ReferenceEquals(load.Block, call.Block) && load.Addr == call.Addr &&
            call.Block!.Nodes.IndexOf(load) >= 0 && call.Block.Nodes.IndexOf(load) < call.Block.Nodes.IndexOf(call) &&
            info.SpeculativeStackInputs != null && info.SpeculativeStackInputs.TryGetValue(load, out var origin) &&
            origin.Slot is >= 0 and < 4 && ReferenceEquals(origin.Address, load.In[0]) &&
            ReferenceEquals(call.In[26 + origin.Slot], load) && uses.TryGetValue(load, out List<Node>? users) &&
            users.All(user => ReferenceEquals(user, call)) && call.In.Count(n => ReferenceEquals(n, load)) == 1;
    }

    private static bool PhysicalProjection(Node call, Node projection)
    {
        if (projection is not { Dead: false, Op: Op.Proj, In.Length: 1, Aux: null } ||
            !ReferenceEquals(projection.In[0], call) || !ReferenceEquals(projection.Block, call.Block) ||
            projection.Addr != call.Addr) return false;
        if (projection.Imm is CallResult.IntReturn or CallResult.IntReturn2)
        { if (projection.Type != VT.I64) return false; }
        else if (projection.Imm is not (CallResult.FloatLane0 or CallResult.FloatLane1 or
            CallResult.Float1Lane0 or CallResult.Float1Lane1 or CallResult.Float2Lane0 or CallResult.Float2Lane1 or
            CallResult.Float3Lane0 or CallResult.Float3Lane1) || projection.Type != VT.I32) return false;
        List<Node> nodes = call.Block!.Nodes; int first = nodes.IndexOf(call), last = nodes.IndexOf(projection);
        return first >= 0 && last > first && nodes.Skip(first + 1).Take(last - first - 1)
            .All(n => n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], call));
    }

    private static bool AcyclicGraph(Function function)
    {
        Block entry = function.Blocks[0];
        if (entry.Preds.Count != 0 || function.Blocks.Distinct().Count() != function.Blocks.Count) return false;
        var indegree = new Dictionary<Block, int>();
        foreach (Block block in function.Blocks)
        {
            if (block.Scope >= 0 || block.Phis.Count != 0 || block.Preds.Distinct().Count() != block.Preds.Count ||
                block.Succs.Distinct().Count() != block.Succs.Count ||
                block.Preds.Any(p => !function.Blocks.Contains(p) || !p.Succs.Contains(block)) ||
                block.Succs.Any(s => !function.Blocks.Contains(s) || !s.Preds.Contains(block)) ||
                !ReferenceEquals(block, entry) && block.Preds.Count == 0) return false;
            indegree[block] = block.Preds.Count;
        }
        var queue = new Queue<Block>(); queue.Enqueue(entry); int visited = 0;
        while (queue.TryDequeue(out Block? block))
        {
            visited++;
            foreach (Block successor in block.Succs)
                if (--indegree[successor] == 0) queue.Enqueue(successor);
        }
        return visited == function.Blocks.Count;
    }
}
