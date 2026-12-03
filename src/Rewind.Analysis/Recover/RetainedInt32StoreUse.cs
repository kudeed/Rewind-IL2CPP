using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A native I32 load/float bit result can lose a non-argument FP capture only when
/// an independent, original private-frame Store still retains the exact value and
/// every dependency. This is a retention proof, not a floating-point purity rule:
/// no source, arithmetic, load, store, or ordering edge is rewritten here.
/// </summary>
internal sealed class RetainedInt32StoreUse
{
    private const int FunctionNodeLimit = 4096, FunctionEdgeLimit = 16384;
    private const int CaptureGraphLimit = 4096, SourceLimit = 64, UseGraphLimit = 256, WitnessNodeLimit = 512;
    private readonly Function _function;
    private readonly Node _call;
    private readonly NodeState[] _nodes;
    private readonly BlockState[] _blocks;
    private readonly (Node Value, Use[] Uses)[] _uses;
    internal Node Source { get; }

    private readonly record struct Use(Node User, int Input);

    private sealed class Graph
    {
        internal readonly Function Function;
        internal readonly Dictionary<Node, int> Positions = [];
        internal readonly Dictionary<Node, List<Use>> Uses = [];
        internal readonly HashSet<Block> Blocks;
        private Graph(Function function) { Function = function; Blocks = [.. function.Blocks]; }

        internal static Graph? Create(Function function)
        {
            if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
                function.TryRegions.Count != 0 || function.Blocks.Count is 0 or > 256) return null;
            var graph = new Graph(function);
            if (graph.Blocks.Count != function.Blocks.Count) return null;
            int nodes = 0, edges = 0;
            foreach (Block block in function.Blocks)
            {
                foreach ((Node node, int at) in block.Phis.Select(n => (n, -1))
                    .Concat(block.Nodes.Select((n, i) => (n, i))))
                {
                    if (node.Dead) continue;
                    if (++nodes > FunctionNodeLimit || !ReferenceEquals(node.Block, block) ||
                        (at < 0) != (node.Op == Op.Phi) ||
                        !graph.Positions.TryAdd(node, at)) return null;
                    for (int i = 0; i < node.In.Length; i++)
                    {
                        if (++edges > FunctionEdgeLimit) return null;
                        if (!graph.Uses.TryGetValue(node.In[i], out List<Use>? uses))
                            graph.Uses[node.In[i]] = uses = [];
                        uses.Add(new(node, i));
                    }
                }
            }
            return graph;
        }

        internal bool Member(Node node)
        {
            if (node.Dead) return false;
            if (node.Block == null)
            {
                if (node.In.Length != 0 || node.Aux != null) return false;
                // Normalizer.SlotValue interns initialized metadata as a blockless
                // I64 leaf. It remains an exact, frozen dependency of the kept load;
                // this witness does not resolve or reinterpret its metadata meaning.
                return node.Op is Op.Const or Op.Undef ||
                    node is { Op: Op.SlotValue, Type: VT.I64, Imm: > 0 } ||
                    node.Op == Op.Param && node.Imm is >= 0 and <= int.MaxValue &&
                    Function.Params.TryGetValue((int)node.Imm, out Node? parameter) &&
                    ReferenceEquals(parameter, node);
            }
            return Blocks.Contains(node.Block) && node.Block.Scope == -1 && Positions.ContainsKey(node);
        }

        internal bool Phi(Node node) => Member(node) && node is
            { Op: Op.Phi, Type: VT.I32, Aux: null, Block: { } block, In.Length: > 0 } &&
            Positions[node] == -1 && node.In.Length == block.Preds.Count &&
            node.In.All(n => !n.Dead && n.Type == VT.I32) &&
            block.Preds.Distinct().Count() == block.Preds.Count &&
            block.Preds.All(p => Blocks.Contains(p) && p.Succs.Contains(block));
    }

    private sealed class NodeState
    {
        private readonly Node _node;
        private readonly Op _op;
        private readonly VT _type;
        private readonly long _imm;
        private readonly object? _aux;
        private readonly Block? _block;
        private readonly ulong _address;
        private readonly Node[] _array, _inputs;
        private readonly int _position;
        internal NodeState(Node node, Graph graph)
        {
            _node = node; _op = node.Op; _type = node.Type; _imm = node.Imm;
            _aux = node.Aux; _block = node.Block; _address = node.Addr;
            _array = node.In; _inputs = [.. node.In];
            _position = node.Block == null ? -2 : graph.Positions[node];
        }
        internal bool Unchanged(Graph graph) => graph.Member(_node) &&
            _node.Op == _op && _node.Type == _type && _node.Imm == _imm &&
            ReferenceEquals(_node.Aux, _aux) && ReferenceEquals(_node.Block, _block) &&
            _node.Addr == _address && ReferenceEquals(_node.In, _array) &&
            _node.In.SequenceEqual(_inputs) &&
            (_block == null ? _position == -2 : graph.Positions[_node] == _position);
    }

    private sealed class BlockState
    {
        private readonly Block _block;
        private readonly ulong _start, _end;
        private readonly List<Block> _preds, _succs;
        private readonly Block[] _predValues, _succValues;
        private readonly List<Node> _phis, _nodes;
        private readonly Node[] _phiValues, _nodeValues;
        internal BlockState(Block block)
        {
            _block = block; _start = block.Start; _end = block.End;
            _preds = block.Preds; _succs = block.Succs;
            _predValues = [.. block.Preds]; _succValues = [.. block.Succs];
            _phis = block.Phis; _nodes = block.Nodes;
            _phiValues = [.. block.Phis]; _nodeValues = [.. block.Nodes];
        }
        internal bool Unchanged(Graph graph) => graph.Blocks.Contains(_block) &&
            _block.Scope == -1 && _block.Start == _start && _block.End == _end &&
            ReferenceEquals(_block.Preds, _preds) && ReferenceEquals(_block.Succs, _succs) &&
            _block.Preds.SequenceEqual(_predValues) && _block.Succs.SequenceEqual(_succValues) &&
            ReferenceEquals(_block.Phis, _phis) && ReferenceEquals(_block.Nodes, _nodes) &&
            _block.Phis.SequenceEqual(_phiValues) && _block.Nodes.SequenceEqual(_nodeValues);
    }

    private RetainedInt32StoreUse(Function function, Node call, Node source, Graph graph,
        HashSet<Node> pinned, HashSet<Node> observed)
    {
        _function = function; _call = call; Source = source;
        _nodes = pinned.Select(n => new NodeState(n, graph)).ToArray();
        _blocks = pinned.Where(n => n.Block != null).Select(n => n.Block!).Distinct()
            .Select(b => new BlockState(b)).ToArray();
        _uses = observed.Select(n => (n, graph.Uses[n].ToArray())).ToArray();
    }

    internal static RetainedInt32StoreUse[] Capture(Function function, Node call)
    {
        // The enclosing successful-invocation witness owns the full snapshot/ABI check.
        if (call.In.Length < 26) return [];
        var sources = new HashSet<Node>();
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>(call.In.Skip(10).Take(16));
        while (pending.Count != 0)
        {
            Node node = pending.Pop();
            if (!seen.Add(node)) continue;
            if (seen.Count > CaptureGraphLimit) return [];
            if (node is { Dead: false, Type: VT.I32, Aux: null })
            {
                if (node.Op is Op.Load or Op.FToBits) sources.Add(node);
                else if (node.Op == Op.Phi)
                    foreach (Node input in node.In) pending.Push(input);
            }
        }
        if (sources.Count is 0 or > SourceLimit || Graph.Create(function) is not { } graph) return [];
        return sources.Select(n => TryCapture(function, call, n, graph))
            .Where(p => p != null).Cast<RetainedInt32StoreUse>().ToArray();
    }

    internal static HashSet<Node> Retained(Function function, Node call, RetainedInt32StoreUse[] proofs)
    {
        if (proofs.Length == 0 || Graph.Create(function) is not { } graph) return [];
        return proofs.Where(p => ReferenceEquals(p._function, function) && ReferenceEquals(p._call, call) &&
                p._nodes.All(n => n.Unchanged(graph)) && p._blocks.All(b => b.Unchanged(graph)) &&
                p._uses.All(row => graph.Uses.TryGetValue(row.Value, out List<Use>? uses) &&
                    uses.SequenceEqual(row.Uses)))
            .Select(p => p.Source).ToHashSet();
    }

    private static RetainedInt32StoreUse? TryCapture(Function function, Node call, Node source, Graph graph)
    {
        if (!graph.Member(source) || source is not
                { Type: VT.I32, Aux: null, Addr: > 0, In.Length: 1, Block: { } block } ||
            graph.Positions[source] < 0 ||
            !(source.Op == Op.Load && source.In[0].Type == VT.I64 ||
                source.Op == Op.FToBits && source.In[0].Type == VT.F32) ||
            !graph.Member(source.In[0])) return null;
        var observed = new HashSet<Node>();
        var pending = new Stack<Node>();
        var stores = new HashSet<Node>();
        var kept = new HashSet<Node>();
        var previous = new Dictionary<Node, HashSet<Node>>();
        bool capture = false;
        pending.Push(source);
        while (pending.Count != 0)
        {
            Node value = pending.Pop();
            if (!observed.Add(value)) continue;
            if (observed.Count > UseGraphLimit || !graph.Member(value) ||
                !graph.Uses.TryGetValue(value, out List<Use>? uses) || uses.Count == 0) return null;
            foreach (Use use in uses)
            {
                Node user = use.User;
                if (ReferenceEquals(user, call))
                {
                    if (value.Type != VT.I32 || call.Aux is not CallInfo info ||
                        info.Slots.Count != call.In.Length || use.Input is < 10 or >= 26 ||
                        info.Slots[use.Input].Kind != ArgSlotKind.FloatReg) return null;
                    capture = true;
                    continue;
                }
                if (graph.Phi(user) && value.Type == VT.I32)
                {
                    pending.Push(user);
                    continue;
                }
                // Snapshot phi cycles may lead only to other snapshot phis/the exact
                // proved call. They cannot supply a Store or another real argument.
                if (value.Op == Op.Phi) return null;
                if (Store(graph, source, value, user, use.Input))
                {
                    stores.Add(user); kept.Add(value);
                    continue;
                }
                if (!Derivative(graph, source, value, user)) return null;
                if (!previous.TryGetValue(user, out HashSet<Node>? inputs)) previous[user] = inputs = [];
                inputs.Add(value);
                pending.Push(user);
            }
        }
        if (!capture || stores.Count == 0) return null;
        // Each non-phi member, including both comparison and selected-value paths,
        // must independently reach a real Store without passing through the call.
        pending = new Stack<Node>(kept);
        while (pending.Count != 0)
        {
            Node node = pending.Pop();
            if (!previous.TryGetValue(node, out HashSet<Node>? inputs)) continue;
            foreach (Node input in inputs) if (kept.Add(input)) pending.Push(input);
        }
        if (observed.Any(n => n.Op != Op.Phi && !kept.Contains(n))) return null;

        var pinned = new HashSet<Node>(observed);
        foreach (Node store in stores) pinned.Add(store);
        int lastStore = stores.Max(s => graph.Positions[s]);
        // Native ordering is frozen, including intervening loads/stores. No call or
        // control transfer may intervene between this source and its retaining store.
        for (int i = graph.Positions[source]; i <= lastStore; i++)
        {
            Node node = block.Nodes[i];
            if (node.Dead || node.Op == Op.Call || node.IsTerminator) return null;
            pinned.Add(node);
        }
        pending = new Stack<Node>(pinned.Where(n => n.Op != Op.Phi));
        var dependencies = new HashSet<Node>();
        while (pending.Count != 0)
        {
            Node node = pending.Pop();
            if (!dependencies.Add(node)) continue;
            if (!graph.Member(node) || pinned.Count > WitnessNodeLimit) return null;
            pinned.Add(node);
            // A producer call is already a DCE root. Keep its original node, but do
            // not recursively traverse an unrelated call's entire argument graph.
            if (node.Op is Op.Call or Op.Phi) continue;
            foreach (Node input in node.In) pending.Push(input);
        }
        if (pinned.Count > WitnessNodeLimit) return null;
        return new(function, call, source, graph, pinned, observed);
    }

    private static bool Store(Graph graph, Node source, Node value, Node store, int input) =>
        input == 1 && value.Type == VT.I32 && store is
            { Op: Op.Store, Type: VT.None, Aux: null, Addr: > 0, In.Length: 2 } &&
        graph.Member(store) && ReferenceEquals(store.Block, source.Block) &&
        store.Addr > source.Addr && store.Addr >= value.Addr &&
        graph.Positions[store] > graph.Positions[value] &&
        ReferenceEquals(store.In[1], value) && PrivateFrameAddress(graph, store.In[0], store);

    private static bool PrivateFrameAddress(Graph graph, Node address, Node store)
    {
        if (!graph.Member(address) || address is not
                { Op: Op.Add, Type: VT.I64, Aux: null, In.Length: 2 } ||
            !ReferenceEquals(address.Block, store.Block) ||
            graph.Positions[address] >= graph.Positions[store] ||
            !graph.Function.Params.TryGetValue(31, out Node? stack) ||
            stack is not { Op: Op.Param, Type: VT.I64, Imm: 31, Block: null } ||
            !graph.Member(stack)) return false;
        Node offset;
        if (ReferenceEquals(address.In[0], stack)) offset = address.In[1];
        else if (ReferenceEquals(address.In[1], stack)) offset = address.In[0];
        else return false;
        return graph.Member(offset) && offset is
            { Op: Op.Const, Type: VT.I64, Aux: null, In.Length: 0, Imm: >= -4096 and <= -4 } &&
            (offset.Imm & 3) == 0;
    }

    private static bool Derivative(Graph graph, Node source, Node value, Node user)
    {
        if (!graph.Member(user) || user.Aux != null || user.Addr < value.Addr ||
            !ReferenceEquals(user.Block, source.Block) || graph.Positions[user] <= graph.Positions[value] ||
            user.In.Any(n => !graph.Member(n))) return false;
        return user.Op switch
        {
            Op.BitsToF => user.Type == VT.F32 && user.In.Length == 1 && user.In[0].Type == VT.I32,
            Op.FToBits => user.Type == VT.I32 && user.In.Length == 1 && user.In[0].Type == VT.F32,
            Op.FCmpEq or Op.FCmpLt or Op.FCmpLe or Op.FCmpUnord =>
                user.Type == VT.I1 && user.In.Length == 2 && user.In.All(n => n.Type == VT.F32),
            Op.Select => user.Type == VT.F32 && user.In.Length == 3 &&
                user.In[0].Type == VT.I1 && user.In[1].Type == VT.F32 && user.In[2].Type == VT.F32,
            _ => false,
        };
    }
}
