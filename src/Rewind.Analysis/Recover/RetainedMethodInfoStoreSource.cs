using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A selected word is not pure merely because it also reaches a native metadata
/// slot. It may remain an input-source terminal only when its original field
/// Store independently retains the exact read/compare/select graph. Neither the
/// source, Store, exception edge nor evaluation order is changed by this proof.
/// </summary>
internal sealed class RetainedMethodInfoStoreSource
{
    private const int NodeLimit = 4096, EdgeLimit = 16384, UseLimit = 256;
    private readonly Function _function;
    private readonly Node _call;
    private readonly int _input;
    private readonly Func<bool>[] _checks;
    private readonly NativeImage _image;
    private readonly ulong _start;
    private readonly byte[] _bytes;
    private readonly Dictionary<Node, Use[]> _uses;
    internal Node Source { get; }

    private readonly record struct Use(Node User, int Input);

    private sealed class Graph
    {
        internal readonly Function Function;
        internal readonly HashSet<Block> Blocks;
        internal readonly Dictionary<Node, int> Positions = [];
        internal readonly Dictionary<Node, List<Use>> Uses = [];
        private Graph(Function function) { Function = function; Blocks = [.. function.Blocks]; }

        internal static Graph? Create(Function function)
        {
            if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
                function.Blocks.Count is 0 or > 512) return null;
            var graph = new Graph(function);
            if (graph.Blocks.Count != function.Blocks.Count) return null;
            int nodes = 0, edges = 0;
            foreach (Block block in function.Blocks)
                foreach ((Node node, int position) in block.Phis.Select(n => (n, -1))
                    .Concat(block.Nodes.Select((n, i) => (n, i))))
                {
                    if (node.Dead) continue;
                    if (++nodes > NodeLimit || !ReferenceEquals(node.Block, block) ||
                        (position < 0) != (node.Op == Op.Phi) ||
                        !graph.Positions.TryAdd(node, position)) return null;
                    for (int i = 0; i < node.In.Length; i++)
                    {
                        if (++edges > EdgeLimit) return null;
                        if (!graph.Uses.TryGetValue(node.In[i], out List<Use>? uses))
                            graph.Uses[node.In[i]] = uses = [];
                        uses.Add(new(node, i));
                    }
                }
            return graph;
        }

        internal bool Member(Node node)
        {
            if (node.Dead) return false;
            if (node.Block != null) return Blocks.Contains(node.Block) && Positions.ContainsKey(node);
            return node.In.Length == 0 && node.Aux == null &&
                (node.Op is Op.Const or Op.Undef || node is { Op: Op.SlotValue, Type: VT.I64, Imm: > 0 } ||
                 node.Op == Op.Param && node.Imm is >= 0 and <= int.MaxValue &&
                 Function.Params.TryGetValue((int)node.Imm, out Node? parameter) && ReferenceEquals(parameter, node));
        }

        internal bool Phi(Node node) => Member(node) && node is
            { Op: Op.Phi, Type: VT.I64, Aux: null, Block: { } block, In.Length: > 0 } &&
            Positions[node] == -1 && node.In.Length == block.Preds.Count &&
            node.In.All(n => n.Type == VT.I64) && block.Preds.Distinct().Count() == block.Preds.Count &&
            block.Preds.All(p => Blocks.Contains(p) && p.Succs.Contains(block));
    }

    private RetainedMethodInfoStoreSource(Function function, Node call, int input, Node source,
        NativeImage image, ulong start, byte[] bytes, Func<bool>[] checks, Dictionary<Node, Use[]> uses)
    {
        _function = function; _call = call; _input = input; Source = source;
        _image = image; _start = start; _bytes = bytes; _checks = checks; _uses = uses;
    }

    internal static RetainedMethodInfoStoreSource? Capture(NativeImage image, Function function,
        Node call, int input, Node receiver, Node source)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || Graph.Create(function) is not { } graph ||
            !graph.Member(call) || input < 0 || input >= call.In.Length || !graph.Member(receiver) ||
            !graph.Member(source) || source is not
                { Op: Op.Select, Type: VT.I64, Aux: null, In.Length: 3, Block: { } block } ||
            graph.Positions[source] < 0 || !Atom(graph, source.In[1]) || !Atom(graph, source.In[2])) return null;

        Node condition = source.In[0];
        if (!Local(graph, condition, block) || condition.Type != VT.I1 ||
            condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2 ||
            condition.In[1] is not { Op: Op.Const, Type: VT.I32, Imm: 0, In.Length: 0, Aux: null } zero ||
            !graph.Member(zero)) return null;
        Node widened = condition.In[0];
        if (!Local(graph, widened, block) || widened is not
                { Op: Op.ZExt, Type: VT.I32, In.Length: 1 } ||
            widened.In[0] is not { Op: Op.Load, Type: VT.I8, In.Length: 1, Addr: > 0 } flag ||
            !Local(graph, flag, block) ||
            !FieldAddress(graph, flag.In[0], block, out Node owner, out long flagOffset) ||
            owner is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Addr: > 0 } ||
            !Local(graph, owner, block) ||
            !FieldAddress(graph, owner.In[0], block, out Node ownerReceiver, out long ownerOffset) ||
            !ReferenceEquals(ownerReceiver, receiver)) return null;

        var observed = new HashSet<Node>();
        var pending = new Stack<Node>(); pending.Push(source);
        Node? store = null; bool captured = false;
        while (pending.Count != 0)
        {
            Node value = pending.Pop(); if (!observed.Add(value)) continue;
            if (observed.Count > UseLimit || !graph.Member(value) ||
                !graph.Uses.TryGetValue(value, out List<Use>? uses) || uses.Count == 0) return null;
            foreach (Use use in uses)
            {
                if (ReferenceEquals(use.User, call))
                {
                    if (use.Input != input) return null;
                    captured = true; continue;
                }
                if (graph.Phi(use.User)) { pending.Push(use.User); continue; }
                if (!ReferenceEquals(value, source) || use.Input != 1 || store != null ||
                    use.User is not { Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2, Addr: > 0 } candidate ||
                    !Local(graph, candidate, block) || !ReferenceEquals(candidate.In[1], source)) return null;
                store = candidate;
            }
        }
        if (!captured || store == null ||
            !FieldAddress(graph, store.In[0], block, out Node destination, out long storeOffset) ||
            destination is not { Op: Op.Param, Type: VT.I64, Imm: >= 0 and <= 7, Block: null } ||
            !graph.Member(destination) || storeOffset < 16 || (storeOffset & 7) != 0) return null;

        Node ownerAddress = owner.In[0], flagAddress = flag.In[0], storeAddress = store.In[0];
        if (!(graph.Positions[ownerAddress] < graph.Positions[owner] &&
              graph.Positions[owner] < graph.Positions[flagAddress] &&
              graph.Positions[flagAddress] < graph.Positions[flag] &&
              graph.Positions[flag] < graph.Positions[widened] &&
              graph.Positions[widened] < graph.Positions[condition] &&
              graph.Positions[condition] < graph.Positions[source] &&
              graph.Positions[source] < graph.Positions[store] &&
              graph.Positions[storeAddress] < graph.Positions[store]) ||
            owner.Addr >= flag.Addr || flag.Addr >= store.Addr) return null;
        var pinned = new HashSet<Node> { receiver, source, source.In[1], source.In[2], condition, zero,
            widened, flag, flagAddress, flagAddress.In[1], owner, ownerAddress, ownerAddress.In[1],
            store, storeAddress, storeAddress.In[1], destination };
        // The current receiver remains a real ABI input. All newly admitted loads
        // are consumed by the same retained Store before any call/other effect.
        for (int i = graph.Positions[ownerAddress]; i <= graph.Positions[store]; i++)
            if (!block.Nodes[i].Dead && !pinned.Contains(block.Nodes[i])) return null;
        if (pinned.Any(n => !graph.Member(n))) return null;

        // Pin the actual original read/store interval, including removed native
        // null-check branches and metadata loads which produced the selected word.
        ulong start = owner.Addr, end = store.Addr + 4;
        if (end <= start || end - start > 256 || start < block.Start || end > block.End ||
            image.SectionAt(start) is not { IsExecutable: true } section || end > section.End ||
            !image.TrySpan(start, checked((int)(end - start)), out var code) ||
            !LoadAt(image, owner.Addr, ownerOffset, false, out uint ownerWord) ||
            !LoadAt(image, flag.Addr, flagOffset, true, out uint flagWord) ||
            ((flagWord >> 5) & 31) != (ownerWord & 31) ||
            !StoreAt(image, store.Addr, storeOffset)) return null;
        byte[] bytes = code.ToArray();
        foreach (Node n in observed) pinned.Add(n);
        var checks = pinned.Select(n => Freeze(n, graph)).ToList();
        foreach (Block b in pinned.Where(n => n.Block != null).Select(n => n.Block!).Distinct())
            checks.Add(Freeze(b));
        return new(function, call, input, source, image, start, bytes, [.. checks],
            observed.ToDictionary(n => n, n => graph.Uses[n].ToArray()));
    }

    internal bool Unchanged()
    {
        if (!_checks.All(check => check()) || _call.Dead || _input >= _call.In.Length ||
            !_image.TrySpan(_start, _bytes.Length, out var bytes) || !bytes.SequenceEqual(_bytes) ||
            Graph.Create(_function) is not { } graph) return false;
        return _uses.All(row => graph.Uses.TryGetValue(row.Key, out List<Use>? uses) && uses.SequenceEqual(row.Value));
    }

    private static bool Atom(Graph graph, Node n) => graph.Member(n) && n is
        { Type: VT.I64, Aux: null, In.Length: 0, Block: null } &&
        (n.Op is Op.Const or Op.Param || n.Op == Op.SlotValue && n.Imm > 0);

    private static bool Local(Graph graph, Node n, Block block) => graph.Member(n) && n.Aux == null &&
        ReferenceEquals(n.Block, block) && graph.Positions[n] >= 0;

    private static bool FieldAddress(Graph graph, Node node, Block block, out Node receiver, out long offset)
    {
        receiver = null!; offset = 0;
        if (!Local(graph, node, block) || node is not { Op: Op.Add, Type: VT.I64, In.Length: 2 } ||
            node.In[0].Type != VT.I64 || !graph.Member(node.In[0]) ||
            node.In[1] is not { Op: Op.Const, Type: VT.I64, Imm: >= 0 and <= 4096, Aux: null, In.Length: 0 } constant ||
            !graph.Member(constant)) return false;
        receiver = node.In[0]; offset = constant.Imm; return true;
    }

    private static bool LoadAt(NativeImage image, ulong address, long offset, bool flag, out uint word)
    {
        word = image.U32(address);
        uint op = flag ? 0x39400000u : 0xf9400000u;
        return (word & 0xffc00000u) == op && ((word >> 5) & 31) != 31 && (word & 31) != 31 &&
            ((word >> 10) & 4095) * (flag ? 1L : 8L) == offset;
    }

    private static bool StoreAt(NativeImage image, ulong address, long offset)
    {
        uint word = image.U32(address);
        if (((word >> 5) & 31) == 31 || (word & 31) == 31) return false;
        if ((word & 0xffc00000u) == 0xf9000000u) return ((word >> 10) & 4095) * 8L == offset;
        // Original writeback field Store: STR Xt,[Xn,#simm9]!.
        return (word & 0xffe00c00u) == 0xf8000c00u && ((long)(word >> 12) << 55 >> 55) == offset;
    }

    private static Func<bool> Freeze(Node node, Graph graph)
    {
        Op op = node.Op; VT type = node.Type; long immediate = node.Imm; object? aux = node.Aux;
        ulong address = node.Addr; Block? block = node.Block;
        Node[] array = node.In, values = [.. node.In]; int at = block == null ? -1 : graph.Positions[node];
        return () => !node.Dead && node.Op == op && node.Type == type && node.Imm == immediate &&
            ReferenceEquals(node.Aux, aux) && node.Addr == address && ReferenceEquals(node.Block, block) &&
            ReferenceEquals(node.In, array) && node.In.SequenceEqual(values) &&
            (block == null || op == Op.Phi ? block == null || block.Phis.Contains(node) :
                at >= 0 && at < block.Nodes.Count && ReferenceEquals(block.Nodes[at], node));
    }

    private static Func<bool> Freeze(Block block)
    {
        ulong start = block.Start, end = block.End; int scope = block.Scope;
        Block[] preds = [.. block.Preds], succs = [.. block.Succs];
        Node[] phis = [.. block.Phis], nodes = [.. block.Nodes];
        return () => block.Start == start && block.End == end && block.Scope == scope &&
            block.Preds.SequenceEqual(preds) && block.Succs.SequenceEqual(succs) &&
            block.Phis.SequenceEqual(phis) && block.Nodes.SequenceEqual(nodes);
    }
}
