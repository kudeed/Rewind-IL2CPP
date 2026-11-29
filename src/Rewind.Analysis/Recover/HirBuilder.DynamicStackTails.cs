using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // The compiler also reserves fixed outgoing arguments below its last runtime-sized local.
    // Treating these as another T would invent a type; leaving them as numeric addresses loses the
    // ordinary stores which supply vector/float arguments. Their private byte flow needs no T layout.
    internal bool PromotePrivateDynamicTail()
    {
        if (_invokerRegions.Count == 0 || _fn.TryRegions.Count != 0 ||
            _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 }) return false;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Nodes.Concat(block.Phis)).Where(node => !node.Dead).ToArray();
        Node[] leaves = _invokerRegions.Keys.Where(candidate => !_invokerRegions.Keys.Any(other =>
            !ReferenceEquals(candidate, other) && other.In.Length == 2 &&
            ReferenceEquals(UnparkedMemoryAddress(other.In[0]), candidate))).ToArray();
        // The allocator proof rejects competing children. Do not join distinct runtime stack chains.
        if (leaves.Length != 1 || leaves[0].Block is not { } allocationBlock) return false;
        Node boundary = leaves[0];
        var reachable = new HashSet<Block>();
        var blocks = new Stack<Block>(allocationBlock.Succs);
        while (blocks.TryPop(out Block? block))
        {
            if (ReferenceEquals(block, allocationBlock)) return false; // allocation must happen once
            if (reachable.Add(block)) foreach (Block next in block.Succs) blocks.Push(next);
        }
        var offsets = new Dictionary<Node, int>();
        foreach (Node node in nodes)
        {
            Node source = UnparkedMemoryAddress(node);
            if (ReferenceEquals(source, boundary)) offsets[node] = 0;
            else if (MetadataAddress(source, out Node? basis, out long offset) &&
                ReferenceEquals(UnparkedMemoryAddress(basis!), boundary))
            {
                if (offset is < -65536 or > 65536) return false;
                offsets[node] = (int)offset;
            }
        }
        offsets[boundary] = 0;
        var protocols = new Dictionary<Node, InvokerProtocol>();
        foreach (Node call in nodes.Where(node => node.Op is Op.Call or Op.TailCall))
            if ((MethodInfoInvoker(call) ?? RuntimeConstrainedInvoker(call)) is { } protocol) protocols[call] = protocol;
        // Synthetic stack-argument loads can contain a parked address. Follow the proven latest
        // complete word before asking about its provenance; an ordinary Load is not itself evidence
        // that the value is independent of this frame.
        var wordSources = PrivateStackWordSources(nodes, offsets);
        var carries = new Dictionary<Node, bool>();
        var originalCarries = new Dictionary<Node, bool>();
        bool HasFrame(Node value) => Frame(value, []);
        bool Frame(Node value, HashSet<Node> active)
        {
            if (carries.TryGetValue(value, out bool held)) return held;
            if (active.Count >= 128 || !active.Add(value)) return true;
            Node source = UnparkedMemoryAddress(value);
            bool found;
            if (!ReferenceEquals(source, value)) found = Frame(source, active);
            else if (wordSources.TryGetValue(value, out Node? stored)) found = Frame(stored, active);
            else if (InvokerCarriesFrame(value, originalCarries, [])) found = true;
            else found = value.Op is not (Op.Load or Op.Param or Op.Const or Op.SlotValue or Op.Proj or Op.Idiom) &&
                value.In.Any(input => Frame(input, active));
            active.Remove(value); carries[value] = found; return found;
        }
        Node Source(Node value)
        {
            var seen = new HashSet<Node>();
            while (seen.Count < 64 && seen.Add(value))
            {
                Node original = UnparkedMemoryAddress(value);
                if (!ReferenceEquals(original, value)) { value = original; continue; }
                if (wordSources.TryGetValue(value, out Node? stored)) { value = stored; continue; }
                break;
            }
            return value;
        }

        // Exclude an alias reconstructed through another, unproved frame arithmetic path. Real fixed
        // frame addresses and the independently proved allocation regions all lie above this tail.
        bool Outside(Node value, HashSet<Node> active, int depth = 0)
        {
            Node original = value;
            if (depth > 32 || !active.Add(original)) return false;
            try
            {
                value = Source(value);
                if (!HasFrame(value)) return true;
                if (InvokerFrame(value, out _)) return true;
                if (InvokerRegionAddress(value, out _, out long displacement)) return displacement >= 0;
                if (value.Op == Op.Phi && value.In.Length > 0)
                {
                    Node[] inputs = value.In.Where(input => !ReferenceEquals(input, value)).ToArray();
                    return inputs.Length > 0 && inputs.All(input => Outside(input, active, depth + 1));
                }
                if (value.Op == Op.Select && value.In.Length == 3)
                    return Outside(value.In[1], active, depth + 1) && Outside(value.In[2], active, depth + 1);
                return false;
            }
            finally { active.Remove(original); }
        }
        bool CallOutside(Node call, int input, Node value, int reach, HashSet<Node> active)
        {
            if (active.Count >= 64 || !active.Add(value)) return false;
            Node original = value;
            try
            {
                value = Source(value);
                if (!HasFrame(value)) return true;
                // A fixed pointer lies above the dynamic tail only for a known forward extent. An
                // unknown callee may reach below it, retain it or reinterpret the entire stack.
                if (InvokerFrame(value, out _)) return reach > 0;
                if (InvokerRegionAddress(value, out _, out long displacement))
                    return displacement == 0 && InvokerDynamicRangeIsDisjoint(call, input, protocols, value);
                if (value.Op == Op.Phi && value.In.Length > 0)
                {
                    Node[] inputs = value.In.Where(part => !ReferenceEquals(part, value)).ToArray();
                    return inputs.Length > 0 && inputs.All(part => CallOutside(call, input, part, reach, active));
                }
                return value.Op == Op.Select && value.In.Length == 3 &&
                    CallOutside(call, input, value.In[1], reach, active) &&
                    CallOutside(call, input, value.In[2], reach, active);
            }
            finally { active.Remove(original); }
        }
        bool Scalar(Node value, HashSet<Node> active)
        {
            if (!active.Add(value) || active.Count > 32) return false;
            try
            {
                if (value.Op == Op.Load && value.In.Length == 1 && offsets.TryGetValue(value.In[0], out int offset) &&
                    offset < 0 && (long)offset + value.Type.Bytes() <= 0)
                    return wordSources.TryGetValue(value, out Node? stored) && Scalar(stored, active);
                if (IndexedFrameScalar(value, 0, 0, value, [], 0)) return true;
                return value.Op is Op.ZExt or Op.SExt or Op.Trunc or Op.BitsToF or Op.FToBits or Op.FExt or Op.FTrunc or
                    Op.SIntToF or Op.UIntToF or Op.FToSInt or Op.FToUInt or Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or
                    Op.Xor or Op.Shl or Op.ShrS or Op.ShrU or Op.Concat or Op.Neg or Op.Not &&
                    value.In.All(input => Scalar(input, active));
            }
            finally { active.Remove(value); }
        }
        var privateWords = new HashSet<Node>();
        var argumentBytes = new Dictionary<Node, int>();
        bool accessed = false;
        foreach (Node node in nodes)
        {
            if (node.Op is Op.Load or Op.Store && node.In.Length > 0)
            {
                if (offsets.TryGetValue(node.In[0], out int offset) && offset < 0)
                {
                    int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    int outgoing = node.Op == Op.Load ? PrivateStackArgumentBytes(node, offsets) : 0;
                    if (width is not (1 or 2 or 4 or 8) || (long)offset + width > 0 ||
                        !(node.Op == Op.Load ? node.Type : node.In[1].Type).IsInt() ||
                        !PlainMemoryPartOperation(node, width) && outgoing == 0 || !ReferenceDefinitionDominates(boundary, node)) return false;
                    if (node.Op == Op.Store && !Scalar(node.In[1], []))
                    {
                        if (width != 8) return false;
                        privateWords.Add(node);
                    }
                    if (outgoing != 0) argumentBytes[node] = outgoing;
                    accessed = true;
                }
                else if (!Outside(node.In[0], [])) return false;
                // A frame pointer exported into ordinary memory could later return through an alias.
                if (node.Op == Op.Store && HasFrame(node.In[1]) && !_spillStores.Contains(node) && !privateWords.Contains(node)) return false;
            }
            if (node.Op is Op.Call or Op.TailCall)
            {
                if (node.Aux is not CallInfo info || info.Slots.Count != node.In.Length) return false;
                for (int input = 0; input < node.In.Length; input++)
                {
                    Node value = node.In[input];
                    if (!HasFrame(value)) continue;
                    int reach = InvokerInputReach(node, input, protocols);
                    if (reach == 0) continue;
                    if (!CallOutside(node, input, value, reach, [])) return false;
                }
            }
        }
        if (!accessed || !PrivateStackWordsRemainWhole(nodes, offsets, privateWords, argumentBytes)) return false;
        foreach (var (address, offset) in offsets)
        {
            if (!_uses.TryGetValue(address, out List<Node>? users)) continue;
            foreach (Node user in users.Where(user => !user.Dead))
            {
                for (int input = 0; input < user.In.Length; input++)
                {
                    if (!ReferenceEquals(user.In[input], address)) continue;
                    if (user.Op is Op.Load or Op.Store && input == 0) continue;
                    if (user.Op is Op.Add or Op.Sub && offsets.ContainsKey(user)) continue;
                    if (offset >= 0 && user.Op is Op.Call or Op.TailCall) continue; // checked actual role above
                    if (offset >= 0 && user.Op == Op.Store && input == 1 && (_spillStores.Contains(user) || privateWords.Contains(user))) continue;
                    // No pointer comparisons, numeric observations, returned addresses, or negative
                    // parked pointers. Such storage has an observer outside this private memory flow.
                    return false;
                }
            }
        }
        bool narrowed = NarrowPrivateStackArguments(argumentBytes);
        bool promoted = StackPromotion.RunPrivateTail(_fn, boundary, offsets);
        return narrowed || promoted;
    }
}
