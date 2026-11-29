using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Runtime;

internal static partial class StrictNativeAliases
{
    private static bool ValidGraph(Function fn, bool allowUndefined)
    {
        if (!ReferenceEquals(fn.Regs, RegisterModel.Arm64) || fn.Blocks.Count is < 1 or > MaxBlocks ||
            fn.Problems.Count != 0 || fn.TryRegions.Count != 0 || fn.NativeExceptionFlow != null ||
            fn.Blocks.Distinct().Count() != fn.Blocks.Count || fn.Entry.Preds.Count != 0) return false;
        var blocks = fn.Blocks.ToHashSet();
        var owner = new Dictionary<Node, (Block Block, int Order)>();
        var degree = fn.Blocks.ToDictionary(b => b, b => b.Preds.Count);
        foreach (Block block in fn.Blocks)
        {
            Node[] nodes = block.Nodes.Where(n => !n.Dead).ToArray();
            if (block.Scope != -1 || nodes.Length == 0 || !nodes[^1].IsTerminator ||
                nodes.Take(nodes.Length - 1).Any(n => n.IsTerminator) ||
                block.Preds.Distinct().Count() != block.Preds.Count || block.Succs.Distinct().Count() != block.Succs.Count ||
                block.Preds.Any(p => !blocks.Contains(p) || p.Succs.Count(s => ReferenceEquals(s, block)) != 1) ||
                block.Succs.Any(s => !blocks.Contains(s) || s.Preds.Count(p => ReferenceEquals(p, block)) != 1))
                return false;
            Node term = nodes[^1];
            if (term.Op == Op.Return ? block.Succs.Count != 0 :
                term.Op == Op.Jump ? block.Succs.Count != 1 || term.In.Length != 0 :
                term.Op == Op.Branch ? block.Succs.Count != 2 || term.In.Length != 1 || term.In[0].Type != VT.I1 : true)
                return false;
            foreach (Node phi in block.Phis.Where(n => !n.Dead))
                if (phi.Op != Op.Phi || !ReferenceEquals(phi.Block, block) || phi.In.Length != block.Preds.Count ||
                    phi.In.Length == 0 || phi.In.Any(n => n.Type != phi.Type) || !owner.TryAdd(phi, (block, -1)))
                    return false;
            for (int i = 0; i < nodes.Length; i++)
                if (!ReferenceEquals(nodes[i].Block, block) || nodes[i].Op == Op.Phi ||
                    !owner.TryAdd(nodes[i], (block, i))) return false;
        }
        var queue = new Queue<Block>();
        queue.Enqueue(fn.Entry);
        int visited = 0;
        while (queue.Count != 0)
        {
            Block block = queue.Dequeue();
            visited++;
            foreach (Block next in block.Succs) if (--degree[next] == 0) queue.Enqueue(next);
        }
        if (visited != fn.Blocks.Count || owner.Count > MaxNodes) return false;
        var parameters = new HashSet<Node>();
        foreach (var (variable, node) in fn.Params)
            if (!parameters.Add(node) || node.Op != Op.Param || node.Imm != variable ||
                node.In.Length != 0 || node.Block != null || node.Aux != null ||
                node.Type != (variable >= A64Lifter.VarV ? VT.I32 : VT.I64)) return false;
        foreach (var (offset, node) in fn.StackParams)
            if (!parameters.Add(node) || node.Op != Op.Param || node.Imm != Function.StackParamBase + offset ||
                node.In.Length != 0 || node.Block != null || node.Aux != null) return false;

        var all = new HashSet<Node>();
        var open = new HashSet<Node>();
        bool Visit(Node n, int depth)
        {
            if (depth > 256 || n.Dead || !Enum.IsDefined(n.Op) || !Enum.IsDefined(n.Type) ||
                n.Op is Op.Idiom or Op.FlagCond or Op.SlotValue || (!allowUndefined && n.Op == Op.Undef)) return false;
            if (all.Contains(n)) return true;
            if (!open.Add(n) || all.Count + open.Count > MaxNodes) return false;
            if (n.Aux != null && (n.Op != Op.Call || n.Aux is not CallInfo)) return false;
            if (n.Op == Op.Call && n.Aux is not CallInfo) return false;
            if (n.Aux is CallInfo ci && (ci.Slots.Distinct().Count() != ci.Slots.Count ||
                ci.Intrinsic == null && ci.Slots.Count != n.In.Length ||
                ci.Slots.Any(s => !Enum.IsDefined(s.Kind)))) return false;
            if (n.Op == Op.Param && !parameters.Contains(n)) return false;
            if (n.Op == Op.Const && (n.In.Length != 0 || n.Aux != null || n.Type.Bytes() == 0)) return false;
            // Every computation and observation must have a real owner/order. Only immutable leaves and
            // recorded physical parameters may live outside a block (raw Undef is rejected after slicing).
            if (n.Block != null && !owner.ContainsKey(n) ||
                n.Block == null && n.Op is not (Op.Const or Op.Param or Op.Undef)) return false;
            foreach (Node input in n.In) if (!Visit(input, depth + 1)) return false;
            open.Remove(n); all.Add(n);
            return true;
        }
        foreach (Node n in owner.Keys) if (!Visit(n, 0)) return false;
        var cfg = new Cfg(fn);
        foreach (var (node, at) in owner)
        {
            for (int i = 0; i < node.In.Length; i++)
            {
                Node value = node.In[i];
                Block use = node.Op == Op.Phi ? at.Block.Preds[i] : at.Block;
                var leaves = new Stack<Node>();
                var seen = new HashSet<Node>();
                leaves.Push(value);
                while (leaves.Count != 0)
                {
                    Node leaf = leaves.Pop();
                    if (!seen.Add(leaf)) continue;
                    if (owner.TryGetValue(leaf, out var definition))
                    {
                        if (!cfg.Dominates(definition.Block, use) ||
                            node.Op != Op.Phi && ReferenceEquals(definition.Block, use) && definition.Order >= at.Order)
                            return false;
                    }
                    else foreach (Node input in leaf.In) leaves.Push(input);
                }
            }
        }
        return true;
    }

    private static int FrameAt(IReadOnlyList<FrameObject> frame, int offset, int bytes)
    {
        if (bytes <= 0) return -1;
        int found = -1;
        for (int i = 0; i < frame.Count; i++)
            if (offset >= frame[i].Offset && (long)offset + bytes <= (long)frame[i].Offset + frame[i].Size)
            {
                if (found >= 0) return -1;
                found = i;
            }
        return found;
    }

    private static bool FrameIsPrivateAndInitialized(ProgramAnalysis program, Function fn,
        List<FrameObject> frame, out string why)
    {
        why = "frame is observable, overlapping, uninitialized or outside its proof";
        if (frame.Count > 4 || frame.Any(f => f.Offset >= 0 || f.Size is < 1 or > 256 || f.Offset + f.Size > 0)) return false;
        for (int i = 0; i < frame.Count; i++)
            for (int j = 0; j < i; j++)
                if (frame[i].Offset < frame[j].Offset + frame[j].Size &&
                    frame[j].Offset < frame[i].Offset + frame[i].Size) return false;
        var end = new Dictionary<Block, bool[][]>();
        var touched = new HashSet<int>();
        Node? sp = fn.Params.GetValueOrDefault(A64Lifter.VarSp);
        foreach (Block block in new Cfg(fn).ReversePostOrder)
        {
            bool[][] initialized = frame.Select(f => new bool[f.Size]).ToArray();
            if (block.Preds.Count != 0)
            {
                if (block.Preds.Any(p => !end.ContainsKey(p))) return false;
                for (int i = 0; i < frame.Count; i++)
                    for (int j = 0; j < frame[i].Size; j++)
                        initialized[i][j] = block.Preds.All(p => end[p][i][j]);
            }
            foreach (Node phi in block.Phis.Where(n => !n.Dead))
                if (phi.In.Any(n => ReferenceEquals(n, sp) || StackAddress(fn, n, out _))) return false;
            foreach (Node node in block.Nodes.Where(n => !n.Dead))
            {
                for (int input = 0; input < node.In.Length; input++)
                {
                    Node value = node.In[input];
                    if (ReferenceEquals(value, sp))
                    {
                        if (input != 0 || !StackAddress(fn, node, out int address) || FrameAt(frame, address, 1) < 0)
                            return false;
                        continue;
                    }
                    if (!StackAddress(fn, value, out int offset)) continue;
                    int size;
                    bool read, write;
                    if (node.Op == Op.Load && input == 0)
                    {
                        size = node.Type.Bytes(); read = true; write = false;
                    }
                    else if (node.Op == Op.Store && input == 0)
                    {
                        size = node.In[1].Type.Bytes(); read = false; write = true;
                    }
                    else if ((size = ModfExtent(program, node, input)) > 0)
                    {
                        read = false; write = true; // This exact helper writes its scalar output and cannot retain the address.
                    }
                    else return false; // No address comparison, numeric use, phi, returned pointer or unknown call.
                    int index = FrameAt(frame, offset, size);
                    if (index < 0) return false;
                    touched.Add(index);
                    for (int k = offset - frame[index].Offset; k < offset - frame[index].Offset + size; k++)
                    {
                        if (read && !initialized[index][k]) return false;
                        if (write) initialized[index][k] = true;
                    }
                }
            }
            end[block] = initialized;
        }
        if (touched.Count != frame.Count) return false;
        why = "";
        return true;
    }

    internal static bool SameGraph(Function left, Function right,
        IReadOnlyList<FrameObject> leftFrame, IReadOnlyList<FrameObject> rightFrame, out string why) =>
        SameGraphCore(left, right, leftFrame, rightFrame, out _, out why);

    private static ProofOutcome GraphOutcome(Function left, Function right,
        IReadOnlyList<FrameObject> leftFrame, IReadOnlyList<FrameObject> rightFrame, out string why)
    {
        bool same = SameGraphCore(left, right, leftFrame, rightFrame, out bool complete, out why);
        return !complete ? ProofOutcome.Unknown : same ? ProofOutcome.Match : ProofOutcome.DefinitiveMismatch;
    }

    private static bool SameGraphCore(Function left, Function right,
        IReadOnlyList<FrameObject> leftFrame, IReadOnlyList<FrameObject> rightFrame, out bool comparisonComplete, out string why)
    {
        comparisonComplete = false;
        why = "graph validation or its resource budget is incomplete";
        if (!ValidGraph(left, allowUndefined: false) || !ValidGraph(right, allowUndefined: false)) return false;
        comparisonComplete = true;
        why = "typed graph, physical input, ordered effect or predecessor mapping differs";
        if (leftFrame.Count != rightFrame.Count) return false;
        var blocks = new Dictionary<Block, Block>();
        var reverseBlocks = new Dictionary<Block, Block>();
        var work = new Queue<(Block A, Block B)>();
        work.Enqueue((left.Entry, right.Entry));
        while (work.Count != 0)
        {
            var (a, b) = work.Dequeue();
            if (blocks.TryGetValue(a, out Block? found))
            {
                if (!ReferenceEquals(found, b)) return false;
                continue;
            }
            if (!reverseBlocks.TryAdd(b, a) || a.Scope != b.Scope || a.Succs.Count != b.Succs.Count ||
                a.Preds.Count != b.Preds.Count) return false;
            blocks.Add(a, b);
            for (int i = 0; i < a.Succs.Count; i++) work.Enqueue((a.Succs[i], b.Succs[i]));
        }
        if (blocks.Count != left.Blocks.Count || blocks.Count != right.Blocks.Count) return false;
        var paired = new Dictionary<Node, Node>();
        var inverse = new Dictionary<Node, Node>();
        foreach (var (a, b) in blocks)
        {
            Node[] ap = a.Phis.Where(n => !n.Dead).ToArray(), bp = b.Phis.Where(n => !n.Dead).ToArray();
            Node[] an = a.Nodes.Where(n => !n.Dead).ToArray(), bn = b.Nodes.Where(n => !n.Dead).ToArray();
            if (ap.Length != bp.Length || an.Length != bn.Length) return false;
            foreach (var (x, y) in ap.Zip(bp).Concat(an.Zip(bn)))
                if (!paired.TryAdd(x, y) || !inverse.TryAdd(y, x)) return false;
        }
        var leftParameters = left.Params.ToDictionary(p => p.Value, p => p.Key);
        var rightParameters = right.Params.ToDictionary(p => p.Value, p => p.Key);
        var frameMap = new Dictionary<int, int>();
        var reverseFrame = new Dictionary<int, int>();
        var checkedPairs = new HashSet<(Node, Node)>();
        bool incomplete = false;
        bool Equal(Node a, Node b, int depth)
        {
            if (depth > 256) { incomplete = true; return false; }
            if (a.Op != b.Op || a.Type != b.Type || a.Imm != b.Imm ||
                a.In.Length != b.In.Length || a.Dead || b.Dead) return false;
            if (paired.TryGetValue(a, out Node? mapped) && !ReferenceEquals(mapped, b) ||
                inverse.TryGetValue(b, out Node? back) && !ReferenceEquals(back, a)) return false;
            if (!checkedPairs.Add((a, b))) return true;
            if (a.Aux is CallInfo ac)
            {
                if (b.Aux is not CallInfo bc || ac.Target != bc.Target || ac.Indirect != bc.Indirect ||
                    ac.Intrinsic != bc.Intrinsic || ac.NoReturn != bc.NoReturn || !ac.Slots.SequenceEqual(bc.Slots))
                    return false;
            }
            else if (a.Aux != null || b.Aux != null) return false;
            if (a.Op == Op.Param)
                return leftParameters.TryGetValue(a, out int av) && rightParameters.TryGetValue(b, out int bv) && av == bv;
            bool la = StackAddress(left, a, out int lo), ra = StackAddress(right, b, out int ro);
            if (la || ra)
            {
                if (!la || !ra) return false;
                int li = FrameAt(leftFrame, lo, 1), ri = FrameAt(rightFrame, ro, 1);
                if (li < 0 || ri < 0 || leftFrame[li].Size != rightFrame[ri].Size ||
                    lo - leftFrame[li].Offset != ro - rightFrame[ri].Offset ||
                    frameMap.TryGetValue(li, out int current) && current != ri ||
                    reverseFrame.TryGetValue(ri, out int previous) && previous != li) return false;
                frameMap[li] = ri; reverseFrame[ri] = li;
                return true;
            }
            if (a.Op == Op.Phi)
            {
                Block ab = a.Block!, bb = b.Block!;
                for (int i = 0; i < ab.Preds.Count; i++)
                {
                    int index = bb.Preds.IndexOf(blocks[ab.Preds[i]]);
                    if (index < 0 || !Equal(a.In[i], b.In[index], depth + 1)) return false;
                }
                return true;
            }
            for (int i = 0; i < a.In.Length; i++) if (!Equal(a.In[i], b.In[i], depth + 1)) return false;
            return true;
        }
        foreach (var (a, b) in paired)
            if (!Equal(a, b, 0))
            {
                if (incomplete)
                {
                    comparisonComplete = false;
                    why = "typed graph comparison depth budget exhausted; unknown";
                }
                return false;
            }
        if (frameMap.Count != leftFrame.Count) return false;
        why = "";
        return true;
    }
}
