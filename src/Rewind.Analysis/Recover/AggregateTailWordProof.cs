using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A native register merge whose high half has no observable consumer. This is a
/// use proof, not permission to reinterpret a reference as an integer. The original
/// MIR, its memory operations, calls and control flow are never changed.
/// </summary>
internal static class AggregateTailWordProof
{
    internal sealed record Evidence(Node Word, Node HighMask, Node Low,
        IReadOnlyList<Node> CapturedSources, IReadOnlyList<Node> TailCalls);

    internal static Evidence? Prove(Function function, Node word, Func<Node, int, bool> tailArgument)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            function.Blocks.Count is 0 or > 4096 || !Shape(word, out Node mask, out Node low) ||
            mask.In[0].Op is not (Op.Param or Op.Phi)) return null;

        var members = new HashSet<Node>(function.Params.Values);
        var uses = new Dictionary<Node, List<(Node User, int Input)>>();
        foreach (Block block in function.Blocks)
        foreach (Node node in block.Phis.Concat(block.Nodes))
        {
            if (node.Dead) continue;
            if (!ReferenceEquals(node.Block, block) || !members.Add(node) || members.Count > 32768) return null;
            for (int input = 0; input < node.In.Length; input++)
            {
                if (!uses.TryGetValue(node.In[input], out var found)) uses[node.In[input]] = found = [];
                found.Add((node, input));
            }
        }
        if (!members.Contains(word) || !members.Contains(mask) || !members.Contains(low) ||
            !ReferenceEquals(word.Block, mask.Block) || word.Block is not { } owner ||
            owner.Nodes.IndexOf(mask) < 0 || owner.Nodes.IndexOf(word) <= owner.Nodes.IndexOf(mask) ||
            !uses.TryGetValue(mask, out var maskUses) || maskUses.Count != 1 ||
            !ReferenceEquals(maskUses[0].User, word)) return null;

        // Its own low half must be consumed directly by a required value argument
        // in this block. Reaching a call only through a later high-mask merge does
        // not keep this word's low producer (and its possible fault) alive.
        if (!uses.TryGetValue(word, out var directUses) ||
            !directUses.Any(use => ReferenceEquals(use.User.Block, owner) &&
                owner.Nodes.IndexOf(use.User) > owner.Nodes.IndexOf(word) &&
                use.User.Op == Op.Call && tailArgument(use.User, use.Input))) return null;

        // Propagate only a possible change to bits 32..63. Every use is checked,
        // including every input of a phi and every slot of a call. A cycle is not a
        // proof by itself: each visited vertex must reach a proved terminal below.
        var pending = new Queue<Node>(); pending.Enqueue(word);
        var visited = new HashSet<Node>();
        var predecessors = new Dictionary<Node, HashSet<Node>>();
        var terminals = new HashSet<Node>();
        var calls = new HashSet<Node>();
        while (pending.TryDequeue(out Node? current))
        {
            if (!visited.Add(current)) continue;
            if (visited.Count > 4096 || !members.Contains(current) ||
                current is not { Dead: false, Type: VT.I64 } ||
                !uses.TryGetValue(current, out var consumers) || consumers.Count == 0) return null;
            foreach (var (user, input) in consumers)
            {
                if (user is { Op: Op.Trunc, Type: VT.I32, Aux: null, In.Length: 1 } && input == 0)
                {
                    terminals.Add(current);
                    continue;
                }
                if (user.Op == Op.Call && tailArgument(user, input))
                {
                    terminals.Add(current); calls.Add(user);
                    continue;
                }
                bool flows =
                    user is { Op: Op.Phi, Type: VT.I64, Aux: null, Block: { } join } &&
                        join.Phis.Contains(user) && join.Preds.Count > 0 &&
                        join.Preds.Distinct().Count() == join.Preds.Count &&
                        user.In.Length == join.Preds.Count ||
                    user is { Op: Op.And, Type: VT.I64, Aux: null, In.Length: 2 } && input == 0 &&
                        HighMask(user) ||
                    user is { Op: Op.Or, Type: VT.I64, Aux: null, In.Length: 2 } &&
                        user.In[1 - input] is { Op: Op.ZExt, Type: VT.I64, Aux: null, In.Length: 1,
                            In: [{ Type: VT.I32, Dead: false }] };
                if (!flows || !members.Contains(user)) return null;
                if (!predecessors.TryGetValue(user, out var parents)) predecessors[user] = parents = [];
                parents.Add(current);
                pending.Enqueue(user);
            }
        }
        if (calls.Count == 0) return null;
        var reachesTerminal = new HashSet<Node>(terminals);
        var backwards = new Queue<Node>(terminals);
        while (backwards.TryDequeue(out Node? child))
            if (predecessors.TryGetValue(child, out var parents))
                foreach (Node parent in parents)
                    if (reachesTerminal.Add(parent)) backwards.Enqueue(parent);
        if (visited.Any(node => !reachesTerminal.Contains(node))) return null;

        // An old register value can have come from an effectful producer. Collect
        // every such producer, including inputs of phi cycles. The builder must
        // prove its already retained snapshot has an independent real HIR use.
        var sources = new HashSet<Node>();
        var sourceSeen = new HashSet<Node>();
        var sourceWork = new Stack<Node>(); sourceWork.Push(mask.In[0]);
        while (sourceWork.TryPop(out Node? node))
        {
            if (!sourceSeen.Add(node)) continue;
            if (sourceSeen.Count > 4096 || node.Dead) return null;
            if (node is { Op: Op.Const, In.Length: 0 } && node.Type.IsInt()) continue;
            if (node is { Op: Op.Param, In.Length: 0 } && function.Params.Values.Contains(node)) continue;
            if (!members.Contains(node)) return null;
            if (node.Op is Op.Load or Op.Proj)
            {
                sources.Add(node);
                continue;
            }
            if (node.Op == Op.Phi)
            {
                if (node.Block is not { } block || !block.Phis.Contains(node) ||
                    block.Preds.Count == 0 || block.Preds.Distinct().Count() != block.Preds.Count ||
                    block.Preds.Count != node.In.Length) return null;
                foreach (Node input in node.In) sourceWork.Push(input);
                continue;
            }
            if (Shape(node, out Node oldMask, out Node oldLow))
            {
                sourceWork.Push(oldMask.In[0]);
                // A historical merge's low half does not supply these high bits,
                // but discarding that merge must not discard its load/call effects.
                // Only this word's own loop edge is exempt: its low half has the
                // direct, same-block required call proved above.
                if (!ReferenceEquals(node, word)) sourceWork.Push(oldLow);
                continue;
            }
            if (node.IsEffect || node.Aux != null || !node.Type.IsInt()) return null;
            if (node.Op is Op.And or Op.Or or Op.Xor or Op.Add or Op.Sub &&
                node.In.Length == 2 && node.In.All(input => input.Type.IsInt()))
            {
                foreach (Node input in node.In) sourceWork.Push(input);
                continue;
            }
            if (node.Op is Op.ZExt or Op.SExt or Op.Trunc && node.In.Length == 1 &&
                node.In[0].Type.IsInt())
            {
                sourceWork.Push(node.In[0]);
                continue;
            }
            return null;
        }
        return new(word, mask, low, sources.ToArray(), calls.ToArray());
    }

    internal static bool Shape(Node word, out Node mask, out Node low)
    {
        mask = low = null!;
        if (word is not { Op: Op.Or, Type: VT.I64, Dead: false, Aux: null, Addr: > 0, In.Length: 2 })
            return false;
        foreach (int side in new[] { 0, 1 })
        {
            Node candidate = word.In[side], other = word.In[1 - side];
            if (!HighMask(candidate) || candidate.Addr == 0 ||
                other is not { Op: Op.ZExt, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
                other.In[0] is not { Type: VT.I32, Dead: false }) continue;
            mask = candidate; low = other.In[0];
            return true;
        }
        return false;
    }

    private static bool HighMask(Node node) =>
        node is { Op: Op.And, Type: VT.I64, Dead: false, Aux: null, In.Length: 2 } &&
        node.In[0] is { Type: VT.I64, Dead: false } &&
        node.In[1] is { Op: Op.Const, Type: VT.I64, Dead: false, In.Length: 0,
            UImm: 0xFFFFFFFF00000000UL };
}
