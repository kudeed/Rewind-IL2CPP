using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed class FiniteFrameState(Node node, long bias, Dictionary<int, bool> facts)
    {
        public readonly Node Node = node;
        public readonly long Bias = bias;
        public readonly Dictionary<int, bool> Facts = facts;
        public readonly List<int> Dependencies = [];
        public int? Frame;
    }

    // This is a proof about the original address expression, never an emitted
    // pointer, managed index, or replacement store. Every retained terminal is
    // the real SP. In particular null+constant is not a nonalias certificate.
    private bool TryFiniteFrameAddresses(Node address, out HashSet<int> addresses)
    {
        addresses = [];
        if (_ptr != 8 || _cfg == null || _fn.Blocks.Count is 0 or > 4096 || address.Block is not { } originalBlock ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return false;
        int scope = originalBlock.Scope;
        if (scope < -1 || scope >= 0 && (scope & 1) != 0 || _fn.Blocks[0].Preds.Count != 0) return false;
        var blocks = _fn.Blocks.ToHashSet();
        foreach (Block block in _fn.Blocks)
            if (block.Preds.Distinct().Count() != block.Preds.Count ||
                block.Succs.Distinct().Count() != block.Succs.Count ||
                block.Preds.Any(p => !blocks.Contains(p) || !p.Succs.Contains(block)) ||
                block.Succs.Any(s => !blocks.Contains(s) || !s.Preds.Contains(block))) return false;
        var scopes = new HashSet<int>();
        for (int protectedScope = scope; protectedScope >= 0;)
        {
            if ((protectedScope & 1) != 0 || !scopes.Add(protectedScope) || scopes.Count > 16) return false;
            var regions = _fn.TryRegions.Where(r => r.Index == protectedScope / 2).ToArray();
            if (regions.Length != 1 || regions[0].Funclet == 0) return false;
            var handlers = _fn.Blocks.Where(b => b.Start == regions[0].Funclet && b.Scope == protectedScope + 1).ToArray();
            if (handlers.Length != 1) return false;
            // Do not lend a normal incoming-edge fact to execution resumed
            // from a catch/cleanup. Original handler edges remain untouched.
            var pending = new Stack<Block>(); var reached = new HashSet<Block>(); pending.Push(handlers[0]);
            while (pending.Count != 0)
            {
                Block block = pending.Pop();
                if (!reached.Add(block)) continue;
                if (ReferenceEquals(block, originalBlock)) return false;
                foreach (Block successor in block.Succs) pending.Push(successor);
            }
            protectedScope = regions[0].Outer;
            if (protectedScope < -1) return false;
        }

        bool SameValue(Node a, Node b) => ReferenceEquals(a, b) ||
            a.Op == Op.Const && b.Op == Op.Const && a.Type == b.Type && a.Imm == b.Imm;
        bool SamePredicate(Node a, Node b, out bool inverse)
        {
            inverse = false;
            if (ReferenceEquals(a, b)) return true;
            if (a.In.Length != 2 || b.In.Length != 2 || a.Type != VT.I1 || b.Type != VT.I1 ||
                a.In[0].Type is not (VT.I32 or VT.I64) || a.In[0].Type != a.In[1].Type ||
                b.In[0].Type != a.In[0].Type || b.In[1].Type != a.In[0].Type) return false;
            if (a.Op == b.Op && a.Op is Op.CmpLtU or Op.CmpLeU &&
                SameValue(a.In[0], b.In[0]) && SameValue(a.In[1], b.In[1])) return true;
            if ((a.Op == Op.CmpLtU && b.Op == Op.CmpLeU || a.Op == Op.CmpLeU && b.Op == Op.CmpLtU) &&
                SameValue(a.In[0], b.In[1]) && SameValue(a.In[1], b.In[0]))
            { inverse = true; return true; }
            return false;
        }
        var predicates = new List<(Node Condition, Block SelectBlock)>();
        int Predicate(Node condition, Block selectBlock, out bool inverse)
        {
            for (int i = 0; i < predicates.Count; i++)
                if (ReferenceEquals(predicates[i].SelectBlock, selectBlock) &&
                    SamePredicate(predicates[i].Condition, condition, out inverse)) return i;
            inverse = false;
            if (predicates.Count >= 16) return -1;
            predicates.Add((condition, selectBlock)); return predicates.Count - 1;
        }
        // Only an immediate complete diamond can correlate a Select fact
        // with a Phi incoming edge. The Select and Phi must execute in the
        // same block, so loop iterations cannot lend each other old facts.
        bool IncomingContradicts(Node phi, int edge, Dictionary<int, bool> facts)
        {
            Block join = phi.Block!; Block incoming = join.Preds[edge];
            if (join.Scope != scope || incoming.Scope != scope || join.Preds.Count != 2 || incoming.Preds.Count != 1 || incoming.Succs.Count != 1 ||
                !ReferenceEquals(incoming.Succs[0], join)) return false;
            Block guard = incoming.Preds[0];
            if (guard.Scope != scope || guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || guard.Succs.Count != 2 ||
                ReferenceEquals(guard.Succs[0], guard.Succs[1]) ||
                guard.Succs.Any(s => s.Scope != scope || s.Preds.Count != 1 || !ReferenceEquals(s.Preds[0], guard) ||
                    s.Succs.Count != 1 || !ReferenceEquals(s.Succs[0], join)) ||
                !join.Preds.All(guard.Succs.Contains)) return false;
            bool taken = ReferenceEquals(guard.Succs[0], incoming);
            foreach (var (key, value) in facts)
                if (ReferenceEquals(predicates[key].SelectBlock, join) &&
                    SamePredicate(predicates[key].Condition, branch.In[0], out bool inverse) &&
                    value != (inverse ? !taken : taken)) return true;
            return false;
        }

        var states = new List<FiniteFrameState>();
        var indices = new Dictionary<(Node, long, string), int>();
        int State(Node node, long bias, Dictionary<int, bool> facts)
        {
            // A fact is local to this dynamic execution of its Select block.
            // Following a loop Phi through another block loses that fact;
            // re-entering the same static block must not reuse an older
            // iteration's value of a loop-carried SSA comparison.
            if (node.Block != null && facts.Keys.Any(k => !ReferenceEquals(predicates[k].SelectBlock, node.Block)))
                facts = facts.Where(p => ReferenceEquals(predicates[p.Key].SelectBlock, node.Block)).ToDictionary(p => p.Key, p => p.Value);
            string key = string.Join(",", facts.OrderBy(p => p.Key).Select(p => $"{p.Key}:{(p.Value ? 1 : 0)}"));
            if (indices.TryGetValue((node, bias, key), out int held)) return held;
            if (states.Count >= 256 || bias is < int.MinValue or > int.MaxValue || facts.Count > 8) return -1;
            int index = states.Count; indices[(node, bias, key)] = index;
            states.Add(new FiniteFrameState(node, bias, facts)); return index;
        }
        if (State(address, 0, []) != 0) return false;
        for (int index = 0; index < states.Count; index++)
        {
            FiniteFrameState state = states[index]; Node node = state.Node;
            if (node.Dead || node.Type != VT.I64 || node.Block != null &&
                (node.Block.Scope != scope || !blocks.Contains(node.Block) || !_cfg.IsReachable(node.Block))) return false;
            // A global affine wrapper could hide a local Phi/future snapshot
            // from incoming-edge dominance and fact lifetime checks. This
            // proof accepts no blockless address expression except exact SP;
            // original displacement constants are never address states.
            if (node.Block == null && !ReferenceEquals(node, sp)) return false;
            bool Depend(Node input, long bias, Dictionary<int, bool> facts)
            {
                int dependency = State(input, bias, facts);
                if (dependency < 0) return false;
                state.Dependencies.Add(dependency); return true;
            }
            if (ReferenceEquals(node, sp)) { state.Frame = checked((int)state.Bias); continue; }
            if (node.Op is Op.Add or Op.Sub && node.In.Length == 2)
            {
                Node value; long displacement;
                if (node.In[1].Op == Op.Const && node.In[1].Type == VT.I64)
                { value = node.In[0]; displacement = node.In[1].Imm; if (node.Op == Op.Sub) { if (displacement == long.MinValue) return false; displacement = -displacement; } }
                else if (node.Op == Op.Add && node.In[0].Op == Op.Const && node.In[0].Type == VT.I64)
                { value = node.In[1]; displacement = node.In[0].Imm; }
                else return false;
                if (displacement is < int.MinValue or > int.MaxValue ||
                    !Depend(value, state.Bias + displacement, state.Facts)) return false;
                continue;
            }
            if (node.Op == Op.Select && node.In.Length == 3 && node.In[0].Type == VT.I1 && node.Block != null && node.Block.Nodes.Contains(node))
            {
                int predicate = Predicate(node.In[0], node.Block, out bool inverse);
                if (predicate < 0) return false;
                for (int arm = 1; arm <= 2; arm++)
                {
                    bool value = (arm == 1) != inverse;
                    if (state.Facts.TryGetValue(predicate, out bool known) && known != value) continue;
                    var facts = new Dictionary<int, bool>(state.Facts) { [predicate] = value };
                    if (!Depend(node.In[arm], state.Bias, facts)) return false;
                }
                continue;
            }
            if (node.Op == Op.Phi && node.Block is { } phiBlock && phiBlock.Phis.Contains(node) &&
                node.In.Length > 0 && node.In.Length == phiBlock.Preds.Count)
            {
                for (int edge = 0; edge < node.In.Length; edge++)
                {
                    Node incoming = node.In[edge];
                    if (incoming.Block != null && !_cfg.Dominates(incoming.Block, phiBlock.Preds[edge])) return false;
                    if (!IncomingContradicts(node, edge, state.Facts) && !Depend(incoming, state.Bias, state.Facts)) return false;
                }
                if (state.Dependencies.Count == 0) return false;
                continue;
            }
            return false; // Includes null, other constants, calls, loads and unknown pointer origins.
        }
        // Every retained SCC must reach a real SP leaf. A pure Phi cycle is
        // unknown, while a seeded zero-bias cycle denotes a finite exact set.
        var anchored = states.Select(s => s.Frame.HasValue).ToArray();
        bool changed;
        do
        {
            changed = false;
            for (int i = 0; i < states.Count; i++)
                if (!anchored[i] && states[i].Dependencies.Any(d => anchored[d])) { anchored[i] = true; changed = true; }
        } while (changed);
        if (anchored.Any(a => !a)) return false;
        var proven = new HashSet<int>();
        foreach (FiniteFrameState state in states)
            if (state.Frame is int frame) { proven.Add(frame); if (proven.Count > 32) return false; }
        if (proven.Count == 0) return false;
        addresses = proven; return true;
    }

    private bool FiniteFrameDataStoreDisjoint(Node store, long start, long end,
        Func<Node, HashSet<Node>, bool> frameDependent)
    {
        // A newly admitted write is scalar data narrower than a native pointer,
        // never a retained/escaped stack address or unknown block operation.
        if (store.Op != Op.Store || store.In.Length != 2 || start >= end ||
            store.In[1].Type.Bytes() is not (1 or 2 or 4) || frameDependent(store.In[1], [])) return false;
        int bytes = store.In[1].Type.Bytes();
        return TryFiniteFrameAddresses(store.In[0], out HashSet<int> addresses) &&
            addresses.All(at => (long)at + bytes <= start || at >= end);
    }
}
