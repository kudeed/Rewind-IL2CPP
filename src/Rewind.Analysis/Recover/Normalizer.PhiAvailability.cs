using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // One snapshot per phase that rewrites values but does not change the CFG or node order.
    // Redirect the use lists with each replacement, including replacements not applied to inputs yet.
    private sealed class PhiUseProof
    {
        public readonly Cfg Cfg;
        public readonly Dictionary<Node, HashSet<Node>> Uses = [];
        public readonly Dictionary<Node, int> Positions = [];

        public PhiUseProof(Function fn, Func<Node, Node> resolve)
        {
            Cfg = new Cfg(fn);
            void Record(Node user, int position)
            {
                if (user.Dead) return;
                Positions[user] = position;
                foreach (Node raw in user.In)
                {
                    Node input = resolve(raw);
                    if (!Uses.TryGetValue(input, out HashSet<Node>? users)) Uses[input] = users = [];
                    users.Add(user);
                }
            }
            foreach (Block block in fn.Blocks)
            {
                foreach (Node phi in block.Phis) Record(phi, -1);
                for (int i = 0; i < block.Nodes.Count; i++) Record(block.Nodes[i], i);
            }
        }

        public void Replaced(Node from, Node to)
        {
            if (!Uses.Remove(from, out HashSet<Node>? users)) return;
            if (!Uses.TryGetValue(to, out HashSet<Node>? target)) Uses[to] = target = [];
            target.UnionWith(users);
        }
    }

    private Lazy<PhiUseProof> PhiProof() => new(() => new PhiUseProof(_fn, Resolve));

    private static bool GlobalPhiValue(Node value) =>
        !value.Dead && value.Block == null && value.In.Length == 0 &&
        value.Op is Op.Const or Op.Param or Op.SlotValue or Op.Undef;

    private static bool AvailableBefore(Node value, Block block, int position, PhiUseProof proof)
    {
        if (GlobalPhiValue(value)) return true;
        if (value.Dead || value.IsTerminator || value.Block is not { } source ||
            !proof.Positions.TryGetValue(value, out int at) ||
            !proof.Cfg.IsReachable(source) || !proof.Cfg.IsReachable(block)) return false;
        return ReferenceEquals(source, block) ? at < position : proof.Cfg.Dominates(source, block);
    }

    private bool CanReplacePhis(HashSet<Node> group, Node value, Lazy<PhiUseProof> lazy)
    {
        if (GlobalPhiValue(value)) return true;
        // A candidate expression may itself depend on a merge in this group. Substitution would create a
        // self-dependent definition even if its only current users are other merges that we intend to remove.
        var seen = new HashSet<Node>();
        var pending = new Stack<Node>();
        pending.Push(value);
        while (pending.Count > 0)
        {
            Node input = Resolve(pending.Pop());
            if (group.Contains(input)) return false;
            if (!seen.Add(input)) continue;
            foreach (Node dependency in input.In) pending.Push(dependency);
        }
        PhiUseProof proof = lazy.Value;
        // The existing cycle walk can also collect upstream, acyclic phis. Only a use inside an actual
        // strongly connected component is exempt: user -> input already exists; prove input -> user.
        var reaches = new Dictionary<Node, HashSet<Node>>();
        bool CycleUse(Node input, Node user)
        {
            if (!group.Contains(user)) return false;
            if (!reaches.TryGetValue(input, out HashSet<Node>? reachable))
            {
                reaches[input] = reachable = [];
                var work = new Stack<Node>();
                work.Push(input);
                while (work.Count > 0)
                {
                    Node next = work.Pop();
                    if (!reachable.Add(next)) continue;
                    foreach (Node raw in next.In)
                    {
                        Node target = Resolve(raw);
                        if (group.Contains(target)) work.Push(target);
                    }
                }
            }
            return reachable.Contains(user);
        }

        var users = new HashSet<Node>();
        foreach (Node phi in group)
            if (proof.Uses.TryGetValue(phi, out HashSet<Node>? uses)) users.UnionWith(uses);
        foreach (Node user in users)
        {
            if (user.Dead) continue;
            if (user.Block is not { } block || !proof.Positions.TryGetValue(user, out int position)) return false;
            if (user.Op == Op.Phi)
            {
                if (user.In.Length != block.Preds.Count) return false;
                for (int i = 0; i < user.In.Length; i++)
                {
                    Node input = Resolve(user.In[i]);
                    if (!group.Contains(input) || CycleUse(input, user)) continue;
                    Block predecessor = block.Preds[i];
                    if (predecessor.Terminator == null ||
                        !AvailableBefore(value, predecessor, predecessor.Nodes.Count - 1, proof)) return false;
                }
            }
            else if (user.In.Any(raw => group.Contains(Resolve(raw))) &&
                     !AvailableBefore(value, block, position, proof)) return false;
        }
        return true;
    }

    private void ReplacePhi(Node phi, Node value, Lazy<PhiUseProof> proof)
    {
        _replace[phi] = value;
        if (proof.IsValueCreated) proof.Value.Replaced(phi, value);
        phi.Dead = true;
    }
}
