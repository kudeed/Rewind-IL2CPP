using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // Several inlined operations can reuse the packed ready byte via phis, reloading it only
    // after InitFromCodegen. Translate just the tested bit at its actual matching slow helper.
    private void NormalizeMergedClassMetadataGuards()
    {
        if (program.Model.Image.PointerSize != 8 || _fn.TryRegions.Count != 0) return;
        foreach (Block guard in _fn.Blocks)
        {
            if (guard.Scope != -1 || guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
                guard.Succs.Count != 2 ||
                !MergedClassReadinessTest(branch.In[0], out TypeSig type, out bool nonzero)) continue;
            Block ready = guard.Succs[nonzero ? 0 : 1], slow = guard.Succs[nonzero ? 1 : 0];
            if (ReferenceEquals(ready, slow) || slow.Preds.Count != 1 ||
                !ReferenceEquals(slow.Preds[0], guard) || !MergedClassReadyPath(guard, slow, ready, type)) continue;
            branch.In[0] = _b.Const(VT.I1, nonzero ? 1 : 0);
            _result.GuardsRemoved++;
        }
    }

    private bool MergedClassReadinessTest(Node condition, out TypeSig type, out bool nonzero)
    {
        type = null!; nonzero = false;
        condition = Resolve(condition);
        if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2) return false;
        Node bits;
        if (condition.In[1].IsConstValue(0)) bits = Resolve(condition.In[0]);
        else if (condition.In[0].IsConstValue(0)) bits = Resolve(condition.In[1]);
        else return false;
        nonzero = condition.Op == Op.CmpNe;
        for (int depth = 0; depth < 8 && ReadinessWidth(bits); depth++) bits = Resolve(bits.In[0]);
        if (bits.Op != Op.And || bits.In.Length != 2) return false;
        if (bits.In[1].IsConstValue(1)) bits = Resolve(bits.In[0]);
        else if (bits.In[0].IsConstValue(1)) bits = Resolve(bits.In[1]);
        else return false;

        var seen = new HashSet<Node>();
        var grounded = new HashSet<Node>();
        var users = new Dictionary<Node, List<Node>>();
        var pending = new Stack<Node>();
        pending.Push(bits);
        bool merged = false;
        TypeSig? common = null;
        while (pending.TryPop(out Node? node))
        {
            node = Resolve(node);
            if (!seen.Add(node)) continue;
            if (seen.Count > 512 || node.Dead || !node.Type.IsInt() || node.Type.Bits() < 8) return false;
            Node[] inputs;
            if (node.Op == Op.Phi)
            {
                if (node.Block is not { } block || !block.Phis.Contains(node) || node.In.Length == 0 ||
                    node.In.Length != block.Preds.Count || !_fn.Blocks.Contains(block) ||
                    node.In.Any(n => n.Type != node.Type)) return false;
                merged = true;
                inputs = node.In;
            }
            else if (ReadinessWidth(node)) inputs = node.In;
            else if (node.Op == Op.Select && node.In.Length == 3 && node.In[0].Type == VT.I1 &&
                     node.In[1].Type == node.Type && node.In[2].Type == node.Type &&
                     node.Block is { } at && at.Nodes.Contains(node) && _fn.Blocks.Contains(at))
                inputs = [node.In[1], node.In[2]];
            else
            {
                if (node.Op != Op.Load || node.Type is not (VT.I8 or VT.I16) || node.In.Length != 1 ||
                    !OrdinaryTableRead(node) || Resolve(node.In[0]) is not { Op: Op.Add, In.Length: 2 } address ||
                    !InvariantInteger(address.In[1], out ulong offset) || offset != (ulong)program.Klass.Bitflags ||
                    !MergedReadyClass(address.In[0], out TypeSig named) ||
                    common != null && common.Key != named.Key) return false;
                common ??= named;
                grounded.Add(node);
                continue;
            }
            foreach (Node raw in inputs)
            {
                Node input = Resolve(raw);
                if (!users.TryGetValue(input, out List<Node>? uses)) users[input] = uses = [];
                uses.Add(node);
                pending.Push(input);
            }
        }
        if (!merged || common == null || !EveryReadinessNodeGrounded(seen, grounded, users)) return false;
        type = common;
        return true;
    }

    private static bool ReadinessWidth(Node node) =>
        node.Op is Op.ZExt or Op.SExt or Op.Trunc && node.In.Length == 1 &&
        node.Type.IsInt() && node.In[0].Type.IsInt() && node.Type.Bits() >= 8 && node.In[0].Type.Bits() >= 8 &&
        (node.Op == Op.Trunc ? node.Type.Bits() <= node.In[0].Type.Bits() : node.Type.Bits() >= node.In[0].Type.Bits());

    private static bool EveryReadinessNodeGrounded(HashSet<Node> seen, HashSet<Node> grounded,
        Dictionary<Node, List<Node>> users)
    {
        var pending = new Queue<Node>(grounded);
        while (pending.TryDequeue(out Node? node))
            if (users.TryGetValue(node, out List<Node>? uses))
                foreach (Node user in uses)
                    if (grounded.Add(user)) pending.Enqueue(user);
        return grounded.Count == seen.Count;
    }

    private bool MergedReadyClass(Node value, out TypeSig type)
    {
        type = null!;
        TypeSig? common = null;
        var seen = new HashSet<Node>();
        var grounded = new HashSet<Node>();
        var users = new Dictionary<Node, List<Node>>();
        var pending = new Stack<Node>();
        pending.Push(value);
        while (pending.TryPop(out Node? node))
        {
            node = Resolve(node);
            if (!seen.Add(node)) continue;
            if (seen.Count > 512 || node.Dead || node.Type != VT.I64) return false;
            Node[] inputs;
            if (node.Op == Op.Phi)
            {
                if (node.Block is not { } block || !block.Phis.Contains(node) || node.In.Length == 0 ||
                    node.In.Length != block.Preds.Count || !_fn.Blocks.Contains(block)) return false;
                inputs = node.In;
            }
            else if (node.Op == Op.Select && node.In.Length == 3 && node.In[0].Type == VT.I1 &&
                     node.Block is { } at && at.Nodes.Contains(node) && _fn.Blocks.Contains(at))
                inputs = [node.In[1], node.In[2]];
            else
            {
                if (MetadataClassType(node, 0, []) is not { } named || !LoadedMetadataType(named, 0) ||
                    common != null && common.Key != named.Key) return false;
                common ??= named;
                grounded.Add(node);
                continue;
            }
            foreach (Node raw in inputs)
            {
                Node input = Resolve(raw);
                if (!users.TryGetValue(input, out List<Node>? uses)) users[input] = uses = [];
                uses.Add(node);
                pending.Push(input);
            }
        }
        if (common == null || !EveryReadinessNodeGrounded(seen, grounded, users)) return false;
        type = common;
        return true;
    }

    private bool MergedClassReadyPath(Block guard, Block slow, Block ready, TypeSig type)
    {
        if (ready.Scope != guard.Scope) return false;
        bool initialized = false;
        var seen = new HashSet<Block>();
        Block? last = null;
        for (Block block = slow; !ReferenceEquals(block, ready); block = block.Succs[0])
        {
            if (seen.Count == 8 || !seen.Add(block) || block.Scope != guard.Scope || block.Preds.Count != 1 ||
                block.Terminator is not { Op: Op.Jump } || block.Succs.Count != 1) return false;
            last = block;
            foreach (Node node in block.Nodes)
            {
                if (node.Dead || node.IsTerminator || !node.IsEffect) continue;
                if (node.Op == Op.Load && node.In.Length == 1)
                {
                    if (InvariantInteger(node, out _) || MetadataPointerSlot(node, out ulong slot) && IsMetadataSlot(slot) ||
                        InitializedPrivateStackRead(node, guard)) continue;
                    // Select the fast edge with its own values. A slow-only ordinary reload is not
                    // forwarded or equated to an earlier read, and no store/call may be skipped here.
                    if (!initialized || !OrdinaryTableRead(node)) return false;
                    continue;
                }
                if (initialized || !ExactMetadataInitializer(node) || IntArg(node, 0) is not { } argument ||
                    !MergedReadyClass(argument, out TypeSig actual) || actual.Key != type.Key) return false;
                initialized = true;
            }
        }
        return initialized && last != null && ready.Preds.Count == 2 &&
            ready.Preds.Count(b => ReferenceEquals(b, guard)) == 1 && ready.Preds.Count(b => ReferenceEquals(b, last)) == 1 &&
            ready.Phis.All(phi => phi.Op == Op.Phi && phi.In.Length == 2 && phi.In.All(input => input.Type == phi.Type));
    }
}
