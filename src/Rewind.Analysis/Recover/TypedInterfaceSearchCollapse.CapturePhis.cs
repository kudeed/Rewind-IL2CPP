using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal sealed partial class TypedInterfaceSearchCollapse
{
    // Only the exact already-bound call may observe these physical capture values. In
    // particular, a wrapper shared with an ABI input or a later block is not disposable.
    // This follows uses, not incoming values: unequal inputs are never guessed or merged.
    private static bool DiscardedCapturePhi(Function function, Block join, Node call,
        HashSet<Node> retainedInputs, Dictionary<Node, List<Node>> uses, Node phi,
        HashSet<Node> removeFromJoin, bool protectedScopeProven)
    {
        // A protected caller supplies the complete CFG and frozen EH-entry proof.
        // The exact-use and prospective-DCE producer contracts below are unchanged.
        if (join.Scope != -1 && (join.Scope < 0 || !protectedScopeProven) ||
            phi is not { Dead: false, Op: Op.Phi, Aux: null, Type: VT.I32 or VT.I64, In.Length: 2 } ||
            !ReferenceEquals(phi.Block, join) || !OwnedOnce(phi, phiList: true) ||
            phi.In.Any(n => n.Dead || n.Type != phi.Type || ReferenceEquals(n, phi) ||
                ReferenceEquals(n.Block, join)) || retainedInputs.Contains(phi) ||
            !uses.TryGetValue(phi, out List<Node>? consumers) || consumers.Count == 0) return false;

        var wrappers = new HashSet<Node>();
        bool captured = false;
        foreach (Node user in consumers.Distinct())
        {
            if (ReferenceEquals(user, call))
            {
                captured = true;
                continue;
            }
            if (phi.Type != VT.I32 ||
                user is not { Dead: false, Op: Op.ZExt, Type: VT.I64, Aux: null, In.Length: 1 } ||
                !ReferenceEquals(user.In[0], phi) || !ReferenceEquals(user.Block, join) ||
                !OwnedOnce(user, phiList: false) || retainedInputs.Contains(user) ||
                join.Nodes.IndexOf(user) >= join.Nodes.IndexOf(call) ||
                !uses.TryGetValue(user, out List<Node>? wrapperUses) || wrapperUses.Count == 0 ||
                wrapperUses.Any(n => !ReferenceEquals(n, call))) return false;
            captured = true;
            wrappers.Add(user);
        }
        if (!captured) return false;
        removeFromJoin.UnionWith(wrappers);
        return true;

        bool OwnedOnce(Node node, bool phiList)
        {
            int count = 0;
            foreach (Block block in function.Blocks)
            {
                foreach (Node member in block.Phis)
                    if (ReferenceEquals(member, node))
                    {
                        if (!phiList || !ReferenceEquals(block, join)) return false;
                        count++;
                    }
                foreach (Node member in block.Nodes)
                    if (ReferenceEquals(member, node))
                    {
                        if (phiList || !ReferenceEquals(block, join)) return false;
                        count++;
                    }
            }
            return count == 1;
        }
    }

    // RetainedSnapshot proves that the first HIR builder did not defer a producer into
    // a discarded capture. It does not keep that producer alive through the following
    // MIR DCE. Model all of Apply before asking which original nodes lose their last
    // root; equal-looking loads or a former HLocal are not evidence of preservation.
    private static bool PreservesCaptureProducers(Function function,
        RetainedInterfaceSearchProof.Match search, Node call, HashSet<Block> region,
        HashSet<Node> removeFromStart, HashSet<Node> removeFromJoin,
        HashSet<Node> discardedPhis, HashSet<Node> syntheticStackLoads, HashSet<Node> retainedPrefixReads,
        Dictionary<Node, Node> replacements, Node[] inputs,
        out Node? witness)
    {
        Node? refused = null;
        var before = new HashSet<Node>();
        var after = new HashSet<Node>();
        if (!Reachable(transformed: false, before) || !Reachable(transformed: true, after))
        {
            witness = refused;
            return false;
        }
        // Keeping a faulting read in the block is not enough: the subsequent DCE
        // must still reach that exact node from a surviving root after the full plan.
        foreach (Node read in retainedPrefixReads)
            if (!after.Contains(read)) { witness = read; return false; }
        foreach (Node node in before)
        {
            if (after.Contains(node) || region.Contains(node.Block!) || removeFromStart.Contains(node)) continue;
            // Only these exact original lifter reads have no native memory effect.
            // Their address ancestors still pass the ordinary last-root proof below.
            if (syntheticStackLoads.Contains(node)) continue;
            if (!DisposableValue(node))
            {
                witness = node;
                return false;
            }
        }
        witness = null;
        return true;

        bool Reachable(bool transformed, HashSet<Node> live)
        {
            var seen = new HashSet<Node>();
            var work = new Stack<Node>();
            foreach (Block block in function.Blocks)
            {
                if (transformed && region.Contains(block)) continue;
                foreach (Node node in block.Nodes)
                    if (!node.Dead && (node.Op is Op.Store or Op.Call || node.IsTerminator) &&
                        (!transformed || !removeFromStart.Contains(node) && !removeFromJoin.Contains(node)))
                        work.Push(node);
            }
            while (work.Count != 0)
            {
                Node node = work.Pop();
                if (!seen.Add(node)) continue;
                if (seen.Count > 100000 || node.Dead) { refused = node; return false; }
                if (transformed)
                {
                    // The new InterfaceEntry has exactly these original dependencies;
                    // its new slot constant cannot keep any old producer alive.
                    if (ReferenceEquals(node, search.Entry))
                    {
                        work.Push(search.Receiver); work.Push(search.Interface);
                        continue;
                    }
                    if (replacements.TryGetValue(node, out Node? replacement))
                    {
                        work.Push(replacement);
                        continue;
                    }
                    if (region.Contains(node.Block!) || removeFromStart.Contains(node) ||
                        removeFromJoin.Contains(node) || discardedPhis.Contains(node))
                    { refused = node; return false; }
                }
                live.Add(node);
                if (transformed && ReferenceEquals(node, search.Start.Terminator)) continue;
                foreach (Node input in transformed && ReferenceEquals(node, call) ? inputs : node.In)
                    work.Push(input);
            }
            return true;
        }

        bool DisposableValue(Node node)
        {
            if (node.Dead || node.Aux != null || node.In.Any(n => n.Dead)) return false;
            if (node.Block is { } block)
            {
                if (!function.Blocks.Contains(block) ||
                    !(node.Op == Op.Phi ? block.Phis.Contains(node) : block.Nodes.Contains(node))) return false;
            }
            else if (node.Op is not (Op.Const or Op.Undef or Op.Param)) return false;

            bool IntegerOperands(int count) => node.Type.IsInt() && node.In.Length == count &&
                node.In.All(n => n.Type == node.Type);
            switch (node.Op)
            {
                case Op.Const:
                case Op.Undef:
                    return node.In.Length == 0 && (node.Type.IsInt() || node.Type.IsFloat());
                case Op.Param:
                    return node.In.Length == 0 && (node.Type.IsInt() || node.Type.IsFloat()) &&
                        (function.Params.Values.Contains(node) || function.StackParams.Values.Contains(node));
                case Op.SlotValue:
                    // SlotValue is already initialized immutable metadata, not a Load.
                    return node.In.Length == 0 && node.Type == VT.I64;
                case Op.Phi:
                    return node.Block is { } owner && node.In.Length > 0 &&
                        node.In.Length == owner.Preds.Count && (node.Type.IsInt() || node.Type.IsFloat()) &&
                        node.In.All(n => n.Type == node.Type);
                case Op.ZExt:
                case Op.SExt:
                case Op.Trunc:
                    return node.In.Length == 1 && node.Type.IsInt() && node.In[0].Type.IsInt() &&
                        (node.Op == Op.Trunc ? node.Type.Bits() < node.In[0].Type.Bits()
                            : node.Type.Bits() > node.In[0].Type.Bits());
                case Op.BitsToF:
                    return node.In.Length == 1 && node.Type.IsFloat() && node.In[0].Type.IsInt() &&
                        node.Type.Bits() == node.In[0].Type.Bits();
                case Op.FToBits:
                    return node.In.Length == 1 && node.Type.IsInt() && node.In[0].Type.IsFloat() &&
                        node.Type.Bits() == node.In[0].Type.Bits();
                case Op.Add:
                case Op.Sub:
                case Op.Mul:
                case Op.And:
                case Op.Or:
                case Op.Xor:
                    return IntegerOperands(2);
                case Op.Neg:
                case Op.Not:
                case Op.Bswap:
                case Op.Popcnt:
                case Op.Lzcnt:
                case Op.Tzcnt:
                    return IntegerOperands(1);
                case Op.Shl:
                case Op.ShrS:
                case Op.ShrU:
                case Op.Rol:
                case Op.Ror:
                    // IrBuilder normalizes the shift count to I8.
                    return node.Type.IsInt() && node.In.Length == 2 &&
                        node.In[0].Type == node.Type && node.In[1].Type == VT.I8;
                case Op.CmpEq:
                case Op.CmpNe:
                case Op.CmpLtS:
                case Op.CmpLeS:
                case Op.CmpLtU:
                case Op.CmpLeU:
                    return node.Type == VT.I1 && node.In.Length == 2 && node.In[0].Type.IsInt() &&
                        node.In[0].Type == node.In[1].Type;
                case Op.Select:
                    return node.In.Length == 3 && node.In[0].Type == VT.I1 &&
                        (node.Type.IsInt() || node.Type.IsFloat()) &&
                        node.In[1].Type == node.Type && node.In[2].Type == node.Type;
                case Op.Concat:
                    return node.Type == VT.I64 && node.In.Length == 2 &&
                        node.In.All(n => n.Type == VT.I32);
                case Op.Proj:
                    // Reading a result does not execute its producer again. The exact
                    // lookup is transferred by the existing whole-search proof; every
                    // other producer must still be the same surviving Call root.
                    return node.In.Length == 1 && node.Type is VT.I32 or VT.I64 &&
                        node.Imm is >= CallResult.IntReturn and <= CallResult.Float3Lane1 &&
                        node.In[0] is { Dead: false, Op: Op.Call } producer &&
                        (ReferenceEquals(producer, search.Lookup) || after.Contains(producer));
                default:
                    // In particular: no real Load, division, FP computation, opaque
                    // idiom or additional effect may lose its last surviving root.
                    return false;
            }
        }
    }
}
