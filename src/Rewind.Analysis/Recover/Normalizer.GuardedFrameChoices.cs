using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A CSEL can keep an unrelated pointer alive around a loop even when every memory use is on
    // the edge that selected a fixed stack address. Refine that use, not the shared select: the
    // other edge may still carry its other value. No reads, writes or definitions move.
    private bool FoldGuardedFrameChoices()
    {
        if (_fn.TryRegions.Count != 0 || _fn.Blocks.Any(b => b.Scope >= 0)) return false;
        var proof = new PhiUseProof(_fn, Resolve);
        bool changed = false;
        foreach (Block block in _fn.Blocks)
        {
            if (!proof.Cfg.IsReachable(block)) continue;
            foreach (Node phi in block.Phis)
            {
                if (phi.Dead || phi.Type != VT.I64 || phi.In.Length != block.Preds.Count) continue;
                for (int i = 0; i < phi.In.Length; i++)
                {
                    Block predecessor = block.Preds[i];
                    if (predecessor.Terminator == null ||
                        !GuardedFrameChoice(phi.In[i], predecessor, predecessor.Nodes.Count - 1,
                            block, proof, out Node address)) continue;
                    phi.In[i] = address;
                    changed = true;
                }
            }
            for (int i = 0; i < block.Nodes.Count; i++)
            {
                Node user = block.Nodes[i];
                if (user.Dead || user.Op is not (Op.Load or Op.Store) || user.In.Length == 0 ||
                    !GuardedFrameChoice(user.In[0], block, i, null, proof, out Node address)) continue;
                user.In[0] = address;
                changed = true;
            }
        }
        return changed;
    }

    private bool GuardedFrameChoice(Node input, Block at, int position, Block? phiSuccessor,
        PhiUseProof proof, out Node address)
    {
        address = null!;
        Node choice = Resolve(input);
        if (choice.Dead || choice.Op != Op.Select || choice.Type != VT.I64 || choice.In.Length != 3 ||
            choice.Aux != null || choice.Block is not { } guard ||
            guard.Terminator is not { Op: Op.Branch, Dead: false } branch || branch.In.Length != 1 ||
            guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1]) ||
            !AvailableBefore(choice, guard, guard.Nodes.Count - 1, proof) ||
            !AvailableBefore(choice, at, position, proof) ||
            !SameFrameChoiceCondition(choice.In[0], branch.In[0], out bool inverse)) return false;

        for (int way = 0; way < 2; way++)
        {
            Block successor = guard.Succs[way];
            // Phi inputs are evaluated on the specified predecessor edge. Otherwise the selected
            // successor must have no entrance that bypasses this branch, and dominate the use.
            bool directEdge = ReferenceEquals(at, guard) && ReferenceEquals(phiSuccessor, successor);
            bool dominates = successor.Preds.Count == 1 && ReferenceEquals(successor.Preds[0], guard) &&
                proof.Cfg.Dominates(guard, at) && proof.Cfg.Dominates(successor, at);
            if (!directEdge && !dominates) continue;
            bool whenTrue = (way == 0) != inverse;
            Node selected = Resolve(choice.In[whenTrue ? 1 : 2]);
            // This is solely an address refinement. Require the already available, fixed negative
            // SP address; neither the unused arm nor an arbitrary integer supplies a storage type.
            if (selected.Type != VT.I64 || !InitializationStackOffset(selected, out _) ||
                !AvailableBefore(selected, at, position, proof)) return false;
            address = selected;
            return true;
        }
        return false;
    }

    private bool SameFrameChoiceCondition(Node left, Node right, out bool inverse)
    {
        left = Resolve(left); right = Resolve(right);
        inverse = false;
        if (ReferenceEquals(left, right)) return left.Type == VT.I1;
        if (left.Type != VT.I1 || right.Type != VT.I1 ||
            left.Op is not (Op.CmpEq or Op.CmpNe) || right.Op is not (Op.CmpEq or Op.CmpNe) ||
            left.In.Length != 2 || right.In.Length != 2 || left.Aux != null || right.Aux != null) return false;
        bool Same(Node a, Node b)
        {
            a = Resolve(a); b = Resolve(b);
            return ReferenceEquals(a, b) || a.IsConst && b.IsConst && a.Type == b.Type && a.UImm == b.UImm;
        }
        if (!(Same(left.In[0], right.In[0]) && Same(left.In[1], right.In[1]) ||
              Same(left.In[0], right.In[1]) && Same(left.In[1], right.In[0]))) return false;
        inverse = left.Op != right.Op;
        return true;
    }
}
