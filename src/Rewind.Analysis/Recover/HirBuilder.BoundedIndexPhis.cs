using System.Numerics;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This proves a range of the original SSA counter, including its first visit. It does not
    // replace an index, move a native capture, or remove the original loop/array guards.
    // A constant seed and every incoming next=phi+1 edge must be bounded independently.
    private bool TryBoundedIndexPhi(Node phi, int depth, out IndexRange range)
    {
        range = default;
        if (depth > 12 || phi.Dead || phi.Op != Op.Phi || phi.Type != VT.I64 ||
            phi.Block is not { } header || _cfg == null || !_fn.Blocks.Contains(header) ||
            ReferenceEquals(header, _fn.Entry) || !_cfg.IsReachable(header) ||
            header.Phis.Count(node => ReferenceEquals(node, phi)) != 1 ||
            phi.In.Length is < 2 or > 8 || phi.In.Length != header.Preds.Count ||
            header.Preds.Distinct().Count() != header.Preds.Count ||
            phi.In.Any(input => input.Dead || input.Type != VT.I64)) return false;

        BigInteger upper = BigInteger.Zero;
        bool seeded = false, incremented = false;
        for (int i = 0; i < phi.In.Length; i++)
        {
            Node input = phi.In[i];
            Block predecessor = header.Preds[i];
            if (!_fn.Blocks.Contains(predecessor) || !_cfg.IsReachable(predecessor) ||
                predecessor.Scope != header.Scope ||
                predecessor.Succs.Count(block => ReferenceEquals(block, header)) != 1 ||
                predecessor.Terminator is not { Dead: false } terminator ||
                !ReferenceEquals(terminator.Block, predecessor)) return false;
            if (input.IsConst)
            {
                // The genuine initial edge must enter from outside this loop. A reset on a
                // backedge is deliberately left to a separate proof.
                if (_cfg.Dominates(header, predecessor) || input.Imm < 0 || input.UImm > uint.MaxValue ||
                    !(terminator.Op == Op.Jump && terminator.In.Length == 0 && predecessor.Succs.Count == 1 ||
                      terminator.Op == Op.Branch && terminator.In.Length == 1 &&
                      terminator.In[0].Type == VT.I1 && !terminator.In[0].Dead &&
                      predecessor.Succs.Count == 2 && !ReferenceEquals(predecessor.Succs[0], predecessor.Succs[1])))
                    return false;
                upper = BigInteger.Max(upper, input.UImm);
                seeded = true;
                continue;
            }

            if (!_cfg.Dominates(header, predecessor) || !ReferenceEquals(input.Block, predecessor) ||
                input.Op != Op.Add || input.In.Length != 2 ||
                predecessor.Nodes.Count(node => ReferenceEquals(node, input)) != 1 ||
                predecessor.Nodes.IndexOf(input) >= predecessor.Nodes.Count - 1) return false;
            Node carried = input.In[0], amount = input.In[1];
            if (carried.IsConst) (carried, amount) = (amount, carried);
            if (!ReferenceEquals(carried, phi) || amount.Dead || amount.Type != VT.I64 ||
                !amount.IsConstValue(1)) return false;

            BigInteger incomingHigh = default;
            if (!(terminator.Op == Op.Branch &&
                TryIndexGuardUpperBound(predecessor, input, header, depth, out incomingHigh)))
            {
                // A separate latch condition need not supply the upper bound. Prove that
                // every route to this +1 left the most recent header on its bounded edge.
                // Include the final next value even if that header visit immediately exits.
                if (!TryHeaderIndexRegionBound(header, phi, predecessor, depth, out BigInteger currentHigh))
                    return false;
                incomingHigh = currentHigh + 1;
            }
            upper = BigInteger.Max(upper, incomingHigh);
            incremented = true;
        }

        // By induction every phi value is in this interval. Its +1 is also in the
        // signed 64-bit domain, so the guard cannot be defeated by native wrapping.
        if (!seeded || !incremented || upper + 1 > long.MaxValue) return false;
        range = new(BigInteger.Zero, upper);
        return true;
    }

    private bool TryHeaderIndexRegionBound(Block header, Node phi, Block latch, int depth,
        out BigInteger upper)
    {
        upper = default;
        if (_cfg == null || _fn.TryRegions.Count != 0 || header.Scope != -1 ||
            ReferenceEquals(header, latch)) return false;
        var members = new HashSet<Block>(_fn.Blocks);
        if (members.Count != _fn.Blocks.Count || !IndexGuardRegionBlock(header, members, header.Scope) ||
            header.Terminator?.Op != Op.Branch) return false;

        // This is a complete backwards predecessor closure, stopped only at this
        // header. Dominance alone is insufficient: a path through the header's exit
        // could rejoin the body using a phi value from an earlier guard evaluation.
        const int maxRegionBlocks = 128;
        var region = new HashSet<Block> { latch };
        var pending = new Stack<Block>();
        pending.Push(latch);
        Block? entry = null;
        while (pending.TryPop(out Block? block))
        {
            if (!IndexGuardRegionBlock(block, members, header.Scope) ||
                !_cfg.Dominates(header, block) || block.Preds.Count == 0) return false;
            foreach (Block predecessor in block.Preds)
            {
                if (ReferenceEquals(predecessor, header))
                {
                    if (entry != null && !ReferenceEquals(entry, block)) return false;
                    entry = block;
                }
                else if (region.Add(predecessor))
                {
                    if (region.Count > maxRegionBlocks) return false;
                    pending.Push(predecessor);
                }
            }
        }
        if (entry == null) return false;

        // Check the reverse direction as well. A missing Preds entry must not hide
        // an actual incoming successor edge, including an unlisted phi backedge.
        // Outgoing region edges were checked by IndexGuardRegionBlock. An exit
        // that can return here without the header would itself be in the closure,
        // exposing the second header entry and causing the proof to reject.
        foreach (Block source in _fn.Blocks)
        foreach (Block target in source.Succs)
        {
            if (!ReferenceEquals(target, header) && !region.Contains(target)) continue;
            if (source.Succs.Count(block => ReferenceEquals(block, target)) != 1 ||
                target.Preds.Count(block => ReferenceEquals(block, source)) != 1 ||
                !ReferenceEquals(target, header) && !ReferenceEquals(source, header) && !region.Contains(source))
                return false;
        }
        return TryIndexGuardUpperBound(header, phi, entry, depth, out upper);
    }

    private bool IndexGuardRegionBlock(Block block, HashSet<Block> members, int scope)
    {
        if (!members.Contains(block) || !_cfg.IsReachable(block) || block.Scope != scope ||
            block.Terminator is not { Dead: false } terminator ||
            !ReferenceEquals(terminator.Block, block) ||
            block.Nodes.Count(node => ReferenceEquals(node, terminator)) != 1 ||
            block.Nodes.Any(node => !node.Dead && node.IsTerminator && !ReferenceEquals(node, terminator)) ||
            block.Preds.Distinct().Count() != block.Preds.Count ||
            block.Succs.Distinct().Count() != block.Succs.Count) return false;
        if (terminator.Op == Op.Jump)
        {
            if (terminator.In.Length != 0 || block.Succs.Count != 1) return false;
        }
        else if (terminator.Op == Op.Branch)
        {
            if (terminator.In.Length != 1 || terminator.In[0].Dead ||
                terminator.In[0].Type != VT.I1 || Function.IsTryEntry(terminator.In[0]) ||
                block.Succs.Count != 2) return false;
        }
        else return false;
        return block.Preds.All(predecessor => members.Contains(predecessor) &&
                _cfg.IsReachable(predecessor) && predecessor.Scope == scope &&
                predecessor.Succs.Count(successor => ReferenceEquals(successor, block)) == 1) &&
            block.Succs.All(successor => members.Contains(successor) &&
                _cfg.IsReachable(successor) && successor.Scope == scope &&
                successor.Preds.Count(predecessor => ReferenceEquals(predecessor, block)) == 1);
    }

    private bool TryIndexGuardUpperBound(Block block, Node tested, Block continuation, int depth,
        out BigInteger upper)
    {
        upper = default;
        if (block.Terminator is not { Dead: false, Op: Op.Branch, In.Length: 1 } terminator ||
            !ReferenceEquals(terminator.Block, block) || block.Succs.Count != 2 ||
            ReferenceEquals(block.Succs[0], block.Succs[1]) ||
            block.Succs.Count(successor => ReferenceEquals(successor, continuation)) != 1 ||
            terminator.In[0] is not { Dead: false, Type: VT.I1, In.Length: 2 } comparison ||
            comparison.Op is not (Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU) ||
            !ReferenceEquals(comparison.Block, block) ||
            block.Nodes.Count(node => ReferenceEquals(node, comparison)) != 1 ||
            block.Nodes.IndexOf(comparison) >= block.Nodes.Count - 1 ||
            comparison.In.Any(node => node.Dead || node.Type != VT.I64)) return false;
        bool whenTrue = ReferenceEquals(block.Succs[0], continuation);
        // True: tested <[=] bound. False: !(bound <[=] tested). Both bound the exact
        // tested value from above; neither a lower-bound arm nor a different SSA value suffices.
        int testedOperand = whenTrue ? 0 : 1;
        if (!ReferenceEquals(comparison.In[testedOperand], tested) ||
            !IndexGuardValueAvailable(tested, comparison)) return false;
        Node bound = comparison.In[1 - testedOperand];
        if (!IndexGuardValueAvailable(bound, comparison)) return false;
        bool unsignedComparison = comparison.Op is Op.CmpLtU or Op.CmpLeU;
        IndexRange boundary = NativeIndexRange(bound, unsignedComparison, depth + 1);
        if (boundary.High < 0 || boundary.High > uint.MaxValue) return false;
        upper = boundary.High;
        return true;
    }

    private bool IndexGuardValueAvailable(Node value, Node comparison)
    {
        if (value.Dead) return false;
        if (value.IsConst) return true;
        if (value.Block is not { } block || comparison.Block is not { } use ||
            !_fn.Blocks.Contains(block) || !_cfg.IsReachable(block) || !_cfg.Dominates(block, use))
            return false;
        if (value.Op == Op.Phi)
            return block.Phis.Count(node => ReferenceEquals(node, value)) == 1 &&
                value.In.Length != 0 && value.In.Length == block.Preds.Count &&
                value.In.All(input => !input.Dead && input.Type == value.Type);
        int definition = block.Nodes.IndexOf(value);
        return definition >= 0 && block.Nodes.Count(node => ReferenceEquals(node, value)) == 1 &&
            (!ReferenceEquals(block, use) || definition < block.Nodes.IndexOf(comparison));
    }
}
