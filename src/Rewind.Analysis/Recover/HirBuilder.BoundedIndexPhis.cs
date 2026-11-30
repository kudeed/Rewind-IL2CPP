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

            BigInteger incomingHigh;
            if (terminator.Op == Op.Branch)
            {
                if (!TryIndexGuardUpperBound(predecessor, input, header, depth, out incomingHigh))
                    return false;
            }
            else if (terminator.Op == Op.Jump && terminator.In.Length == 0 &&
                predecessor.Succs.Count == 1 && !ReferenceEquals(predecessor, header) &&
                predecessor.Preds.Count == 1 && ReferenceEquals(predecessor.Preds[0], header))
            {
                // A single body block can instead be entered only by the header's upper-bound
                // guard of this exact phi. Include the increment arriving at the final header,
                // even though that visit may take the exit edge. No use-site-only bound is used.
                if (!TryIndexGuardUpperBound(header, phi, predecessor, depth, out BigInteger currentHigh))
                    return false;
                incomingHigh = currentHigh + 1;
            }
            else return false;
            upper = BigInteger.Max(upper, incomingHigh);
            incremented = true;
        }

        // By induction every phi value is in this interval. Its +1 is also in the
        // signed 64-bit domain, so the guard cannot be defeated by native wrapping.
        if (!seeded || !incremented || upper + 1 > long.MaxValue) return false;
        range = new(BigInteger.Zero, upper);
        return true;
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
