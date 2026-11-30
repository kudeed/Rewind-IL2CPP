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
                terminator.Op != Op.Branch || terminator.In.Length != 1 ||
                predecessor.Succs.Count != 2 || ReferenceEquals(predecessor.Succs[0], predecessor.Succs[1]) ||
                terminator.In[0] is not { Dead: false, Type: VT.I1, In.Length: 2 } comparison ||
                comparison.Op is not (Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU) ||
                !ReferenceEquals(comparison.Block, predecessor) ||
                predecessor.Nodes.Count(node => ReferenceEquals(node, comparison)) != 1 ||
                comparison.In.Any(node => node.Dead || node.Type != VT.I64)) return false;
            Node carried = input.In[0], amount = input.In[1];
            if (carried.IsConst) (carried, amount) = (amount, carried);
            if (!ReferenceEquals(carried, phi) || amount.Dead || amount.Type != VT.I64 ||
                !amount.IsConstValue(1)) return false;

            int nextPosition = predecessor.Nodes.IndexOf(input);
            int comparisonPosition = predecessor.Nodes.IndexOf(comparison);
            if (nextPosition >= comparisonPosition || comparisonPosition >= predecessor.Nodes.Count - 1)
                return false;
            bool whenTrue = ReferenceEquals(predecessor.Succs[0], header);
            // True: next <[=] bound. False: !(bound <[=] next). Both bound this
            // exact incoming value from above; the opposite arms do not.
            int nextOperand = whenTrue ? 0 : 1;
            if (!ReferenceEquals(comparison.In[nextOperand], input)) return false;
            Node bound = comparison.In[1 - nextOperand];
            if (!IndexGuardValueAvailable(bound, comparison)) return false;
            bool unsignedComparison = comparison.Op is Op.CmpLtU or Op.CmpLeU;
            IndexRange boundary = NativeIndexRange(bound, unsignedComparison, depth + 1);
            if (boundary.High < 0 || boundary.High > uint.MaxValue) return false;
            upper = BigInteger.Max(upper, boundary.High);
            incremented = true;
        }

        // By induction every phi value is in this interval. Its +1 is also in the
        // signed 64-bit domain, so the guard cannot be defeated by native wrapping.
        if (!seeded || !incremented || upper + 1 > long.MaxValue) return false;
        range = new(BigInteger.Zero, upper);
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
