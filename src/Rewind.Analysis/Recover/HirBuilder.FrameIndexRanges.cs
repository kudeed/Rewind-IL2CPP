using System.Numerics;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This is a proof about the original SSA values, not an expression simplifier. Consumers continue
    // to use their existing saved value; a loop bound never authorizes rereading its original input.
    private IndexRange FrameIndexRange(Node value, Node at, HashSet<Node>? active = null, int depth = 0)
    {
        IndexRange fallback = NativeIndexRange(value, false, 0);
        active ??= [];
        if (depth > 24 || !value.Type.IsInt() || !active.Add(value)) return fallback;
        try
        {
            IndexRange Child(Node input) => FrameIndexRange(input, at, active, depth + 1);
            if (value.IsConst) return fallback;
            if (TryFrameInduction(value, out IndexRange induction, out BigInteger step))
                return GuardedFrameIndex(value, at, induction, step);
            if (value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1)
            {
                IndexRange source = Child(value.In[0]);
                if (value.Op == Op.ZExt && source.Low < 0)
                {
                    if (source.High >= 0) return fallback;
                    BigInteger modulus = BigInteger.One << value.In[0].Type.Bits();
                    source = new(source.Low + modulus, source.High + modulus);
                }
                return InsideIndexRange(source, IndexDomain(value, false)) ? source : fallback;
            }
            if (value.Op == Op.Select && value.In.Length == 3)
            {
                IndexRange first = Child(value.In[1]), second = Child(value.In[2]);
                return new(BigInteger.Min(first.Low, second.Low), BigInteger.Max(first.High, second.High));
            }
            if (value.Op == Op.Phi && value.In.Length > 0)
            {
                // An induction must use the proof above. Acyclic merges keep every incoming range.
                if (value.In.Any(input => active.Contains(input))) return fallback;
                IndexRange[] inputs = value.In.Select(Child).ToArray();
                return new(inputs.Min(input => input.Low), inputs.Max(input => input.High));
            }
            if (value.In.Length != 2) return fallback;
            Node left = value.In[0], right = value.In[1];
            if (value.Op is Op.And or Op.Or or Op.Xor && left.IsConst) (left, right) = (right, left);
            if (value.Op == Op.And && right.IsConst && IrBuilder.SImm(right) >= 0)
                return new(0, right.UImm);
            IndexRange a = Child(left), b = Child(right), result;
            switch (value.Op)
            {
                case Op.Add: result = new(a.Low + b.Low, a.High + b.High); break;
                case Op.Sub: result = new(a.Low - b.High, a.High - b.Low); break;
                case Op.Mul:
                    BigInteger[] products = [a.Low * b.Low, a.Low * b.High, a.High * b.Low, a.High * b.High];
                    result = new(products.Min(), products.Max()); break;
                case Op.Shl when right.IsConst && right.UImm < (ulong)value.Type.Bits():
                    BigInteger factor = BigInteger.One << (int)right.UImm;
                    result = new(a.Low * factor, a.High * factor); break;
                case Op.Or or Op.Xor when a.Low >= 0 && b.Low >= 0:
                    BigInteger mask = BigInteger.One;
                    BigInteger maximum = BigInteger.Max(a.High, b.High);
                    while (mask <= maximum) mask <<= 1;
                    result = new(0, mask - 1); break;
                default: return fallback;
            }
            return InsideIndexRange(result, IndexDomain(value, false)) ? result : fallback;
        }
        finally { active.Remove(value); }
    }

    private bool TryFrameInduction(Node phi, out IndexRange range, out BigInteger stride)
    {
        range = default; stride = 1;
        if (phi.Op != Op.Phi || phi.Type is not (VT.I32 or VT.I64) || phi.Block == null ||
            phi.In.Length != 2 || phi.Block.Preds.Count != 2) return false;
        for (int entry = 0; entry < 2; entry++)
        {
            Node initial = phi.In[entry], next = phi.In[1 - entry];
            Block incoming = phi.Block.Preds[entry], back = phi.Block.Preds[1 - entry];
            if (!initial.IsConst || initial.Type != phi.Type || next.Type != phi.Type || next.In.Length != 2 ||
                next.Op is not (Op.Add or Op.Sub) || next.Block == null ||
                !_cfg.Dominates(phi.Block, back) || _cfg.Dominates(phi.Block, incoming) ||
                !_cfg.Dominates(next.Block, back)) continue;
            Node carried = next.In[0], amount = next.In[1];
            if (next.Op == Op.Add && carried.IsConst) (carried, amount) = (amount, carried);
            if (!ReferenceEquals(carried, phi) || !amount.IsConst || amount.Type != phi.Type) continue;
            BigInteger change = IrBuilder.SImm(amount);
            if (next.Op == Op.Sub) change = -change;
            if (change.IsZero) continue;
            BigInteger start = IrBuilder.SImm(initial);
            foreach (Block test in _fn.Blocks)
            {
                if (!_cfg.Dominates(phi.Block, test) ||
                    test.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || test.Succs.Count != 2 ||
                    ReferenceEquals(test.Succs[0], test.Succs[1]) ||
                    branch.In[0] is not { Op: Op.CmpEq or Op.CmpNe, In.Length: 2 } comparison) continue;
                Node tested = comparison.In[0], limit = comparison.In[1];
                if (tested.IsConst) (tested, limit) = (limit, tested);
                if (!limit.IsConst || limit.Type != phi.Type ||
                    !ReferenceEquals(tested, next) && !ReferenceEquals(tested, phi)) continue;
                Block continuing = test.Succs[comparison.Op == Op.CmpNe ? 0 : 1];
                if (continuing.Preds.Count != 1 || !ReferenceEquals(continuing.Preds[0], test) ||
                    !_cfg.Dominates(continuing, back)) continue;
                BigInteger end = IrBuilder.SImm(limit), distance = end - start;
                if (distance.Sign != change.Sign || distance % change != 0) continue;
                BigInteger last = ReferenceEquals(tested, next) ? end - change : end;
                IndexRange result = new(BigInteger.Min(start, last), BigInteger.Max(start, last));
                // Include the increment evaluated at the final iteration: no native wrap may hide a
                // later visit beyond the proved interval, even if that increment is not taken back.
                IndexRange nextRange = new(result.Low + change, result.High + change);
                if (!InsideIndexRange(result, IndexDomain(phi, false)) || !InsideIndexRange(nextRange, IndexDomain(next, false))) continue;
                range = result; stride = BigInteger.Abs(change); return true;
            }
        }
        return false;
    }

    private IndexRange GuardedFrameIndex(Node value, Node at, IndexRange range, BigInteger stride)
    {
        if (at.Block == null) return range;
        BigInteger residue = range.Low;
        BigInteger Ceiling(BigInteger minimum)
        {
            BigInteger difference = minimum - residue, remainder = difference % stride;
            if (remainder < 0) remainder += stride;
            return remainder.IsZero ? minimum : minimum + stride - remainder;
        }
        BigInteger Floor(BigInteger maximum)
        {
            BigInteger remainder = (maximum - residue) % stride;
            if (remainder < 0) remainder += stride;
            return maximum - remainder;
        }
        foreach (Block block in _fn.Blocks)
        {
            if (ReferenceEquals(block, at.Block) || !_cfg.IsReachable(block) ||
                value.Block == null || !_cfg.Dominates(value.Block, block) ||
                block.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || block.Succs.Count != 2 ||
                ReferenceEquals(block.Succs[0], block.Succs[1]) || branch.In[0] is not { In.Length: 2 } condition) continue;
            for (int way = 0; way < 2; way++)
            {
                Block guarded = block.Succs[way];
                if (guarded.Preds.Count != 1 || !ReferenceEquals(guarded.Preds[0], block) || !_cfg.Dominates(guarded, at.Block)) continue;
                Node operand = condition.In[0], constant = condition.In[1];
                bool reversed = false;
                if (operand.IsConst) { (operand, constant) = (constant, operand); reversed = true; }
                if (!constant.IsConst || operand.Type != value.Type || constant.Type != value.Type) continue;
                BigInteger displacement = 0;
                if (!ReferenceEquals(operand, value))
                {
                    if (operand.In.Length != 2 || operand.Op is not (Op.Add or Op.Sub) ||
                        !ReferenceEquals(operand.In[0], value) || !operand.In[1].IsConst) continue;
                    displacement = IrBuilder.SImm(operand.In[1]);
                    if (operand.Op == Op.Sub) displacement = -displacement;
                    if (!InsideIndexRange(new(range.Low + displacement, range.High + displacement), IndexDomain(operand, false))) continue;
                }
                bool truth = way == 0;
                bool unsigned = condition.Op is Op.CmpLtU or Op.CmpLeU;
                if (unsigned && range.Low + displacement < 0) continue;
                BigInteger boundary = (unsigned ? new BigInteger(constant.UImm) : new BigInteger(IrBuilder.SImm(constant))) - displacement;
                BigInteger low = range.Low, high = range.High;
                switch (condition.Op)
                {
                    case Op.CmpEq or Op.CmpNe:
                        bool equal = (condition.Op == Op.CmpEq) == truth;
                        if (equal) { low = BigInteger.Max(low, boundary); high = BigInteger.Min(high, boundary); }
                        else if (boundary == low) low += stride;
                        else if (boundary == high) high -= stride;
                        break;
                    case Op.CmpLtS or Op.CmpLtU:
                        if (!reversed && truth || reversed && !truth) high = BigInteger.Min(high, boundary - (truth ? 1 : 0));
                        else low = BigInteger.Max(low, boundary + (truth ? 1 : 0));
                        break;
                    case Op.CmpLeS or Op.CmpLeU:
                        if (!reversed && truth || reversed && !truth) high = BigInteger.Min(high, boundary - (truth ? 0 : 1));
                        else low = BigInteger.Max(low, boundary + (truth ? 0 : 1));
                        break;
                    default: continue;
                }
                low = Ceiling(low); high = Floor(high);
                if (low <= high) range = new(low, high); // an inconsistent path is not a range proof
            }
        }
        return range;
    }
}
