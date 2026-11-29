using System.Numerics;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record FrameOffsetProof(bool Frame, IndexRange Range);
    private readonly Dictionary<(Node, Block?), FrameOffsetProof?> _frameOffsetProofs = [];

    private bool ContainsFixedFrame(Node value)
    {
        var pending = new Stack<Node>(); pending.Push(value);
        var seen = new HashSet<Node>();
        int budget = 2048;
        while (pending.TryPop(out Node? node))
        {
            if (!seen.Add(node)) continue;
            if (--budget < 0) return true;
            if (StackOffsetOf(node, 0) != null) return true;
            if (_refLoads.TryGetValue(node, out Node? saved)) { pending.Push(saved); continue; }
            if (node.Op is Op.Load or Op.Param or Op.Proj or Op.Call or Op.TailCall or Op.SlotValue or Op.Idiom) continue;
            foreach (Node input in node.In) pending.Push(input);
        }
        return false;
    }

    private int FrameAddressAlignment(Node value, HashSet<Node>? active = null, int depth = 0)
    {
        active ??= [];
        if (depth > 24 || !active.Add(value)) return 1;
        try
        {
            static int Divisor(BigInteger n)
            {
                int step = 1;
                while (step < 16 && n % (2 * step) == 0) step *= 2;
                return step;
            }
            if (StackOffsetOf(value, 0) is int offset) return Divisor(offset);
            if (value.IsConst) return Divisor(IrBuilder.SImm(value));
            if (_refLoads.TryGetValue(value, out Node? saved)) return FrameAddressAlignment(saved, active, depth + 1);
            if (TryFrameInduction(value, out IndexRange range, out BigInteger stride))
                return Math.Min(Divisor(range.Low), Divisor(stride));
            int Part(Node input) => FrameAddressAlignment(input, active, depth + 1);
            if (value.Op is Op.ZExt or Op.SExt or Op.Trunc && value.In.Length == 1) return Part(value.In[0]);
            if (value.In.Length != 2) return 1;
            int first = Part(value.In[0]), second = Part(value.In[1]);
            return value.Op switch
            {
                Op.Add or Op.Sub or Op.Or or Op.Xor => Math.Min(first, second),
                Op.And => Math.Max(first, second),
                Op.Mul => Math.Min(16, first * second),
                Op.Shl when value.In[1].IsConst && value.In[1].UImm < (ulong)value.Type.Bits() =>
                    Math.Min(16, first * (1 << (int)Math.Min(4UL, value.In[1].UImm))),
                _ => 1,
            };
        }
        finally { active.Remove(value); }
    }

    private FrameOffsetProof? FrameOffsets(Node value, Node at, HashSet<Node>? active = null, int depth = 0)
    {
        var key = (value, at.Block);
        if (_planningIndexedFrameBuffers && _frameOffsetProofs.TryGetValue(key, out FrameOffsetProof? held)) return held;
        active ??= [];
        if (depth > 32 || !active.Add(value)) return null;
        try
        {
            FrameOffsetProof? result = Core();
            if (_planningIndexedFrameBuffers) _frameOffsetProofs[key] = result;
            return result;
        }
        finally { active.Remove(value); }

        FrameOffsetProof? Core()
        {
            if (StackOffsetOf(value, 0) is int offset) return new(true, new(offset, offset));
            if (_refLoads.TryGetValue(value, out Node? saved)) return FrameOffsets(saved, at, active, depth + 1);
            if (!ContainsFixedFrame(value)) return new(false, FrameIndexRange(value, at));
            FrameOffsetProof? Part(Node input) => FrameOffsets(input, at, active, depth + 1);
            if (value.Type != VT.I64) return null;
            if (value.Op == Op.Phi && value.In.Length > 0)
            {
                FrameOffsetProof?[] ways = value.In.Select(Part).ToArray();
                if (ways.Any(way => way is not { Frame: true })) return null;
                return new(true, new(ways.Min(way => way!.Range.Low), ways.Max(way => way!.Range.High)));
            }
            if (value.In.Length != 2) return null;
            FrameOffsetProof? left = Part(value.In[0]), right = Part(value.In[1]);
            if (left == null || right == null || left.Frame == right.Frame) return null;
            if (value.Op == Op.Add)
                return new(true, new(left.Range.Low + right.Range.Low, left.Range.High + right.Range.High));
            if (value.Op == Op.Sub && left.Frame)
                return new(true, new(left.Range.Low - right.Range.High, left.Range.High - right.Range.Low));
            if (value.Op is not (Op.And or Op.Or or Op.Xor)) return null;

            // The original AAPCS64 SP has four zero low bits. A low-bit permutation changes only the
            // relative offset, even when that offset is negative; do not assume a new CLR pointer has
            // the same low bits. Emission performs the bit operation on this logical offset instead.
            int frameSide = left.Frame ? 0 : 1;
            IndexRange address = (left.Frame ? left : right).Range, mask = (left.Frame ? right : left).Range;
            bool and = value.Op == Op.And;
            if (and ? mask.Low != mask.High || mask.Low < -16 || mask.High > -1 : mask.Low < 0 || mask.High > 15)
                return null;
            if (address.Low < int.MinValue || address.High > int.MaxValue || address.High - address.Low > 4096) return null;
            int alignment = FrameAddressAlignment(value.In[frameSide]);
            BigInteger remainder = address.Low % alignment;
            if (remainder < 0) remainder += alignment;
            BigInteger first = remainder.IsZero ? address.Low : address.Low + alignment - remainder;
            BigInteger? low = null, high = null;
            for (BigInteger a = first; a <= address.High; a += alignment)
                for (BigInteger b = mask.Low; b <= mask.High; b++)
                {
                    BigInteger item = value.Op == Op.And ? a & b : value.Op == Op.Or ? a | b : a ^ b;
                    low = low == null ? item : BigInteger.Min(low.Value, item);
                    high = high == null ? item : BigInteger.Max(high.Value, item);
                }
            return low == null ? null : new(true, new(low.Value, high!.Value));
        }
    }
}
