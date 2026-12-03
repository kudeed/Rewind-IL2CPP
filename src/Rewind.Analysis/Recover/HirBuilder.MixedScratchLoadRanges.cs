using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly record struct ScratchLoadInterval(long Min, long Max);
    private readonly record struct ScratchLoadUse(Block Block, Block? IncomingTo = null);
    private readonly record struct ScratchLoadAddress(
        ScratchLoadInterval Interval, HashSet<(Node User, int Input)> Inputs);

    // A certificate for existing reads after the scratch, not a replacement
    // address or a container-capacity assumption. Calls, writes and escaping
    // addresses are never certified. Every arithmetic step keeps its IR width.
    private HashSet<(Node User, int Input)> MixedScratchDisjointLoadInputs(
        Node[] nodes, Cfg cfg, int start, int size)
    {
        var accepted = new HashSet<(Node User, int Input)>();
        long end = (long)start + size;
        var edgeProof = new Dictionary<(Block Guard, Block Safe, Block Use), bool>();
        bool EdgeDominates(Block guard, Block safe, Block use)
        {
            if (!cfg.IsReachable(guard) || !cfg.IsReachable(safe) || !cfg.IsReachable(use)) return false;
            var key = (guard, safe, use);
            if (edgeProof.TryGetValue(key, out bool known)) return known;
            var seen = new HashSet<Block>();
            var work = new Stack<Block>(); work.Push(_fn.Entry);
            while (work.TryPop(out Block? current))
            {
                if (!seen.Add(current)) continue;
                if (ReferenceEquals(current, use)) return edgeProof[key] = false;
                foreach (Block next in current.Succs)
                    if (!ReferenceEquals(current, guard) || !ReferenceEquals(next, safe)) work.Push(next);
            }
            return edgeProof[key] = true;
        }
        bool Applies(Block guard, int arm, ScratchLoadUse use) =>
            use.IncomingTo != null && ReferenceEquals(use.Block, guard) &&
                ReferenceEquals(use.IncomingTo, guard.Succs[arm]) ||
            EdgeDominates(guard, guard.Succs[arm], use.Block);

        static long? NarrowUnsignedUpper(Node value)
        {
            if (value.Op != Op.ZExt || value.Type != VT.I32 || value.In.Length != 1) return null;
            int bits = value.In[0].Type.Bits();
            return value.In[0].Type is VT.I8 or VT.I16 ? (1L << bits) - 1 : null;
        }
        ScratchLoadInterval? Guarded(Node value, ScratchLoadUse use)
        {
            if (value.Type != VT.I32) return null;
            long min = int.MinValue, max = int.MaxValue;
            bool proved = false;
            foreach (Block guard in _fn.Blocks)
            {
                if (guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1]) ||
                    guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch) continue;
                Node test = branch.In[0];
                if (test.Type != VT.I1 || test.In.Length != 2 ||
                    test.In[0].Type != VT.I32 || test.In[1].Type != VT.I32) continue;
                long lower, upper; int arm;
                if (test.Op == Op.CmpLeU && ReferenceEquals(test.In[1], value) &&
                    NarrowUnsignedUpper(test.In[0]) is long ceiling)
                {
                    // False(length <=u index): 0 <=u index < length <= narrow maximum.
                    lower = 0; upper = ceiling - 1; arm = 1;
                }
                else if (test.Op == Op.CmpLeS && ReferenceEquals(test.In[1], value) && test.In[0].IsConst)
                {
                    lower = IrBuilder.SImm(test.In[0]); upper = int.MaxValue; arm = 0;
                }
                else if (test.Op == Op.CmpLeS && ReferenceEquals(test.In[0], value) && test.In[1].IsConst)
                {
                    long limit = IrBuilder.SImm(test.In[1]);
                    if (limit == int.MaxValue) continue;
                    lower = limit + 1; upper = int.MaxValue; arm = 1;
                }
                else continue;
                if (!Applies(guard, arm, use)) continue;
                min = Math.Max(min, lower); max = Math.Min(max, upper); proved = true;
            }
            return proved && min <= max ? new ScratchLoadInterval(min, max) : null;
        }
        static ScratchLoadInterval? Fits(Node value, long min, long max) =>
            min <= max && (value.Type == VT.I64 ||
                value.Type == VT.I32 && min >= int.MinValue && max <= int.MaxValue)
                ? new ScratchLoadInterval(min, max) : null;

        ScratchLoadInterval? Integer(Node value, ScratchLoadUse use, HashSet<Node> visiting, int depth)
        {
            if (depth > 24 || value.Type is not (VT.I32 or VT.I64)) return null;
            if (value.IsConst)
            {
                long constant = IrBuilder.SImm(value);
                return Fits(value, constant, constant);
            }
            // A constraint on the already computed SSA value is independent of
            // its producer. For a phi input, only that exact incoming edge counts.
            if (Guarded(value, use) is { } guarded) return guarded;
            if (!visiting.Add(value)) return null;
            try
            {
                if (NarrowUnsignedUpper(value) is long upper) return new ScratchLoadInterval(0, upper);
                if (value.Op == Op.SExt && value.Type == VT.I64 && value.In.Length == 1 &&
                    value.In[0].Type == VT.I32) return Integer(value.In[0], use, visiting, depth + 1);
                if (value.Op == Op.Phi && value.Type == VT.I32 && value.Block is { } head &&
                    value.In.Length > 0 && value.In.Length == head.Preds.Count &&
                    head.Preds.Distinct().Count() == head.Preds.Count)
                {
                    long min = long.MaxValue, max = long.MinValue;
                    for (int i = 0; i < value.In.Length; i++)
                    {
                        Block predecessor = head.Preds[i];
                        if (!cfg.IsReachable(predecessor) || !predecessor.Succs.Contains(head) ||
                            value.In[i].Type != VT.I32 ||
                            Integer(value.In[i], new ScratchLoadUse(predecessor, head), visiting, depth + 1) is not { } incoming)
                            return null;
                        min = Math.Min(min, incoming.Min); max = Math.Max(max, incoming.Max);
                    }
                    return Fits(value, min, max);
                }
                if (value.In.Length != 2) return null;
                if (value.Op is Op.Add or Op.Sub)
                {
                    if (value.In[0].Type != value.Type || value.In[1].Type != value.Type ||
                        Integer(value.In[0], use, visiting, depth + 1) is not { } left ||
                        Integer(value.In[1], use, visiting, depth + 1) is not { } right) return null;
                    long min = value.Op == Op.Add ? checked(left.Min + right.Min) : checked(left.Min - right.Max);
                    long max = value.Op == Op.Add ? checked(left.Max + right.Max) : checked(left.Max - right.Min);
                    return Fits(value, min, max);
                }
                if (value.Op == Op.Shl && value.Type == VT.I64 && value.In[0].Type == VT.I64 &&
                    value.In[1].IsConst && value.In[1].Type is (VT.I8 or VT.I16 or VT.I32 or VT.I64) &&
                    IrBuilder.SImm(value.In[1]) is >= 0 and <= 62 &&
                    Integer(value.In[0], use, visiting, depth + 1) is { } shifted)
                {
                    long scale = 1L << (int)IrBuilder.SImm(value.In[1]);
                    return Fits(value, checked(shifted.Min * scale), checked(shifted.Max * scale));
                }
                return null;
            }
            catch (OverflowException) { return null; }
            finally { visiting.Remove(value); }
        }

        ScratchLoadAddress? Address(Node value, ScratchLoadUse use, HashSet<Node> visiting, int depth)
        {
            if (depth > 24 || value.Type != VT.I64) return null;
            if (StackOffsetOf(value, 0) is int constant)
                return new ScratchLoadAddress(new ScratchLoadInterval(constant, constant), []);
            if (value.Op is not (Op.Add or Op.Sub) || value.In.Length != 2 ||
                value.In[0].Type != VT.I64 || value.In[1].Type != VT.I64 || !visiting.Add(value)) return null;
            try
            {
                for (int input = 0; input < (value.Op == Op.Add ? 2 : 1); input++)
                {
                    if (Address(value.In[input], use, visiting, depth + 1) is not { } pointer ||
                        Integer(value.In[1 - input], use, [], 0) is not { } displacement) continue;
                    long min = value.Op == Op.Add ? checked(pointer.Interval.Min + displacement.Min) :
                        checked(pointer.Interval.Min - displacement.Max);
                    long max = value.Op == Op.Add ? checked(pointer.Interval.Max + displacement.Max) :
                        checked(pointer.Interval.Max - displacement.Min);
                    var edges = new HashSet<(Node User, int Input)>(pointer.Inputs);
                    // Only this address-arithmetic use is approved; any sibling
                    // call, store or escape stays visible to the original scan.
                    if (StackOffsetOf(value.In[input], 0) == null) edges.Add((value, input));
                    return new ScratchLoadAddress(new ScratchLoadInterval(min, max), edges);
                }
                return null;
            }
            catch (OverflowException) { return null; }
            finally { visiting.Remove(value); }
        }
        foreach (Node load in nodes)
        {
            if (load.Op != Op.Load || load.In.Length != 1 || load.Block is not { } use ||
                !cfg.IsReachable(use) || IsFrameAddress(load.In[0], out _)) continue;
            int width = load.Type.Bytes();
            if (width is <= 0 or > 16 ||
                Address(load.In[0], new ScratchLoadUse(use), [], 0) is not { } proof ||
                proof.Interval.Min < end) continue;
            // Both ends and the read width must remain representable; a positive
            // lower bound alone must not hide a wrapped offset expression.
            try { _ = checked(proof.Interval.Max + width); }
            catch (OverflowException) { continue; }
            accepted.UnionWith(proof.Inputs);
            accepted.Add((load, 0));
        }
        return accepted;
    }
}
