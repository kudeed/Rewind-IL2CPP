using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained branch can prove the effective uint32 array length without changing
/// the branch, its operands, or any native effect. The proof is local to this call.
/// </summary>
internal static partial class ArrayAllocationRangeProof
{
    /// <summary>
    /// CSEL keeps one of two physical words. Each selected arm must be independently bounded
    /// or bounded by the very condition choosing that same SSA word. Nothing is evaluated,
    /// replaced or moved: in particular, a signed lower clamp is not an unsigned upper clamp.
    /// </summary>
    internal static bool IsBoundedSelection(Node selection, bool low32, Func<Node, bool> independentlyBounded)
    {
        if (!low32 || selection is not { Op: Op.Select, Type: VT.I32, Dead: false, In.Length: 3 } ||
            selection.In[0] is not { Type: VT.I1, Dead: false } condition ||
            selection.In[1] is not { Type: VT.I32, Dead: false } yes ||
            selection.In[2] is not { Type: VT.I32, Dead: false } no ||
            ReferenceEquals(selection, yes) || ReferenceEquals(selection, no))
            return false;

        bool Arm(Node value, bool chosen) =>
            Word(value) is { } word && Proves(condition, chosen, word, 0) || independentlyBounded(value);
        return Arm(yes, true) && Arm(no, false);
    }

    internal static bool IsBounded(Function function, Cfg cfg, Node call, Node length, bool low32)
    {
        // This extension proves the exact codegen wrapper's uint32 argument. A
        // size_t allocator cannot inherit a low-word comparison as a 64-bit bound.
        if (!low32 || call is not { Op: Op.Call, Dead: false, Block: { } consumer } ||
            length.Dead || Word(length) is not { } word || function.Blocks.Count is 0 or > 8192 ||
            !consumer.Nodes.Contains(call) || !cfg.IsReachable(consumer))
            return false;
        var blocks = function.Blocks.ToHashSet();
        if (blocks.Count != function.Blocks.Count || !blocks.Contains(consumer) ||
            blocks.Any(b => b.Succs.Any(s => !blocks.Contains(s) || !s.Preds.Contains(b)) ||
                            b.Preds.Any(p => !blocks.Contains(p) || !p.Succs.Contains(b))))
            return false;

        // Only strict dominators can guard a call already emitted within a block.
        // A terminator after the call is not a precondition for that call.
        var guards = new List<Block>();
        var ancestors = new HashSet<Block> { consumer };
        for (Block? guard = cfg.ImmediateDominator(consumer); guard != null;
             guard = cfg.ImmediateDominator(guard))
        {
            if (!blocks.Contains(guard) || !ancestors.Add(guard) || ancestors.Count > blocks.Count)
                return false;
            guards.Add(guard);
        }
        foreach (Block guard in guards)
        {
            if (guard.Terminator is not { Op: Op.Branch, Dead: false, In.Length: 1 } branch ||
                guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1]))
                continue;
            for (int edge = 0; edge != 2; edge++)
            {
                if (Proves(branch.In[0], edge == 0, word, 0) &&
                    EdgeDominates(function.Entry, guard, guard.Succs[edge], consumer, blocks.Count))
                    return true;
            }
        }
        return false;
    }

    private static Node? Word(Node value)
    {
        for (int depth = 0; depth != 16; depth++)
        {
            if (value.Dead || value.Type is not (VT.I32 or VT.I64)) return null;
            if (value is { Type: VT.I64, Op: Op.ZExt or Op.SExt, In.Length: 1 } &&
                value.In[0].Type == VT.I32)
            {
                value = value.In[0];
                continue;
            }
            if (value is { Type: VT.I32, Op: Op.Trunc, In.Length: 1 } &&
                value.In[0].Type == VT.I64)
            {
                value = value.In[0];
                continue;
            }
            return value;
        }
        return null;
    }

    private static bool Proves(Node condition, bool whenTrue, Node word, int depth)
    {
        if (depth > 8 || condition.Dead || condition.Type != VT.I1) return false;
        // Op.Not stays bitwise through HUnaryOp.Not and CLI not; even an I1
        // annotation does not turn ~0/~1 into logical false/true. Only the
        // existing boolean Xor(1) lowering below is a proved logical inversion.
        if (condition.Op == Op.Not) return false;
        if (condition is { Op: Op.Xor, In.Length: 2 } && condition.In[1].IsConstValue(1))
            return Proves(condition.In[0], !whenTrue, word, depth + 1);
        if (condition.In.Length != 2 || condition.In[0].Type != VT.I32 ||
            condition.In[1].Type != VT.I32)
            return false;
        Node left = condition.In[0], right = condition.In[1];

        // TBZ/TBNZ bit 31 often becomes a test of the exact sign-bit mask.
        bool equals = condition.Op == Op.CmpEq ? whenTrue :
                      condition.Op == Op.CmpNe && !whenTrue;
        if (equals && (SignBit(left, word) && right.IsConstValue(0) ||
                       SignBit(right, word) && left.IsConstValue(0)))
            return true;

        bool valueOnLeft = ReferenceEquals(Word(left), word) && right.IsConst;
        bool valueOnRight = ReferenceEquals(Word(right), word) && left.IsConst;
        if (valueOnLeft == valueOnRight) return false;
        Node constant = valueOnLeft ? right : left;
        uint unsigned = (uint)constant.UImm;
        int signed = unchecked((int)unsigned);
        return condition.Op switch
        {
            Op.CmpEq => whenTrue && unsigned <= int.MaxValue,
            Op.CmpNe => !whenTrue && unsigned <= int.MaxValue,
            // Signed lower bounds prove that the sign bit of the same SSA word
            // is clear. Greater-than predicates are represented by swapped inputs.
            Op.CmpLtS => valueOnLeft ? !whenTrue && signed >= 0
                                      : whenTrue && signed >= -1,
            Op.CmpLeS => valueOnLeft ? !whenTrue && signed >= -1
                                      : whenTrue && signed >= 0,
            // Unsigned upper bounds include zero and preserve the physical word.
            Op.CmpLtU => valueOnLeft ? whenTrue && unsigned is > 0 and <= 0x80000000U
                                      : !whenTrue && unsigned <= int.MaxValue,
            Op.CmpLeU => valueOnLeft ? whenTrue && unsigned <= int.MaxValue
                                      : !whenTrue && unsigned is > 0 and <= 0x80000000U,
            _ => false,
        };
    }

    private static bool SignBit(Node node, Node word)
    {
        if (node is not { Op: Op.And, Type: VT.I32, Dead: false, In.Length: 2 }) return false;
        for (int i = 0; i != 2; i++)
            if (node.In[i] is { Op: Op.Const, Type: VT.I32 } mask &&
                (uint)mask.UImm == 0x80000000U &&
                ReferenceEquals(Word(node.In[1 - i]), word))
                return true;
        return false;
    }

    private static bool EdgeDominates(Block entry, Block from, Block to, Block consumer, int blockCount)
    {
        // Dominance of a successor alone is insufficient: the other edge could
        // rejoin it. Remove precisely the proved edge and check every entry path.
        var seen = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(entry);
        while (pending.TryPop(out Block? block))
        {
            if (!seen.Add(block)) continue;
            if (ReferenceEquals(block, consumer)) return false;
            if (seen.Count > blockCount) return false;
            foreach (Block successor in block.Succs)
                if (!ReferenceEquals(block, from) || !ReferenceEquals(successor, to))
                    pending.Push(successor);
        }
        return true;
    }
}
