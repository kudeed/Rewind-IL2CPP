using Rewind.Analysis.Hir;

namespace Rewind.Analysis.Recover;

// The inlined Add region may be inside a protected body. Replacing its complete
// diamond at the same head preserves that scope; no try/handler entry is removed.
// Block numbers and branch orientation carry no semantic meaning.
internal static class ListAppendRegionProof
{
    internal static bool Capacity(HStmt statement, out HBranch branch,
        out HArrayLength length, out HLocal count, out HBlock slow, out HBlock fast)
    {
        branch = null!; length = null!; count = null!; slow = null!; fast = null!;
        if (statement is not HBranch { Condition: HCompare test } found ||
            ReferenceEquals(found.WhenTrue, found.WhenFalse)) return false;
        bool slowWhenTrue;
        if (test.Left is HArrayLength left && test.Right is HLocal right &&
            test.Op is HCompareOp.LeUn or HCompareOp.GtUn)
        {
            length = left; count = right; slowWhenTrue = test.Op == HCompareOp.LeUn;
        }
        else if (test.Left is HLocal leftCount && test.Right is HArrayLength rightLength &&
            test.Op is HCompareOp.GeUn or HCompareOp.LtUn)
        {
            length = rightLength; count = leftCount; slowWhenTrue = test.Op == HCompareOp.GeUn;
        }
        else return false;
        branch = found;
        slow = slowWhenTrue ? found.WhenTrue : found.WhenFalse;
        fast = slowWhenTrue ? found.WhenFalse : found.WhenTrue;
        return true;
    }

    internal static bool SameScope(HMethod method, HBlock head, HBlock fast, HBlock slow)
    {
        if (method.Blocks.Count == 0 || method.Blocks.Distinct().Count() != method.Blocks.Count ||
            !method.Blocks.Contains(head) || !method.Blocks.Contains(fast) || !method.Blocks.Contains(slow) ||
            ReferenceEquals(head, fast) || ReferenceEquals(head, slow) || ReferenceEquals(fast, slow) ||
            fast.Scope != head.Scope || slow.Scope != head.Scope ||
            Entry(method, fast) || Entry(method, slow)) return false;
        var seen = new HashSet<int>();
        int scope = head.Scope;
        while (scope != -1)
        {
            if (scope < 0 || !seen.Add(scope) ||
                !method.TryRegions.TryGetValue(scope >> 1, out HTryRegion? region) ||
                region.Index != scope >> 1 || region.Outer < -1 ||
                !method.Blocks.Contains(region.Entry) || !method.Blocks.Contains(region.HandlerEntry) ||
                ReferenceEquals(region.Entry, region.HandlerEntry)) return false;
            scope = region.Outer;
        }
        // Invalid region entries must not disappear merely because their scope
        // was not the current site's immediate scope.
        return method.TryRegions.Values.All(region =>
            method.Blocks.Contains(region.Entry) && method.Blocks.Contains(region.HandlerEntry) &&
            !ReferenceEquals(region.Entry, fast) && !ReferenceEquals(region.Entry, slow) &&
            !ReferenceEquals(region.HandlerEntry, fast) && !ReferenceEquals(region.HandlerEntry, slow));
    }

    internal static bool Continuation(HMethod method, HBlock head, HBlock fast, HBlock slow,
        HStmt fastEnd, HStmt slowEnd, ulong address, out HStmt continuation)
    {
        continuation = null!;
        if (!SameScope(method, head, fast, slow) ||
            !Exit(method, head, fast, slow, fastEnd, out HBlock? fastTarget, out bool fastReturn) ||
            !Exit(method, head, fast, slow, slowEnd, out HBlock? slowTarget, out bool slowReturn))
            return false;
        if (!fastReturn && !slowReturn && ReferenceEquals(fastTarget, slowTarget))
        {
            continuation = new HJump(fastTarget!) { Address = address };
            return true;
        }
        if (method.Method.ReturnType.IsVoid && fastReturn && slowReturn)
        {
            continuation = new HReturn(null) { Address = address };
            return true;
        }
        return false;
    }

    private static bool Exit(HMethod method, HBlock head, HBlock fast, HBlock slow,
        HStmt end, out HBlock? target, out bool returns)
    {
        target = null; returns = false;
        if (end is HReturn { Value: null })
        {
            returns = method.Method.ReturnType.IsVoid;
            return returns;
        }
        if (end is not HJump jump) return false;
        var seen = new HashSet<HBlock>();
        HBlock next = jump.Target;
        for (int depth = 0; depth < 16; depth++)
        {
            if (!method.Blocks.Contains(next) || ReferenceEquals(next, head) ||
                ReferenceEquals(next, fast) || ReferenceEquals(next, slow) || !seen.Add(next))
                return false;
            // A boundary is a real continuation, not an empty block to skip.
            // Keeping it as the target also keeps the original leave/enter edge.
            if (next.Scope != head.Scope || Entry(method, next))
            {
                target = next;
                return true;
            }
            if (next.Statements is [HJump onward])
            {
                next = onward.Target;
                continue;
            }
            if (next.Statements is [HReturn { Value: null }] && method.Method.ReturnType.IsVoid)
            {
                returns = true;
                return true;
            }
            target = next;
            return true;
        }
        return false;
    }

    private static bool Entry(HMethod method, HBlock block) =>
        ReferenceEquals(method.Blocks[0], block) || method.TryRegions.Values.Any(region =>
            ReferenceEquals(region.Entry, block) || ReferenceEquals(region.HandlerEntry, block));
}
