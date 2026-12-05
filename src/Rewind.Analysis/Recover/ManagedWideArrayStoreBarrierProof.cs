using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained reference-array store with an Int64 index can witness its own
/// mark-only barrier only after the original unsigned array-length guard proves
/// the complete index fits Int32. The emitter narrows array indexes; accepting an
/// unconstrained Int64 merely because its low word names a slot is not sound.
/// </summary>
internal static class ManagedWideArrayStoreBarrierProof
{
    internal static bool CanElide(Function function, Cfg cfg, Node store, Node call, Node? address,
        HBlock hir, HAssign assignment, Node array, Node index, bool managedVoid,
        Func<Node, bool> used, Func<bool> bound,
        Func<Block, Node, Node, bool> retainedGuard)
    {
        if (!bound() || address == null ||
            assignment.Target is not HElement { Type: { } type } element ||
            StableType(element.Array) is not SzArraySig arrayType || arrayType.ElementType != type ||
            !ManagedRetainedReferenceStoreBarrierProof.ReferenceType(type) || type.ContainsGenericParameter ||
            StableType(element.Index) is not PrimitiveSig { Element: Il2CppTypeEnum.I8 } ||
            array is not { Dead: false, Type: VT.I64 } || index is not { Dead: false, Type: VT.I64 } ||
            hir.Statements.Count == 0 || !ReferenceEquals(hir.Statements[^1], assignment) ||
            store is not { Op: Op.Store, Type: VT.None, Aux: null, Dead: false, In.Length: 2, Block: { } block } ||
            store.In[1] is not { Type: VT.I64, Dead: false } || assignment.Address != store.Addr ||
            call is not { Type: VT.None, Dead: false } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !ElementAddress(store.In[0], array, index) || !ElementAddress(address, array, index)) return false;
        int before = block.Nodes.IndexOf(store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        foreach (Node n in function.Blocks.SelectMany(b => b.Nodes))
            if (!n.Dead && n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], call) && used(n))
                return false;
        return Guarded(function, cfg, block, array, index, retainedGuard);
    }

    internal static bool ElementAddress(Node address, Node array, Node index) =>
        ManagedArrayAggregateStoreBarrierProof.Terms(address, null, out long offset, out var terms) &&
        offset == 32 && terms.Length == 2 &&
        terms.Count(t => ReferenceEquals(t.Node, array) && t.Scale == 1) == 1 &&
        terms.Count(t => ReferenceEquals(t.Node, index) && t.Scale == 8) == 1;

    private static bool Guarded(Function function, Cfg cfg, Block consumer, Node array, Node index,
        Func<Block, Node, Node, bool> retainedGuard)
    {
        if (function.Blocks.Count is 0 or > 8192 || !cfg.IsReachable(consumer)) return false;
        var blocks = function.Blocks.ToHashSet();
        if (blocks.Count != function.Blocks.Count || !blocks.Contains(consumer) ||
            blocks.Any(b => b.Succs.Any(s => !blocks.Contains(s) || !s.Preds.Contains(b)) ||
                b.Preds.Any(p => !blocks.Contains(p) || !p.Succs.Contains(b)))) return false;
        var ancestors = new HashSet<Block> { consumer };
        for (Block? guard = cfg.ImmediateDominator(consumer); guard != null; guard = cfg.ImmediateDominator(guard))
        {
            if (!blocks.Contains(guard) || !ancestors.Add(guard)) return false;
            if (guard.Terminator is not { Op: Op.Branch, Dead: false, In.Length: 1 } branch ||
                guard.Succs.Count != 2 || ReferenceEquals(guard.Succs[0], guard.Succs[1]) ||
                branch.In[0] is not { Type: VT.I1, Dead: false, In.Length: 2 } condition ||
                condition.In[0].Type != VT.I64 || condition.In[1].Type != VT.I64) continue;
            Node? length = null; int edge = -1;
            if (condition.Op == Op.CmpLtU && ReferenceEquals(condition.In[0], index))
            { length = condition.In[1]; edge = 0; }
            else if (condition.Op == Op.CmpLeU && ReferenceEquals(condition.In[1], index))
            { length = condition.In[0]; edge = 1; }
            if (length == null || !ArrayLength(length, array) || !retainedGuard(guard, condition, length)) continue;
            // Remove the successful edge, not merely its destination: a failed
            // guard may otherwise rejoin the same successor and bypass the proof.
            var seen = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(function.Entry);
            bool bypass = false;
            while (pending.TryPop(out Block? current))
            {
                if (!seen.Add(current)) continue;
                if (ReferenceEquals(current, consumer)) { bypass = true; break; }
                if (seen.Count > blocks.Count) return false;
                foreach (Block next in current.Succs)
                    if (!ReferenceEquals(current, guard) || !ReferenceEquals(next, guard.Succs[edge])) pending.Push(next);
            }
            if (!bypass) return true;
        }
        return false;
    }

    private static bool ArrayLength(Node length, Node array)
    {
        Node load = length;
        if (load is { Op: Op.ZExt, Type: VT.I64, Dead: false, In.Length: 1 } && load.In[0].Type == VT.I32)
            load = load.In[0];
        return load is { Op: Op.Load, Aux: null, Dead: false, In.Length: 1 } &&
            load.Type is VT.I32 or VT.I64 &&
            ManagedArrayAggregateStoreBarrierProof.Terms(load.In[0], null, out long offset, out var terms) &&
            offset == 24 && terms.Length == 1 && ReferenceEquals(terms[0].Node, array) && terms[0].Scale == 1;
    }

    internal static TypeSig? StableType(HExpr value) => value switch
    {
        HArg argument => argument.Type,
        HLocal local when local.Type == local.Variable.Type && !local.Variable.AddressTaken => local.Variable.Type,
        _ => null,
    };
}
