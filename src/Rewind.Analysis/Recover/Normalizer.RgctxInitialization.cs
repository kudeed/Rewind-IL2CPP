using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Metadata;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    /// <summary>
    /// il2cpp_rgctx_method_init tests MethodInfo::rgctx_data and, on null, inflates that method's generic
    /// metadata table. CLR generic operands already name the instantiation. Select the ready path only
    /// with both the exact method provenance and its matching one-argument initializer; an arbitrary
    /// nonnull pointer test is not a runtime guard. No table load or ordinary data value is made constant.
    /// </summary>
    private void NormalizeRgctxInitializationGuards()
    {
        if (program.Model.Image.PointerSize != 8) return;
        foreach (Block guard in _fn.Blocks)
        {
            if (guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || guard.Succs.Count != 2 ||
                !RgctxInitializationTest(branch.In[0], out Node method, out bool nonzero)) continue;
            Block ready = guard.Succs[nonzero ? 0 : 1], slow = guard.Succs[nonzero ? 1 : 0];
            if (ReferenceEquals(ready, slow) || guard.Scope != ready.Scope || guard.Scope != slow.Scope ||
                slow.Preds.Count != 1 || !ReferenceEquals(slow.Preds[0], guard) ||
                !RgctxReadyRegion(guard, ready, slow, method)) continue;
            branch.In[0] = _b.Const(VT.I1, nonzero ? 1 : 0);
            _result.GuardsRemoved++;
        }
    }

    private int MethodRgctxOffset => (program.Model.Version >= MetaVersion.V29_0 ? 7 : 6) * program.Model.Image.PointerSize;

    private bool RgctxInitializationTest(Node condition, out Node method, out bool nonzero)
    {
        method = null!; nonzero = false;
        condition = Resolve(condition);
        if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2) return false;
        Node value;
        if (condition.In[1].IsConstValue(0)) value = Resolve(condition.In[0]);
        else if (condition.In[0].IsConstValue(0)) value = Resolve(condition.In[1]);
        else return false;
        // A truncated pointer or a single bit is not the runtime's full-width null test.
        if (!MethodRgctxRead(value, out method) || MethodMetadataOf(method, 0, []) is not { } metadata ||
            metadata.MethodArguments.Length == 0 ||
            program.Model.RgctxOf(metadata.Method.DeclaringType.Assembly.ImageName, metadata.Method.Token).Count == 0)
            return false;
        nonzero = condition.Op == Op.CmpNe;
        return true;
    }

    private bool MethodRgctxRead(Node load, out Node method)
    {
        method = null!;
        load = Resolve(load);
        if (load is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } ||
            Resolve(load.In[0]) is not { Op: Op.Add, In.Length: 2 } address ||
            !InvariantInteger(address.In[1], out ulong offset) || offset != (ulong)MethodRgctxOffset) return false;
        method = Resolve(address.In[0]);
        return true;
    }

    private bool SameRgctxMethod(Node value, Node method)
    {
        value = Resolve(value); method = Resolve(method);
        if (ReferenceEquals(value, method)) return true;
        return MethodMetadataOf(value, 0, []) is { } left && MethodMetadataOf(method, 0, []) is { } right &&
            SameMethodMetadata(left, right);
    }

    // Lazy binding of an independently identified metadata slot is already projected by
    // RemoveNoOpHelpers. It is not a class constructor or an arbitrary call. Keep the
    // exact void ABI and original encoded-slot identity when it precedes a nested test.
    private bool RgctxMetadataSetup(Node node)
    {
        if (node.Op != Op.Call || node.Aux is not CallInfo
            { Indirect: false, Intrinsic: null, NoReturn: false } call ||
            program.Helpers.At(call.Target) is not
            {
                Kind: HelperKind.MetadataInit, IntArgs: 1, FloatArgs: 0, IsDouble: false,
                NoReturn: false, BufferFirst: false, ReturnsValue: false,
            } || call.Slots.Count != 1 || node.In.Length != 1 ||
            call.Slots[0] is not { Kind: ArgSlotKind.IntReg, Index: 0 } ||
            node.In[0].Type != VT.I64 || !InvariantInteger(node.In[0], out ulong slot) ||
            (slot & 7) != 0 || !program.Model.Image.IsMapped(slot, 8)) return false;
        return program.Model.ResolveUsageSlot(slot) != null;
    }

    private bool RgctxInfrastructureRead(Node load, Node method, Block guard, bool initialized)
    {
        if (load is not { Op: Op.Load, In.Length: 1 }) return false;
        if (InvariantInteger(load, out _) || InitializedPrivateStackRead(load, guard)) return true;
        if (load.Type != VT.I64) return false;
        if (MetadataPointerSlot(load, out ulong slot) && IsMetadataSlot(slot)) return true;
        if (MethodRgctxRead(load, out Node from) && SameRgctxMethod(from, method)) return true;
        // Once ready, an exact entry of this immutable metadata table can also be scheduled on either arm.
        Node table = Resolve(load.In[0]);
        ulong offset = 0;
        if (table is { Op: Op.Add, In.Length: 2 } address)
        {
            if (!InvariantInteger(address.In[1], out offset)) return false;
            table = Resolve(address.In[0]);
        }
        return initialized && offset % 8 == 0 && offset / 8 <= int.MaxValue && MethodRgctxRead(table, out from) &&
            SameRgctxMethod(from, method) && MethodMetadataOf(method, 0, []) is { } metadata &&
            offset / 8 < (ulong)program.Model.RgctxOf(metadata.Method.DeclaringType.Assembly.ImageName, metadata.Method.Token).Count;
    }

    private bool RgctxReadyRegion(Block guard, Block ready, Block slow, Node method)
    {
        var active = new HashSet<(Block Ready, Block Slow, bool Initialized)>();
        var completed = new Dictionary<(Block Ready, Block Slow, bool Initialized), bool>();
        int visited = 0;

        bool Prefix(Block block, bool slowPath, bool incoming, out bool initialized)
        {
            initialized = incoming;
            if (block.Scope != guard.Scope || ReferenceEquals(block, guard)) return false;
            foreach (Node node in block.Nodes)
            {
                if (node.Dead || node.IsTerminator || !node.IsEffect) continue;
                if (node.Op == Op.Load && RgctxInfrastructureRead(node, method, guard, !slowPath || initialized)) continue;
                if (slowPath && RgctxMetadataSetup(node)) continue;
                if (!slowPath || initialized || !ExactRgctxInitializer(node) || IntArg(node, 0) is not { } argument ||
                    !SameRgctxMethod(argument, method)) return false;
                initialized = true;
            }
            return true;
        }

        // The added nested case owns every block until the existing ready join. No other
        // entrance, intermediate merge, handler or cycle can lend an initialized state.
        bool OwnedNestedRegion(Block split, Block join)
        {
            if (!_fn.Blocks.Contains(split) || !_fn.Blocks.Contains(join) ||
                split.Scope != guard.Scope || join.Scope != guard.Scope ||
                split.Preds.Count != 1 || split.Phis.Count != 0) return false;
            var seen = new HashSet<Block> { split };
            var pending = new Stack<(Block From, Block To)>();
            foreach (Block next in split.Succs) pending.Push((split, next));
            while (pending.TryPop(out var edge))
            {
                Block block = edge.To;
                if (ReferenceEquals(block, join)) continue;
                if (seen.Count >= 64 || !seen.Add(block) || !_fn.Blocks.Contains(block) ||
                    ReferenceEquals(block, guard) || block.Scope != guard.Scope || block.Phis.Count != 0 ||
                    block.Preds.Count != 1 || !ReferenceEquals(block.Preds[0], edge.From) ||
                    block.Terminator is not { } terminator ||
                    (terminator.Op == Op.Jump ? terminator.In.Length != 0 || block.Succs.Count != 1 :
                     terminator.Op != Op.Branch || terminator.In.Length != 1 || block.Succs.Count != 2 ||
                     Function.IsTryEntry(terminator.In[0]))) return false;
                foreach (Block next in block.Succs) pending.Push((block, next));
            }
            return true;
        }

        bool Walk(Block fast, Block pending, bool initialized)
        {
            if (ReferenceEquals(fast, pending)) return initialized;
            var key = (fast, pending, initialized);
            if (completed.TryGetValue(key, out bool known)) return known;
            if (++visited > 64 || !active.Add(key)) return false;
            bool valid = false;
            try
            {
                bool slowPrefix = Prefix(pending, true, initialized, out bool after);
                if (slowPrefix && pending.Terminator is { Op: Op.Jump } && pending.Succs.Count == 1)
                    return valid = Walk(fast, pending.Succs[0], after);
                if (slowPrefix && pending.Terminator is { Op: Op.Branch, In.Length: 1 } nested &&
                    pending.Succs.Count == 2 && !ReferenceEquals(pending.Succs[0], pending.Succs[1]) &&
                    RgctxInitializationTest(nested.In[0], out Node testedMethod, out bool nonzero) &&
                    SameRgctxMethod(testedMethod, method) && OwnedNestedRegion(pending, fast))
                {
                    // A successful full-width read of this same MethodInfo proves only the
                    // ready arm. Every still-unready arm must retain the exact initializer.
                    return valid = Walk(fast, pending.Succs[nonzero ? 0 : 1], true) &&
                        Walk(fast, pending.Succs[nonzero ? 1 : 0], after);
                }
                bool fastPrefix = Prefix(fast, false, initialized, out _);
                if (fastPrefix && fast.Terminator is { Op: Op.Jump } && fast.Succs.Count == 1)
                    return valid = Walk(fast.Succs[0], pending, initialized);
                if (!slowPrefix || !fastPrefix || fast.Terminator is not { } left || pending.Terminator is not { } right)
                    return false;
                if (left.Op == Op.Branch && right.Op == Op.Branch && left.In.Length == 1 && right.In.Length == 1 &&
                    fast.Succs.Count == 2 && pending.Succs.Count == 2 && !Function.IsTryEntry(left.In[0]) &&
                    !Function.IsTryEntry(right.In[0]))
                {
                    if (SameRgctxControlValue(left.In[0], right.In[0], 0))
                        return valid = Walk(fast.Succs[0], pending.Succs[0], after) && Walk(fast.Succs[1], pending.Succs[1], after);
                    if (OppositeRgctxIntegerCondition(left.In[0], right.In[0]))
                        return valid = Walk(fast.Succs[0], pending.Succs[1], after) && Walk(fast.Succs[1], pending.Succs[0], after);
                }
                if (left.Op == Op.Return && right.Op == Op.Return && left.In.Length == right.In.Length && after)
                    return valid = left.In.Zip(right.In).All(pair => SameRgctxControlValue(pair.First, pair.Second, 0));
                return false;
            }
            finally { active.Remove(key); completed[key] = valid; }
        }

        return Walk(ready, slow, false);
    }

    // Native scheduling can reverse an equality test after the initializer. Prove the
    // same 32/64-bit scalar operands before swapping successors; this does not equate
    // independently reloaded values or extend the ready-region effect/metadata contract.
    private bool OppositeRgctxIntegerCondition(Node left, Node right)
    {
        left = Resolve(left); right = Resolve(right);
        if (left.Type != VT.I1 || right.Type != VT.I1 || left.Dead || right.Dead ||
            left.Op is not (Op.CmpEq or Op.CmpNe) ||
            right.Op != (left.Op == Op.CmpEq ? Op.CmpNe : Op.CmpEq) ||
            left.In.Length != 2 || right.In.Length != 2 || left.Imm != right.Imm ||
            left.Aux != null || right.Aux != null) return false;
        Node a = Resolve(left.In[0]), b = Resolve(left.In[1]);
        Node c = Resolve(right.In[0]), d = Resolve(right.In[1]);
        if (a.Type is not (VT.I32 or VT.I64) || b.Type != a.Type || c.Type != a.Type || d.Type != a.Type)
            return false;
        return SameRgctxControlValue(a, c, 1) && SameRgctxControlValue(b, d, 1);
    }

    private bool SameRgctxControlValue(Node left, Node right, int depth)
    {
        left = Resolve(left); right = Resolve(right);
        if (ReferenceEquals(left, right)) return true;
        if (depth > 16 || left.Type != right.Type || left.Op != right.Op || left.Imm != right.Imm || left.In.Length != right.In.Length)
            return false;
        if (left.IsConst) return true;
        // In particular, separate loads with the same address are not equated across the initializer.
        if (left.Op is not (Op.Add or Op.Sub or Op.Mul or Op.And or Op.Or or Op.Xor or Op.Shl or Op.ShrS or Op.ShrU or
            Op.Neg or Op.Not or Op.ZExt or Op.SExt or Op.Trunc or Op.Concat or Op.Select or
            Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLeS or Op.CmpLtU or Op.CmpLeU)) return false;
        for (int i = 0; i < left.In.Length; i++)
            if (!SameRgctxControlValue(left.In[i], right.In[i], depth + 1)) return false;
        return true;
    }
}
