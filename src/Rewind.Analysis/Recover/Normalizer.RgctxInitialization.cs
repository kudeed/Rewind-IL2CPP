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

    private bool FoldKnownRgctxInitialization()
    {
        int offset = (program.Model.Version >= Rewind.Metadata.MetaVersion.V29_0 ? 7 : 6) * program.Model.Image.PointerSize;
        bool changed = false;
        foreach (Block head in _fn.Blocks)
        {
            if (!RgctxInitializationRegionCore(head, offset, Resolve,
                n => HelperOf(n) == HelperKind.RgctxInitSlow, n => IntArg(n, 0), out Node? condition, out bool hotTrue,
                n => HelperOf(n) == HelperKind.MetadataInit)) continue;
            _replace[condition!] = _b.Const(VT.I1, hotTrue ? 1 : 0);
            _result.ReceiverNotes.Add("original MethodInfo generic-context initialization region removed");
            changed = true;
        }
        return changed;
    }

    internal static bool RgctxInitializationRegion(Block head, int offset, Func<Node, Node> resolve,
        Func<Node, bool> isInitializer, Func<Node, Node?> argument, out Node? condition, out bool hotTrue)
        => RgctxInitializationRegionCore(head, offset, resolve, isInitializer, argument,
            out condition, out hotTrue, null);

    private static bool RgctxInitializationRegionCore(Block head, int offset, Func<Node, Node> resolve,
        Func<Node, bool> isInitializer, Func<Node, Node?> argument, out Node? condition, out bool hotTrue,
        Func<Node, bool>? isMetadataInitializer)
    {
        condition = null; hotTrue = false;
        if (head.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || head.Succs.Count != 2 ||
            !ContextTest(branch.In[0], out Node? method, out bool initializedTrue)) return false;
        Block hot = head.Succs[initializedTrue ? 0 : 1], cold = head.Succs[initializedTrue ? 1 : 0];
        if (hot == cold || hot.Scope != head.Scope) return false;
        var region = new HashSet<Block>();
        var active = new HashSet<Block>();
        var exits = new List<(Block From, Block To, Block WarmFrom)>();
        var calls = new HashSet<Node>();
        bool mirrored = hot.Terminator is { Op: Op.Branch, In.Length: 1 } && hot.Succs.Count == 2 &&
            hot.Preds.Count == 1 && hot.Preds[0] == head && !hot.Phis.Any(p => !p.Dead) &&
            hot.Nodes.All(n => n.Dead || !n.IsEffect || n.Op == Op.Branch);
        if (!Walk(cold) || calls.Count == 0) return false;
        foreach (Block block in region)
            if (block.Preds.Any(p => p != head && !region.Contains(p))) return false;
        foreach (var exit in exits)
        {
            int warm = exit.To.Preds.IndexOf(exit.WarmFrom), cool = exit.To.Preds.IndexOf(exit.From);
            if (warm < 0 || cool < 0 || exit.To.Phis.Any(p => !p.Dead &&
                (p.In.Length != exit.To.Preds.Count || !Same(p.In[warm], p.In[cool], 0)))) return false;
        }
        condition = resolve(branch.In[0]); hotTrue = initializedTrue; return true;

        bool ContextTest(Node input, out Node? owner, out bool nonzero)
        {
            owner = null; nonzero = false;
            Node test = resolve(input);
            if (test.Op is not (Op.CmpEq or Op.CmpNe) || test.In.Length != 2) return false;
            Node value = resolve(test.In[0]), zero = resolve(test.In[1]);
            if (value.IsConstValue(0)) (value, zero) = (zero, value);
            if (!zero.IsConstValue(0) || value is not { Op: Op.Load, In.Length: 1 } || value.Type is not (VT.I32 or VT.I64)) return false;
            Node address = resolve(value.In[0]);
            if (address.Op != Op.Add || address.In.Length != 2 || !resolve(address.In[1]).IsConstValue(offset)) return false;
            owner = resolve(address.In[0]); nonzero = test.Op == Op.CmpNe; return true;
        }
        bool Address(Node input)
        {
            Node n = resolve(input);
            return n.Op == Op.Add && n.In.Length == 2 && ReferenceEquals(resolve(n.In[0]), method) && resolve(n.In[1]).IsConstValue(offset);
        }
        bool Context(Node input)
        {
            Node n = resolve(input);
            return n is { Op: Op.Load, In.Length: 1 } && n.Type == method!.Type && Address(n.In[0]);
        }
        bool Same(Node left, Node right, int depth)
        {
            left = resolve(left); right = resolve(right);
            if (ReferenceEquals(left, right)) return true;
            if (depth > 24 || left.Type != right.Type) return false;
            if (left.IsConst && right.IsConst) return left.UImm == right.UImm;
            if (Context(left) && Context(right)) return true;
            if (right is { Op: Op.Proj, In.Length: 1 } && right.Imm == CallResult.IntReturn && calls.Contains(right.In[0]))
                return ReferenceEquals(left, method);
            if (right.Op == Op.Phi && right.Block is { } b && region.Contains(b))
                return right.In.Length > 0 && right.In.All(n => !ReferenceEquals(n, right) && Same(left, n, depth + 1));
            if (left.Op != right.Op || left.In.Length != right.In.Length || left.Op is not (Op.ZExt or Op.SExt or Op.Trunc)) return false;
            return left.In.Zip(right.In).All(pair => Same(pair.First, pair.Second, depth + 1));
        }
        bool MirroredCondition(Node left, Node right, out bool inverted)
        {
            left = resolve(left); right = resolve(right); inverted = false;
            if (left.In.Length != 2 || right.In.Length != 2) return false;
            if (left.Op == right.Op && Same(left.In[0], right.In[0], 0) && Same(left.In[1], right.In[1], 0)) return true;
            bool pair = (left.Op, right.Op) is (Op.CmpLtS, Op.CmpLeS) or (Op.CmpLeS, Op.CmpLtS)
                or (Op.CmpLtU, Op.CmpLeU) or (Op.CmpLeU, Op.CmpLtU);
            inverted = pair && Same(left.In[0], right.In[1], 0) && Same(left.In[1], right.In[0], 0);
            return inverted;
        }
        bool Walk(Block block)
        {
            if (block == hot || block == head || block.Scope != head.Scope || region.Count >= 16 || !active.Add(block)) return false;
            if (!region.Add(block)) { active.Remove(block); return true; }
            foreach (Node node in block.Nodes.Where(n => !n.Dead))
            {
                switch (node.Op)
                {
                    case Op.Call:
                        if (node.Aux is not CallInfo { NoReturn: false, Indirect: false, Intrinsic: null } ||
                            argument(node) is not { } arg) return false;
                        if (isInitializer(node))
                        {
                            if (!ReferenceEquals(resolve(arg), method)) return false;
                            calls.Add(node);
                        }
                        // Metadata slot setup is already lowered by RemoveNoOpHelpers.
                        // Admit that exact known service here, before an inner context
                        // proof removes its sole initializer and strands the outer guard.
                        // A genuine same-MethodInfo initializer remains mandatory above;
                        // metadata calls never certify a context or a returned value.
                        else if (isMetadataInitializer?.Invoke(node) != true || !resolve(arg).IsConst) return false;
                        break;
                    case Op.Load: if (!Context(node)) return false; break;
                    case Op.Add: if (!Address(node)) return false; break;
                    case Op.Proj:
                        if (node.In.Length != 1 || !calls.Contains(node.In[0])) return false; break;
                    case Op.Const: case Op.Param: case Op.Jump: case Op.Branch:
                    case Op.CmpEq: case Op.CmpNe: case Op.CmpLtS: case Op.CmpLeS: case Op.CmpLtU: case Op.CmpLeU:
                    case Op.ZExt: case Op.SExt: case Op.Trunc: break;
                    default: return false;
                }
            }
            if (block.Terminator is { Op: Op.Jump } && block.Succs.Count == 1)
            {
                if (block.Succs[0] == hot) exits.Add((block, hot, head));
                else if (!Walk(block.Succs[0])) return false;
            }
            else if (block.Terminator is { Op: Op.Branch, In.Length: 1 } term && block.Succs.Count == 2)
            {
                if (ContextTest(term.In[0], out Node? owner, out _) && ReferenceEquals(owner, method))
                {
                    foreach (Block next in block.Succs)
                        if (next == hot) exits.Add((block, hot, head)); else if (!Walk(next)) return false;
                }
                else
                {
                    if (!mirrored || !MirroredCondition(hot.Terminator!.In[0], term.In[0], out bool inverse)) return false;
                    for (int i = 0; i < 2; i++)
                    {
                        if (block.Succs[i] != hot.Succs[inverse ? 1 - i : i]) return false;
                        exits.Add((block, block.Succs[i], hot));
                    }
                }
            }
            else return false;
            active.Remove(block); return true;
        }
    }
}
