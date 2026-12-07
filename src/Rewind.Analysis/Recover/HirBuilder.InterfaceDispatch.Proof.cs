using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// One complete exact-interface search, retained in place. This proof never rewrites its CFG,
/// removes its miss helper, or claims that the helper's descendants are pure.
/// </summary>
internal static class RetainedInterfaceSearchProof
{
    internal sealed record Match(Node Receiver, Node Interface, int Slot, Node Entry,
        Node Lookup, Node FunctionPointer, Block Header, Block Start, Block Latch, Block Fast,
        Block Preheader, Node Klass, Node CountLoad, Node Table, Node Key, Node Offset);

    internal static Match? Find(Node dispatch, KlassLayout layout, Func<ulong, HelperKind> kind,
        Function? captureOwner = null) => FindObserved(dispatch, layout, kind, captureOwner, out _);

    internal static Match? FindObserved(Node dispatch, KlassLayout layout, Func<ulong, HelperKind> kind,
        Function? captureOwner, out RetainedInterfaceSearchObservation observation)
    {
        observation = default;
        observation.Dispatch = dispatch;
        var current = new RetainedInterfaceSearchObservation.Attempt { Arm = -1 };
        // Always false: this tags the next already-existing predicate without
        // changing short-circuit order, replaying it, or invoking an observer.
        bool At(string clause, Node? witness = null, Node? other = null, Block? block = null)
        {
            current.Clause = clause; current.Witness = witness; current.Other = other;
            current.FailureBlock = block;
            current.Capture = default;
            return false;
        }
        if (At("dispatch-shape", dispatch) ||
            dispatch is not { Dead: false, Op: Op.Call or Op.TailCall, Block: { } join, Aux: CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } ci } ||
            At("tail-profile", dispatch, block: current.Join = join) ||
            (dispatch.Op == Op.TailCall && (At("tail-terminator", dispatch, block: join) || !ReferenceEquals(join.Terminator, dispatch) ||
                At("tail-successor-count", block: join) || join.Succs.Count != 0 ||
                At("tail-scope", block: join) || join.Scope != -1)) ||
            At("dispatch-input-count", dispatch) || dispatch.In.Length == 0 ||
            At("dispatch-slot-count", dispatch) || ci.Slots.Count != dispatch.In.Length ||
            At("target-slot-count", dispatch) || ci.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 ||
            At("target-slot-position", dispatch) || ci.Slots[0].Kind != ArgSlotKind.Target ||
            At("function-pointer", current.Pointer = dispatch.In[0]) ||
            dispatch.In[0] is not { Dead: false, Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } pointer ||
            At("entry-phi", current.Entry = pointer.In[0]) ||
            pointer.In[0] is not { Dead: false, Op: Op.Phi, Type: VT.I64, In.Length: 2, Block: { } owner } entry ||
            At("entry-owner", entry, block: owner) || !ReferenceEquals(owner, join) ||
            At("entry-membership", entry, block: join) || !join.Phis.Contains(entry) ||
            At("join-predecessor-count", entry, block: join) || join.Preds.Count != 2 ||
            At("layout-interface-offsets") || (observation.InterfaceOffsets = layout.InterfaceOffsets) != 0xB0 ||
            At("layout-interface-count") || (observation.InterfaceOffsetsCount = layout.InterfaceOffsetsCount) != 0x12E ||
            At("layout-vtable") || (observation.VTable = layout.VTable) != 0x138 ||
            At("layout-entry-size") || (observation.VTableEntrySize = layout.VTableEntrySize) != 16)
        { observation.Save(current); return null; }

        for (int arm = 0; arm < 2; arm++)
        {
            Node result = entry.In[arm];
            current = new() { Arm = arm, Join = join, Entry = entry, ArmValue = result, Pointer = pointer };
            if (At("lookup-result", result) ||
                result is not { Dead: false, Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } ||
                At("lookup-call", current.Lookup = result.In[0]) ||
                result.In[0] is not { Dead: false, Op: Op.Call, Block: { } slow, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } lookupInfo } lookup ||
                At("lookup-helper-kind", lookup, block: current.Slow = slow) ||
                (current.LookupKind = kind(lookupInfo.Target)) != HelperKind.InterfaceInvokeDataEntry ||
                At("slow-arm-owner", result, block: slow) || !ReferenceEquals(join.Preds[arm], slow) ||
                At("slow-join-edge", lookup, block: slow) || !JumpTo(slow, join) ||
                At("lookup-slot-count", lookup) || lookupInfo.Slots.Count != 3 ||
                At("lookup-input-count", lookup) || lookup.In.Length != 3 ||
                At("lookup-distinct-slots", lookup) || lookupInfo.Slots.Distinct().Count() != 3 ||
                At("lookup-receiver", lookup) || (current.Receiver = Argument(lookup, 0)) is not { } receiver ||
                At("receiver-width", receiver) || receiver.Type != VT.I64 ||
                At("lookup-interface", lookup) || (current.Interface = Argument(lookup, 1)) is not { } iface ||
                At("interface-width", iface) || iface.Type != VT.I64 ||
                At("lookup-slot-value", lookup) || (current.SlotNode = Argument(lookup, 2)) is not { IsConst: true } slotNode ||
                At("lookup-slot-width", slotNode) || slotNode.Type is not (VT.I32 or VT.I64) ||
                At("lookup-slot-range", slotNode) || slotNode.UImm > ushort.MaxValue ||
                At("receiver-identity", receiver) ||
                !ReferenceEquals(current.DispatchReceiver = Argument(dispatch, 0), receiver))
            { observation.Save(current); continue; }
            int slot = (int)slotNode.UImm;
            Block fast = join.Preds[1 - arm]; current.Fast = fast;
            if (At("fast-join-edge", block: fast) || !JumpTo(fast, join) ||
                At("fast-predecessor-count", block: fast) || fast.Preds.Count != 1 ||
                At("slow-predecessor-count", block: slow) || slow.Preds.Count != 2 ||
                At("fast-address", entry.In[1 - arm], block: fast) ||
                !FastAddress(entry.In[1 - arm], layout.VTable, slot, out Node klass, out Node offset) ||
                At("klass-load", current.Klass = klass) || klass is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
                At("klass-receiver", klass, receiver) || !ReferenceEquals(klass.In[0], receiver) ||
                At("offset-load", current.Offset = offset) || offset is not { Op: Op.Load, Type: VT.I32, In.Length: 1, Aux: null } ||
                At("offset-owner", offset, block: fast) || !ReferenceEquals(offset.Block, fast))
            { observation.Save(current); continue; }
            Node cursor = offset.In[0]; current.Cursor = cursor;
            Block header = fast.Preds[0]; current.Header = header;
            if (At("header-predecessor-count", block: header) || header.Preds.Count != 2 ||
                At("header-distinct-predecessors", block: header) || header.Preds.Distinct().Count() != 2 ||
                At("header-successor-count", block: header) || header.Succs.Count != 2 ||
                At("header-equality-branch", header.Terminator, block: header) ||
                !EqualBranch(header, out Node left, out Node right, out Block equal, out Block unequal) ||
                At("header-fast-edge", left, right, equal) || !ReferenceEquals(equal, fast))
            { observation.Save(current); continue; }
            Node? key = ReferenceEquals(left, iface) ? right : ReferenceEquals(right, iface) ? left : null;
            current.Key = key;
            if (At("interface-key-load", key, iface, header) || key is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
                At("interface-key-owner", key, block: header) || !ReferenceEquals(key.Block, header) ||
                At("interface-key-address", key, cursor) || !OffsetFrom(key.In[0], cursor, -8))
            { observation.Save(current); continue; }
            // Keep the original single-block/split-latch alternatives and their order.
            Block check = unequal; current.Check = check;
            Block latch = check;
            bool splitLatch = false;
            if (At("check-predecessor-count", block: check) || check.Preds.Count != 1 ||
                At("check-header-edge", block: check) || !ReferenceEquals(check.Preds[0], header))
            { observation.Save(current); continue; }
            if (EqualBranch(check, out _, out _, out Block checkEqual, out Block checkUnequal) &&
                ReferenceEquals(checkEqual, slow) && checkUnequal.Preds.Count == 1 &&
                ReferenceEquals(checkUnequal.Preds[0], check) && JumpTo(checkUnequal, header))
            { latch = checkUnequal; splitLatch = true; }
            current.Latch = latch; current.SplitLatch = splitLatch;
            if (At("remaining-branch", check.Terminator, block: check) ||
                !Remaining(check, splitLatch ? latch : header, slow, out Node remaining) ||
                At("remaining-owner", current.Remaining = remaining, block: header) || !ReferenceEquals(remaining.Block, header) ||
                At("remaining-membership", remaining, block: header) || !header.Phis.Contains(remaining) ||
                At("split-latch-edges", block: latch) ||
                (splitLatch && (At("split-latch-predecessor-count", block: latch) || latch.Preds.Count != 1 ||
                    At("split-latch-predecessor", block: latch) || !ReferenceEquals(latch.Preds[0], check))) ||
                At("unsplit-latch-identity", block: latch) || (!splitLatch && !ReferenceEquals(latch, check)))
            { observation.Save(current); continue; }
            Block preheader = header.Preds.Single(p => !ReferenceEquals(p, latch)); current.Preheader = preheader;
            Node? count = PhiInput(remaining, preheader), step = PhiInput(remaining, latch);
            current.Count = count; current.Step = step;
            if (At("remaining-initial-input", remaining, block: preheader) || count == null ||
                At("remaining-backedge-input", remaining, block: latch) || step == null ||
                At("remaining-width", count, remaining) || count.Type != remaining.Type ||
                At("count-width", count) || count.Type is not (VT.I32 or VT.I64) ||
                At("decrement-owner", step, block: latch) || !ReferenceEquals(step.Block, latch) ||
                At("decrement-value", step, remaining) || !Increment(step, remaining, -1))
            { observation.Save(current); continue; }

            Block start = preheader; current.Start = start;
            bool directCount = CountNotZeroBranch(start, count, preheader, header, slow);
            current.DirectCountGuard = directCount;
            if (!directCount)
            {
                if (At("split-preheader-predecessor-count", count, block: preheader) || preheader.Preds.Count != 1 ||
                    At("split-preheader-header-edge", count, block: preheader) || !JumpTo(preheader, header))
                { observation.Save(current); continue; }
                start = preheader.Preds[0]; current.Start = start;
                At("split-count-guard", start.Terminator, count, start);
                bool splitCount = CountNotZeroBranch(start, count, preheader, preheader, slow);
                current.SplitCountGuard = splitCount;
                if (!splitCount) { observation.Save(current); continue; }
            }
            bool split = !ReferenceEquals(start, preheader);
            if (At("slow-predecessor-set", block: slow) || !SameSet(slow.Preds, [start, check]) ||
                At("unsigned-count-load", count, klass) ||
                !UnsignedCount(count, klass, layout.InterfaceOffsetsCount, out Node countLoad) ||
                At("count-load-owner", current.CountLoad = countLoad, block: start) || !ReferenceEquals(countLoad.Block, start) ||
                At("klass-load-owner", klass, block: start) || !ReferenceEquals(klass.Block, start) ||
                At("cursor-induction", cursor, klass, header) ||
                !Cursor(cursor, header, preheader, latch, klass, layout.InterfaceOffsets, out Node table) ||
                At("table-load-owner", current.Table = table, block: preheader) || !ReferenceEquals(table.Block, preheader))
            { observation.Save(current); continue; }
            Block[] region = splitLatch
                ? split ? [start, preheader, header, check, latch, fast, slow, join]
                    : [start, header, check, latch, fast, slow, join]
                : split ? [start, preheader, header, latch, fast, slow, join]
                    : [start, header, latch, fast, slow, join];
            current.Region = region;
            if (At("region-distinct-blocks", block: join) || region.Distinct().Count() != region.Length ||
                At("region-scope", block: join) || region.Any(b => b.Scope != join.Scope))
            { observation.Save(current); continue; }

            // Each original purity predicate runs once. Its first offending node
            // is returned from that same pass, never searched for a second time.
            if (At("header-purity", block: header) || !OnlySearch(header, out current.Witness) ||
                At("check-purity", block: check) || !OnlySearch(check, out current.Witness) ||
                At("latch-purity", block: latch) || !OnlySearch(latch, out current.Witness) ||
                At("fast-purity", block: fast) || !OnlySearch(fast, out current.Witness) ||
                At("slow-purity", lookup, block: slow) || !OnlySearchObserved(slow, out current.Witness, out current.Capture, lookup, captureOwner) ||
                At("start-purity", klass, block: start) || !PureSlice(start, klass, null, out current.Witness) ||
                At("preheader-purity", block: preheader) || (split && !OnlySearch(preheader, out current.Witness)) ||
                At("join-purity", dispatch, block: join) || !PureSliceObserved(join, null, dispatch, out current.Witness, out current.Capture, captureOwner) ||
                At("pointer-owner", pointer, block: join) || !ReferenceEquals(pointer.Block, join) ||
                At("pointer-membership", pointer, block: join) || join.Nodes.IndexOf(pointer) < 0 ||
                At("pointer-before-dispatch", pointer, dispatch, join) || join.Nodes.IndexOf(pointer) >= join.Nodes.IndexOf(dispatch))
            { observation.Save(current); continue; }
            return new Match(receiver, iface, slot, entry, lookup, pointer, header, start, latch, fast,
                preheader, klass, countLoad, table, key, offset);
        }
        return null;
    }


    internal static Node? Argument(Node call, int register)
    {
        if (call.Aux is not CallInfo info) return null;
        Node? found = null;
        for (int i = 0; i < info.Slots.Count && i < call.In.Length; i++)
            if (info.Slots[i] == new ArgSlot(ArgSlotKind.IntReg, register))
            {
                if (found != null) return null;
                found = call.In[i];
            }
        return found;
    }

    internal static bool MethodInfo(Node node, Node entry) =>
        node is { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } &&
        OffsetFrom(node.In[0], entry, 8);

    private static bool FastAddress(Node value, int vtable, int slot, out Node klass, out Node offset)
    {
        klass = offset = null!;
        foreach (long baseOffset in new[] { (long)vtable, vtable + 16L * slot }.Distinct())
        {
            if (!WithoutConstant(value, baseOffset, out Node sum) || sum is not { Op: Op.Add, Type: VT.I64, In.Length: 2 }) continue;
            for (int side = 0; side < 2; side++)
            {
                Node candidate = sum.In[side], scaled = sum.In[1 - side];
                if (!Scaled16(scaled, out Node index) || index is not { Op: Op.SExt, Type: VT.I64, In.Length: 1 } ||
                    index.In[0].Type != VT.I32) continue;
                // A W-register write zero-extends into X; a subsequent SXTW reads it back
                // through Trunc(ZExt(value)). Remove only that exact identity wrapper before
                // checking the optional interface method-slot addition.
                Node word = index.In[0];
                if (word is { Op: Op.Trunc, Type: VT.I32, In.Length: 1 } &&
                    word.In[0] is { Op: Op.ZExt, Type: VT.I64, In.Length: 1 } zeroExtend &&
                    zeroExtend.In[0].Type == VT.I32)
                    word = zeroExtend.In[0];
                int addedSlot = baseOffset == vtable ? slot : 0;
                if (addedSlot != 0 && !WithoutConstant(word, addedSlot, out word)) continue;
                if (word is not { Op: Op.Load, Type: VT.I32, In.Length: 1, Aux: null }) continue;
                klass = candidate; offset = word; return true;
            }
        }
        return false;
    }

    private static bool Cursor(Node cursor, Block header, Block start, Block latch,
        Node klass, int tableOffset, out Node table)
    {
        table = null!;
        if (cursor is { Op: Op.Phi, Type: VT.I64 } && ReferenceEquals(cursor.Block, header) &&
            PhiInput(cursor, start) is { } initial && PhiInput(cursor, latch) is { } advanced &&
            ReferenceEquals(advanced.Block, latch) && Increment(advanced, cursor, 16) && WithoutConstant(initial, 8, out Node pointer) &&
            LoadAt(pointer, klass, tableOffset, VT.I64))
        { table = pointer; return true; }

        // LoopValues may associate the same pointer induction either as
        // (table + index*16) + 8 or as (table + 8) + index*16. Match those exact
        // 64-bit expressions without stripping a sign extension or narrowing cast.
        if (!IndexedCursor(cursor, out Node loopPointer, out Node index) ||
            !LoadAt(loopPointer, klass, tableOffset, VT.I64)) return false;
        if (index is { Op: Op.ZExt, Type: VT.I64, In.Length: 1 } && index.In[0].Type == VT.I32)
            index = index.In[0];
        else if (index.Type != VT.I64) return false;
        if (index.Op != Op.Phi || index.Type is not (VT.I32 or VT.I64) ||
            !ReferenceEquals(index.Block, header) || PhiInput(index, start) is not { IsConst: true, UImm: 0 } initialIndex ||
            initialIndex.Type != index.Type || PhiInput(index, latch) is not { } advancedIndex ||
            !ReferenceEquals(advancedIndex.Block, latch) || !Increment(advancedIndex, index, 1)) return false;
        table = loopPointer; return true;
    }

    private static bool IndexedCursor(Node cursor, out Node table, out Node index)
    {
        table = index = null!;
        if (cursor is not { Op: Op.Add, Type: VT.I64, In.Length: 2 }) return false;
        if (WithoutConstant(cursor, 8, out Node sum) &&
            sum is { Op: Op.Add, Type: VT.I64, In.Length: 2 })
        {
            for (int side = 0; side < 2; side++)
                if (sum.In[side] is { Op: Op.Load, Type: VT.I64 } pointer &&
                    Scaled16(sum.In[1 - side], out index))
                { table = pointer; return true; }
        }
        for (int side = 0; side < 2; side++)
            if (cursor.In[side] is { Op: Op.Add, Type: VT.I64 } baseWithBias &&
                WithoutConstant(baseWithBias, 8, out Node pointer) &&
                Scaled16(cursor.In[1 - side], out index))
            { table = pointer; return true; }
        return false;
    }

    private static bool Remaining(Block check, Block continueTo, Block slow, out Node remaining)
    {
        remaining = null!;
        if (!EqualBranch(check, out Node a, out Node b, out Block equal, out Block unequal) ||
            !ReferenceEquals(equal, slow) || !ReferenceEquals(unequal, continueTo)) return false;
        if (!b.IsConst) (a, b) = (b, a);
        if (!b.IsConst) return false;
        if (b.UImm == 1 && a.Op == Op.Phi) { remaining = a; return true; }
        if (b.UImm != 0) return false;
        if (a is { Op: Op.Sub, In.Length: 2 } && a.In[1].IsConstValue(1)) remaining = a.In[0];
        else if (WithoutConstant(a, -1, out Node r)) remaining = r;
        return remaining is { Op: Op.Phi, In.Length: 2 } && remaining.Type is (VT.I32 or VT.I64);
    }

    private static bool UnsignedCount(Node count, Node klass, int offset, out Node load)
    {
        load = count;
        if (count is { Op: Op.ZExt, Type: VT.I32 or VT.I64, In.Length: 1 }) load = count.In[0];
        return LoadAt(load, klass, offset, VT.I16);
    }

    private static bool LoadAt(Node n, Node pointer, long offset, VT type) =>
        n.Op == Op.Load && n.Type == type && n.In.Length == 1 && n.Aux == null && OffsetFrom(n.In[0], pointer, offset);

    private static bool OffsetFrom(Node value, Node pointer, long offset) =>
        offset == 0 ? ReferenceEquals(value, pointer) :
        WithoutConstant(value, offset, out Node root) && ReferenceEquals(root, pointer);

    private static bool WithoutConstant(Node value, long offset, out Node root)
    {
        root = null!;
        if (offset == 0) { root = value; return true; }
        if (value is not { Op: Op.Add, In.Length: 2 }) return false;
        if (value.In[1].IsConst && IrBuilder.SImm(value.In[1]) == offset) { root = value.In[0]; return true; }
        if (value.In[0].IsConst && IrBuilder.SImm(value.In[0]) == offset) { root = value.In[1]; return true; }
        return false;
    }

    private static bool Scaled16(Node value, out Node index)
    {
        index = null!;
        if (value is { Op: Op.Shl, Type: VT.I64, In.Length: 2 } && value.In[1].IsConstValue(4))
        { index = value.In[0]; return true; }
        if (value.Type == VT.I64 && value.Op == Op.Mul && WithoutFactor(value, 16, out index)) return true;
        return false;
    }

    private static bool WithoutFactor(Node value, long factor, out Node root)
    {
        root = null!;
        if (value.In.Length != 2) return false;
        if (value.In[1].IsConstValue(factor)) { root = value.In[0]; return true; }
        if (value.In[0].IsConstValue(factor)) { root = value.In[1]; return true; }
        return false;
    }

    private static bool Increment(Node value, Node previous, long increment) =>
        value.Type == previous.Type &&
        (WithoutConstant(value, increment, out Node root) && ReferenceEquals(root, previous) ||
         increment < 0 && value is { Op: Op.Sub, In.Length: 2 } && ReferenceEquals(value.In[0], previous) &&
         value.In[1].IsConstValue(-increment));

    private static Node? PhiInput(Node phi, Block predecessor)
    {
        if (phi.Op != Op.Phi || phi.Block is not { } block || phi.In.Length != block.Preds.Count) return null;
        int at = block.Preds.IndexOf(predecessor);
        return at >= 0 ? phi.In[at] : null;
    }

    private static bool EqualBranch(Block block, out Node a, out Node b, out Block equal, out Block unequal)
    {
        a = b = null!; equal = unequal = null!;
        if (block.Succs.Count != 2 || block.Terminator is not { Op: Op.Branch, In.Length: 1 } branch ||
            branch.In[0] is not { Op: Op.CmpEq or Op.CmpNe, In.Length: 2 } condition) return false;
        a = condition.In[0]; b = condition.In[1];
        equal = block.Succs[condition.Op == Op.CmpEq ? 0 : 1];
        unequal = block.Succs[condition.Op == Op.CmpEq ? 1 : 0];
        return true;
    }

    // A W/X count test and the loop's initial value may materialize two distinct
    // zero extensions of the very same original halfword read. Only their zero
    // predicate is shared here: do not equate other expressions, repeat a load,
    // strip a signed/narrowing conversion, or replace either original node.
    private static bool CountNotZeroBranch(Block block, Node count, Block preheader,
        Block nonzero, Block zero)
    {
        if (NotEqualBranch(block, count, 0, nonzero, zero)) return true;
        if (!EqualBranch(block, out Node a, out Node b, out Block equal, out Block unequal) ||
            !ReferenceEquals(equal, zero) || !ReferenceEquals(unequal, nonzero) ||
            block.Terminator is not { Dead: false, Type: VT.None, Imm: 0, Aux: null } branch ||
            branch.In[0] is not { Dead: false, Type: VT.I1, Imm: 0, Aux: null } condition)
            return false;
        if (a.IsConstValue(0)) (a, b) = (b, a);
        if (b is not { Dead: false, Op: Op.Const, Imm: 0, Aux: null, In.Length: 0 } || b.Type != a.Type ||
            a is not { Dead: false, Op: Op.ZExt, Type: VT.I32 or VT.I64, Imm: 0, Aux: null, In.Length: 1 } ||
            count is not { Dead: false, Op: Op.ZExt, Type: VT.I32 or VT.I64, Imm: 0, Aux: null, In.Length: 1 } ||
            count.In[0] is not { Dead: false, Op: Op.Load, Type: VT.I16, Imm: 0, Aux: null, In.Length: 1 } leaf ||
            !ReferenceEquals(a.In[0], leaf) || !ReferenceEquals(a.Block, block) ||
            count.Block is not { } countBlock ||
            !ReferenceEquals(countBlock, block) && !ReferenceEquals(countBlock, preheader) ||
            countBlock.Scope != block.Scope)
            return false;

        // The original load belongs to the guard block. The second extension
        // stays either there or on its sole nonzero preheader edge, after that
        // already-evaluated load. Its later field/layout and effect obligations
        // are still checked by UnsignedCount and the unchanged search slices.
        if (!ReferenceEquals(countBlock, block) &&
            (!ReferenceEquals(nonzero, preheader) || preheader.Preds is not [var from] ||
             !ReferenceEquals(from, block) || preheader.Succs.Count != 1 ||
             preheader.Terminator?.Op != Op.Jump)) return false;
        static int Position(Block owner, Node node)
        {
            int at = owner.Nodes.IndexOf(node);
            return at >= 0 && ReferenceEquals(node.Block, owner) &&
                owner.Nodes.Count(n => ReferenceEquals(n, node)) == 1 ? at : -1;
        }
        int leafAt = Position(block, leaf), guardAt = Position(block, a),
            conditionAt = Position(block, condition), branchAt = Position(block, branch),
            countAt = Position(countBlock, count);
        if (countBlock.Terminator is not { Dead: false } countEnd) return false;
        int countEndAt = Position(countBlock, countEnd);
        return leafAt >= 0 && guardAt > leafAt && conditionAt > guardAt && branchAt > conditionAt &&
            branchAt == block.Nodes.Count - 1 && countAt >= 0 && countAt < countEndAt &&
            countEndAt == countBlock.Nodes.Count - 1 &&
            (!ReferenceEquals(countBlock, block) || leafAt < countAt) &&
            !block.Nodes.Take(branchAt).Any(n => !n.Dead && n.IsTerminator) &&
            !countBlock.Nodes.Take(countEndAt).Any(n => !n.Dead && n.IsTerminator);
    }

    private static bool NotEqualBranch(Block block, Node value, long constant, Block unequal, Block equal) =>
        EqualBranch(block, out Node a, out Node b, out Block yes, out Block no) &&
        ReferenceEquals(yes, equal) && ReferenceEquals(no, unequal) &&
        (ReferenceEquals(a, value) && b.IsConstValue(constant) || ReferenceEquals(b, value) && a.IsConstValue(constant));

    private static bool JumpTo(Block from, Block to) =>
        from.Succs.Count == 1 && ReferenceEquals(from.Succs[0], to) && from.Terminator?.Op == Op.Jump;

    private static bool SameSet(IReadOnlyCollection<Block> actual, Block[] wanted) =>
        actual.Count == wanted.Length && wanted.All(actual.Contains);

    private static bool OnlySearch(Block block, out Node? refused,
        Node? permittedCall = null, Function? captureOwner = null)
        => OnlySearchObserved(block, out refused, out _, permittedCall, captureOwner);

    private static bool OnlySearchObserved(Block block, out Node? refused,
        out ExceptionScalarState.RetainedCaptureObservation capture,
        Node? permittedCall = null, Function? captureOwner = null)
    {
        refused = null; capture = default;
        foreach (Node node in block.Nodes)
        {
            if (node.Dead) continue;
            if (ReferenceEquals(node, permittedCall) || SearchOperation(node) ||
                captureOwner != null && permittedCall != null &&
                ExceptionScalarState.RetainedCaptureObserved(captureOwner, node, permittedCall, out capture)) continue;
            refused = node;
            return false;
        }
        return true;
    }

    private static bool PureSlice(Block block, Node? from, Node? until, out Node? refused,
        Function? captureOwner = null)
        => PureSliceObserved(block, from, until, out refused, out _, captureOwner);

    private static bool PureSliceObserved(Block block, Node? from, Node? until, out Node? refused,
        out ExceptionScalarState.RetainedCaptureObservation capture, Function? captureOwner = null)
    {
        refused = null; capture = default;
        int first = from == null ? 0 : block.Nodes.IndexOf(from), last = until == null ? block.Nodes.Count : block.Nodes.IndexOf(until);
        if (first < 0 || last < first) { refused = from ?? until; return false; }
        for (int i = first; i < last; i++)
            if (!block.Nodes[i].Dead && !SearchOperation(block.Nodes[i]) &&
                !InterfaceRegisterParameters.TotalFloatingNode(block.Nodes[i]) &&
                !(until != null && PromotedStackSnapshot(block.Nodes[i], until)) &&
                !(captureOwner != null && until != null &&
                    ExceptionScalarState.RetainedCaptureObserved(captureOwner, block.Nodes[i], until, out capture)))
            { refused = block.Nodes[i]; return false; }
        return true;
    }

    // Stack promotion can replace an unknown call's speculative 64-bit stack read with two
    // existing 32-bit values. This is only extra join-prefix snapshot data, never search code.
    // HIR must separately prove that discarding its use cannot discard a deferred producer.
    internal static bool PackedSnapshotValue(Node node) =>
        node is { Dead: false, Op: Op.Concat, Type: VT.I64, Imm: 0, Aux: null, In.Length: 2 } &&
        node.In.All(n => !n.Dead && n.Type == VT.I32);

    private static bool PromotedStackSnapshot(Node node, Node call)
    {
        if (!PackedSnapshotValue(node) || node.Addr != call.Addr ||
            !ReferenceEquals(node.Block, call.Block) ||
            call is not { Op: Op.Call, Aux: CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } info } ||
            info.Slots.Count != call.In.Length) return false;
        int index = -1;
        for (int i = 0; i < call.In.Length; i++)
            if (ReferenceEquals(call.In[i], node))
            {
                if (index >= 0) return false;
                index = i;
            }
        return index >= 0 && info.Slots[index] is { Kind: ArgSlotKind.Stack, Index: >= 0 and < 4 };
    }

    private static bool SearchOperation(Node n) => n.Aux == null &&
        n.Op is Op.Const or Op.Undef or Op.Param or Op.SlotValue or Op.Load or Op.Proj or Op.Phi or
        Op.Add or Op.Sub or Op.Mul or Op.Shl or Op.ZExt or Op.SExt or Op.Trunc or
        Op.CmpEq or Op.CmpNe or Op.Branch or Op.Jump;
}
