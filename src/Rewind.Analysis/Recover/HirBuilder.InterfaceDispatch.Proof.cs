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
        Function? captureOwner = null)
    {
        if (dispatch is not { Dead: false, Op: Op.Call or Op.TailCall, Block: { } join, Aux: CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } ci } ||
            (dispatch.Op == Op.TailCall && (!ReferenceEquals(join.Terminator, dispatch) ||
                join.Succs.Count != 0 || join.Scope != -1)) ||
            dispatch.In.Length == 0 || ci.Slots.Count != dispatch.In.Length ||
            ci.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 ||
            ci.Slots[0].Kind != ArgSlotKind.Target ||
            dispatch.In[0] is not { Dead: false, Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } pointer ||
            pointer.In[0] is not { Dead: false, Op: Op.Phi, Type: VT.I64, In.Length: 2, Block: { } owner } entry ||
            !ReferenceEquals(owner, join) || !join.Phis.Contains(entry) || join.Preds.Count != 2 ||
            layout.InterfaceOffsets != 0xB0 || layout.InterfaceOffsetsCount != 0x12E ||
            layout.VTable != 0x138 || layout.VTableEntrySize != 16) return null;

        for (int arm = 0; arm < 2; arm++)
        {
            Node result = entry.In[arm];
            if (result is not { Dead: false, Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } ||
                result.In[0] is not { Dead: false, Op: Op.Call, Block: { } slow, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } lookupInfo } lookup ||
                kind(lookupInfo.Target) != HelperKind.InterfaceInvokeDataEntry ||
                !ReferenceEquals(join.Preds[arm], slow) || !JumpTo(slow, join) ||
                lookupInfo.Slots.Count != 3 || lookup.In.Length != 3 ||
                lookupInfo.Slots.Distinct().Count() != 3 ||
                Argument(lookup, 0) is not { } receiver || receiver.Type != VT.I64 ||
                Argument(lookup, 1) is not { } iface || iface.Type != VT.I64 ||
                Argument(lookup, 2) is not { IsConst: true } slotNode ||
                slotNode.Type is not (VT.I32 or VT.I64) || slotNode.UImm > ushort.MaxValue ||
                !ReferenceEquals(Argument(dispatch, 0), receiver)) continue;
            int slot = (int)slotNode.UImm;
            Block fast = join.Preds[1 - arm];
            if (!JumpTo(fast, join) || fast.Preds.Count != 1 || slow.Preds.Count != 2 ||
                !FastAddress(entry.In[1 - arm], layout.VTable, slot, out Node klass, out Node offset) ||
                klass is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
                !ReferenceEquals(klass.In[0], receiver) ||
                offset is not { Op: Op.Load, Type: VT.I32, In.Length: 1, Aux: null } ||
                !ReferenceEquals(offset.Block, fast)) continue;
            Node cursor = offset.In[0];
            Block header = fast.Preds[0];
            if (header.Preds.Count != 2 || header.Preds.Distinct().Count() != 2 || header.Succs.Count != 2 ||
                !EqualBranch(header, out Node left, out Node right, out Block equal, out Block unequal) ||
                !ReferenceEquals(equal, fast)) continue;
            Node? key = ReferenceEquals(left, iface) ? right : ReferenceEquals(right, iface) ? left : null;
            if (key is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
                !ReferenceEquals(key.Block, header) || !OffsetFrom(key.In[0], cursor, -8)) continue;
            // Most compiler versions put the loop decrement and cursor advance in
            // the conditional latch itself. This game's generated search places the
            // condition in one block and the exact decrement/advance in a separate
            // single-successor backedge block. Accept only that one-block split form.
            Block check = unequal;
            Block latch = check;
            bool splitLatch = false;
            if (check.Preds.Count != 1 || !ReferenceEquals(check.Preds[0], header)) continue;
            if (EqualBranch(check, out _, out _, out Block checkEqual, out Block checkUnequal) &&
                ReferenceEquals(checkEqual, slow) && checkUnequal.Preds.Count == 1 &&
                ReferenceEquals(checkUnequal.Preds[0], check) && JumpTo(checkUnequal, header))
            {
                latch = checkUnequal;
                splitLatch = true;
            }
            if (!Remaining(check, splitLatch ? latch : header, slow, out Node remaining) ||
                !ReferenceEquals(remaining.Block, header) || !header.Phis.Contains(remaining) ||
                (splitLatch && (latch.Preds.Count != 1 || !ReferenceEquals(latch.Preds[0], check))) ||
                (!splitLatch && !ReferenceEquals(latch, check))) continue;
            Block preheader = header.Preds.Single(p => !ReferenceEquals(p, latch));
            Node? count = PhiInput(remaining, preheader), step = PhiInput(remaining, latch);
            if (count == null || step == null || count.Type != remaining.Type ||
                count.Type is not (VT.I32 or VT.I64) || !ReferenceEquals(step.Block, latch) ||
                !Increment(step, remaining, -1)) continue;

            // Some compilers defer the table load until the count is known nonzero.
            // Accept exactly that single-entry, single-successor preheader; do not walk
            // through arbitrary blocks or move either load across the count branch.
            Block start = preheader;
            if (!CountNotZeroBranch(start, count, preheader, header, slow))
            {
                if (preheader.Preds.Count != 1 || !JumpTo(preheader, header)) continue;
                start = preheader.Preds[0];
                if (!CountNotZeroBranch(start, count, preheader, preheader, slow)) continue;
            }
            bool split = !ReferenceEquals(start, preheader);
            if (!SameSet(slow.Preds, [start, check]) ||
                !UnsignedCount(count, klass, layout.InterfaceOffsetsCount, out Node countLoad) ||
                !ReferenceEquals(countLoad.Block, start) || !ReferenceEquals(klass.Block, start) ||
                !Cursor(cursor, header, preheader, latch, klass, layout.InterfaceOffsets, out Node table) ||
                !ReferenceEquals(table.Block, preheader)) continue;
            Block[] region = splitLatch
                ? split ? [start, preheader, header, check, latch, fast, slow, join]
                    : [start, header, check, latch, fast, slow, join]
                : split ? [start, preheader, header, latch, fast, slow, join]
                    : [start, header, latch, fast, slow, join];
            if (region.Distinct().Count() != region.Length || region.Any(b => b.Scope != join.Scope)) continue;

            // Keep an immutable search snapshot: no call, store or other effect is accepted
            // between the object's class read and dispatch, except the original miss helper.
            if (!OnlySearch(header) || !OnlySearch(check) || !OnlySearch(latch) || !OnlySearch(fast) ||
                !OnlySearch(slow, lookup, captureOwner) || !PureSlice(start, klass, null) ||
                (split && !OnlySearch(preheader)) || !PureSlice(join, null, dispatch, captureOwner) ||
                !ReferenceEquals(pointer.Block, join) || join.Nodes.IndexOf(pointer) < 0 ||
                join.Nodes.IndexOf(pointer) >= join.Nodes.IndexOf(dispatch)) continue;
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

    private static bool OnlySearch(Block block, Node? permittedCall = null, Function? captureOwner = null) =>
        block.Nodes.Where(n => !n.Dead).All(n => ReferenceEquals(n, permittedCall) || SearchOperation(n) ||
            captureOwner != null && permittedCall != null &&
            ExceptionScalarState.RetainedCaptureCurrent(captureOwner, n, permittedCall));

    private static bool PureSlice(Block block, Node? from, Node? until, Function? captureOwner = null)
    {
        int first = from == null ? 0 : block.Nodes.IndexOf(from), last = until == null ? block.Nodes.Count : block.Nodes.IndexOf(until);
        if (first < 0 || last < first) return false;
        for (int i = first; i < last; i++)
            if (!block.Nodes[i].Dead && !SearchOperation(block.Nodes[i]) &&
                !InterfaceRegisterParameters.TotalFloatingNode(block.Nodes[i]) &&
                !(until != null && PromotedStackSnapshot(block.Nodes[i], until)) &&
                !(captureOwner != null && until != null &&
                    ExceptionScalarState.RetainedCaptureCurrent(captureOwner, block.Nodes[i], until))) return false;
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
