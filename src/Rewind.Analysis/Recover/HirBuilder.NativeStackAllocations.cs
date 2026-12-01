using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record NativeStackAllocation(Node Count, HVar Pointer);
    private readonly Dictionary<Node, NativeStackAllocation> _nativeStackAllocations = [];
    private readonly HashSet<Node> _nativeStackPointerPhis = [];
    private bool IsNativeStackAllocation(Node node) => _nativeStackAllocations.ContainsKey(node);

    // ARM64's SUB followed by MOV SP is the allocation, not arithmetic on a
    // scalar local's address. Keep its original point and its full byte count.
    private void PlanNativeStackAllocations()
    {
        if (NoStackBuffers || _m.Image.Arch != CpuArch.Arm64 || _ptr != 8) return;
        var candidates = new Dictionary<Node, Node>();
        var cfg = new Cfg(_fn);
        foreach (Block block in _fn.Blocks)
        foreach (Node clear in block.Nodes)
        {
            if (clear.Dead || BlockCopies.Of(clear, _p.Helpers, tail: true) is not { IsCopy: false } fill ||
                !fill.Operand.IsConstValue(0)) continue;
            Node allocation = fill.Destination;
            bool conditional = false;
            if (allocation is { Op: Op.Phi, Type: VT.I64 } choice && ReferenceEquals(choice.Block, block) &&
                choice.In.Length == 2 && choice.In.Length == block.Preds.Count)
            {
                int edge = choice.In[0].IsConstValue(0) ? 1 : choice.In[1].IsConstValue(0) ? 0 : -1;
                if (edge < 0 || choice.In[edge].Block is not { } origin || origin.Scope != block.Scope ||
                    !cfg.Dominates(origin, block.Preds[edge])) continue;
                allocation = choice.In[edge]; conditional = true;
            }
            if (allocation.Block is not { } at || at.Scope >= 0 && (at.Scope & 1) != 0 ||
                !conditional && !ReferenceEquals(at, block) ||
                ReferenceEquals(at, block) && block.Nodes.IndexOf(allocation) >= block.Nodes.IndexOf(clear) ||
                NativeStackAllocationCount(allocation, fill.Size) is not { } count) continue;
            // localloc persists until method return. Repeated native temporary
            // stack adjustments in a loop must not become accumulating allocations.
            var seen = new HashSet<Block>(); var pending = new Stack<Block>(at.Succs);
            bool cyclic = false;
            while (pending.TryPop(out Block? next))
            {
                if (ReferenceEquals(next, at)) { cyclic = true; break; }
                if (seen.Add(next)) foreach (Block successor in next.Succs) pending.Push(successor);
            }
            if (!cyclic) candidates[allocation] = count;
        }
        if (candidates.Count == 0) return;
        // A rejected dependent allocation cannot leave one parent's physical
        // adjacency accidentally observable through an unconverted SP cursor.
        bool shrank;
        do
        {
            shrank = false;
            _nativeStackParkedSources.Clear();
            foreach (Node allocation in candidates.Keys.ToArray())
                if (!NativeStackAllocationUses(allocation, candidates, cfg))
                { candidates.Remove(allocation); shrank = true; }
        } while (shrank);
        TypeSig pointer = _m.Sigs.Pointer(_byte);
        Dictionary<Node, Node> shared = NativeExclusiveAllocationGroups(candidates, cfg);
        var variables = new Dictionary<Node, HVar>();
        foreach (var (node, count) in candidates)
        {
            Node owner = shared.GetValueOrDefault(node, node);
            if (!variables.TryGetValue(owner, out HVar? variable))
                variables[owner] = variable = _h.NewLocal(pointer, "nativeBuffer");
            _nativeStackAllocations[node] = new(count, variable);
            _sem[node] = new SVal(new HLocal(variable) { Type = pointer });
        }
        // The original unique complete parked-pointer store was part of the
        // use proof above. Feed the existing type-vote/rebuild mechanism; never
        // overwrite a frame owner or discard its previous conflict here.
        foreach (Block block in _fn.Blocks)
        foreach (Node store in block.Nodes)
            if (!store.Dead && store.Op == Op.Store && store.In[1].Type == VT.I64 &&
                candidates.ContainsKey(store.In[1]) && StackOffsetOf(store.In[0], 0) is int slot)
                VoteFrameType(slot, store.In[1]);
        // A merge of these native pointers remains a native pointer. Do not
        // infer a reference to the first machine word of one incoming region.
        bool grew;
        var known = new HashSet<Node>(candidates.Keys);
        do
        {
            grew = false;
            foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Phis.Concat(block.Nodes))
            {
                if (node.Dead || known.Contains(node) || node.Type != VT.I64) continue;
                if (node.Op == Op.Load && _nativeStackParkedSources.TryGetValue(node, out var origins) &&
                    origins.Count != 0 && origins.All(known.Contains))
                { known.Add(node); grew = true; continue; }
                bool derived = node.Op == Op.Phi && node.In.Length >= 2 &&
                    node.In.Any(known.Contains) && node.In.All(n => known.Contains(n) || n.IsConstValue(0) ||
                        n.Op == Op.Add && n.In.Length == 2 && ReferenceEquals(n.In[0], node) &&
                        n.In[1].IsConst && IrBuilder.SImm(n.In[1]) >= 0);
                if (!derived && node.Op == Op.Add && node.In.Length == 2)
                    derived = known.Contains(node.In[0]) && !known.Contains(node.In[1]) ||
                              known.Contains(node.In[1]) && !known.Contains(node.In[0]);
                if (!derived) continue;
                known.Add(node); grew = true;
                if (node.Op == Op.Phi) _nativeStackPointerPhis.Add(node);
            }
        } while (grew);
    }

    private Node? NativeStackAllocationCount(Node node, Node clearCount)
    {
        if (node.Type != VT.I64 || node.Addr == 0 || !_m.Image.IsMapped(node.Addr, 8)) return null;
        uint word = _m.Image.U32(node.Addr), register = word & 31;
        if (register == 31 || _m.Image.U32(node.Addr + 4) != (0x9100001fu | (register << 5))) return null;
        // SUB Xd, SP, #imm; MOV SP, Xd. The exact native byte clear proves
        // the object extent; unrelated prologue/temporary adjustments do not.
        if ((word & 0xff8003e0u) == 0xd10003e0u && node.Op == Op.Add && node.In.Length == 2 &&
            clearCount.IsConst && clearCount.Type == VT.I64)
        {
            long bytes = ((word >> 10) & 4095u) << (((word >> 22) & 1) == 0 ? 0 : 12);
            return bytes > 0 && clearCount.IsConstValue(bytes) ? clearCount : null;
        }
        // MOV Xn,SP; AND Xm,Xm,#-16; SUB Xd,Xn,Xm; MOV SP,Xd.
        // The IR operand must retain the exact align16(count) expression.
        if ((word & 0xffe0fc00u) != 0xcb000000u || node.Op != Op.Sub || node.In.Length != 2 ||
            node.Addr < 8 || !_m.Image.IsMapped(node.Addr - 8, 8)) return null;
        uint left = (word >> 5) & 31, right = (word >> 16) & 31;
        if (left == 31 || right == 31 || left == right ||
            _m.Image.U32(node.Addr - 8) != (0x910003e0u | left) ||
            _m.Image.U32(node.Addr - 4) != (0x927cec00u | (right << 5) | right)) return null;
        Node aligned = node.In[1];
        if (aligned is not { Op: Op.And, Type: VT.I64, In.Length: 2 } ||
            !aligned.In[1].IsConstValue(-16) ||
            aligned.In[0] is not { Op: Op.Add, Type: VT.I64, In.Length: 2 } rounded ||
            !rounded.In[1].IsConstValue(15) || !ReferenceEquals(rounded.In[0], clearCount)) return null;
        return aligned;
    }

    private bool NativeStackAllocationUses(Node allocation, Dictionary<Node, Node> candidates, Cfg cfg)
    {
        var visiting = new Dictionary<Node, long>();
        var finished = new Dictionary<Node, long>();
        bool CursorOnly(Node node) => node.Op == Op.Phi && _uses.TryGetValue(node, out var users) &&
            users.Where(n => !n.Dead).Any() && users.Where(n => !n.Dead).All(candidates.ContainsKey);
        bool ChoiceInput(Node value, Node pointer, Node choice, HashSet<Node> active)
        {
            if (value.IsConstValue(0) || candidates.ContainsKey(value) || ReferenceEquals(value, pointer) ||
                visiting.ContainsKey(value) || finished.ContainsKey(value)) return true;
            if (!active.Add(value) || active.Count > 32) return false;
            try
            {
                // This is the original captured load, not a replacement with
                // its producer. Every reaching complete store must already be
                // certified by the private-slot proof.
                if (value.Op == Op.Load && _nativeStackParkedSources.TryGetValue(value, out var sources) &&
                    sources.Count != 0 && sources.All(source => ChoiceInput(source, pointer, choice, active))) return true;
                return value.Op == Op.Add && value.In.Length == 2 &&
                    value.In.Any(input => ReferenceEquals(input, choice));
            }
            finally { active.Remove(value); }
        }
        bool Walk(Node pointer, long displacement = 0)
        {
            // A previous proof at a larger interior displacement cannot cover
            // a later path nearer the allocation start. Recheck that path; a
            // cycle that would lower the known bound is deliberately rejected.
            if (finished.TryGetValue(pointer, out long proved) && proved <= displacement) return true;
            if (visiting.TryGetValue(pointer, out long activeAt)) return displacement >= activeAt;
            visiting.Add(pointer, displacement);
            if (!_uses.TryGetValue(pointer, out var users)) { visiting.Remove(pointer); return true; }
            // Establish private parked-pointer certificates before checking
            // sibling phi edges; proof must not depend on the uses-list order.
            foreach (Node use in users.OrderBy(use => use.Op == Op.Phi ? 1 : 0))
            {
                if (use.Dead || candidates.ContainsKey(use) || CursorOnly(use)) continue;
                if (use.Op is Op.Load or Op.Store && ReferenceEquals(use.In[0], pointer))
                {
                    if (use.Op == Op.Store && ReferenceEquals(use.In[1], pointer)) return false;
                    continue;
                }
                if (use.Op == Op.Phi)
                {
                    // Only complete native-buffer choices, including the original
                    // null choice, or this same pointer induction are admitted.
                    if (use.In.Any(n => !ChoiceInput(n, pointer, use, []))) return false;
                    if (!Walk(use)) return false;
                    continue;
                }
                if (use.Op == Op.Add && use.Type == VT.I64 && use.In.Length == 2)
                {
                    Node offset = ReferenceEquals(use.In[0], pointer) ? use.In[1] : use.In[0];
                    // A field reached from an interior cursor may subtract
                    // its earlier fixed displacement. Keep the total fixed
                    // displacement nonnegative; an outgoing reservation below
                    // the allocation still fails. Phi entries restart at zero.
                    long next = displacement;
                    if (offset.IsConst)
                    {
                        try { next = checked(next + IrBuilder.SImm(offset)); }
                        catch (OverflowException) { return false; }
                    }
                    if (next < 0 || candidates.ContainsKey(offset) || visiting.ContainsKey(offset) ||
                        !Walk(use, next)) return false;
                    continue;
                }
                if (use.Op == Op.Store && ReferenceEquals(use.In[1], pointer) &&
                    StackOffsetOf(use.In[0], 0) is int && pointer.Block != null)
                {
                    // Preserve the original unique-store route, including its
                    // previously proved protected-region cases. Only a reused
                    // slot needs the stricter no-EH reaching-store extension.
                    List<Node>? loads = NativeSinglePointerSpillUses(use, cfg) ?? NativePointerSpillUses(use, candidates);
                    if (loads == null) return false;
                    // The additional nonzero bound needs the complete private
                    // cell/alias proof as well as the old unique-store route.
                    // Without it, the old conservative zero-bound behavior stays.
                    List<Node>? interiorLoads = displacement == 0 ? loads : NativePointerSpillUses(use, candidates);
                    foreach (Node load in loads)
                    {
                        // A complete captured store/load of this exact pointer
                        // retains its known constant displacement. If several
                        // different producers reach the cell, retain the old
                        // conservative zero bound instead of guessing an offset.
                        long capturedAt = interiorLoads != null && interiorLoads.Contains(load) &&
                            _nativeStackParkedSources.TryGetValue(load, out var sources) &&
                            sources.Count != 0 && sources.All(source => ReferenceEquals(source, pointer))
                                ? displacement : 0;
                        if (!Walk(load, capturedAt)) return false;
                    }
                    continue;
                }
                if (use.Op is Op.Call or Op.TailCall && use.Aux is CallInfo { Indirect: false } info)
                {
                    if (BlockCopies.Of(use, _p.Helpers, tail: true) is { IsCopy: false } bytes &&
                        ReferenceEquals(bytes.Destination, pointer) && bytes.Operand.IsConstValue(0) &&
                        NativeAllocationFillPointer(pointer, bytes.Size, candidates)) continue;
                    var target = _p.Resolve(info.Target);
                    var abis = target.Methods.Select(m => _p.Abi.For(m, [], []))
                        .Concat(target.Insts.Select(inst => _p.Abi.For(inst))).ToArray();
                    if (abis.Length == 0 || abis.Any(a => !a.Known ||
                        a.Params.Count(p => p.Role == ParamRole.Argument &&
                            (p.Type is PointerSig || p.Pass == PassKind.IntegerPair && IsNativeSpanPointerWord(p.Type))) != 1)) return false;
                    for (int i = 0; i < use.In.Length; i++)
                    {
                        if (!ReferenceEquals(use.In[i], pointer)) continue;
                        if (i >= info.Slots.Count) return false;
                        int position = _fn.Regs.IntPositionOfSlot(info.Slots[i]);
                        if (abis.Any(a => !a.Params.Any(p => p.Position == position &&
                            p.Role == ParamRole.Argument && (p.Type is PointerSig ||
                            p.Pass == PassKind.IntegerPair && IsNativeSpanPointerWord(p.Type))))) return false;
                    }
                    continue;
                }
                return false;
            }
            visiting.Remove(pointer);
            finished[pointer] = finished.TryGetValue(pointer, out long previous) ? Math.Min(previous, displacement) : displacement;
            return true;
        }
        return Walk(allocation);
    }

    private bool IsNativeSpanPointerWord(TypeSig? type)
    {
        if (type is not GenericInstSig span || span.Arguments.Length != 1 ||
            span.Definition.ReflectionName is not ("System.Span`1" or "System.ReadOnlySpan`1") ||
            !ReferenceEquals(_m.FindType(span.Definition.ReflectionName), span.Definition) ||
            !IsFixedNativeStorage(span.Arguments[0])) return false;
        var layout = _p.Layouts.Of(span);
        if (!layout.Known || layout.Size != 16 || layout.Align != 8 || layout.Fields.Length != 2 ||
            layout.Fields.SingleOrDefault(f => f.Offset == 0 && f.Size == 8) is not { Type: GenericInstSig reference } pointer ||
            pointer.Field.Name != "_pointer" || pointer.Field.IsStatic || reference.Arguments.Length != 1 ||
            reference.Arguments[0].Key != span.Arguments[0].Key ||
            reference.Definition.ReflectionName != "System.ByReference`1" ||
            !ReferenceEquals(_m.FindType("System.ByReference`1"), reference.Definition) ||
            !ReferenceEquals(span.Definition.Assembly, reference.Definition.Assembly) ||
            !layout.Fields.Any(f => f.Offset == 8 && f.Size == 4 && f.Field.Name == "_length" &&
                f.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 })) return false;
        var stored = _p.Layouts.Of(reference);
        return stored.Known && stored.Size == 8 && stored.Align == 8 && stored.Fields.Length == 1 &&
            stored.Fields[0] is { Offset: 0, Size: 8, Type: PrimitiveSig { Element: Il2CppTypeEnum.I } } field &&
            field.Field.Name == "_value" && !field.Field.IsStatic;
    }

    private bool EmitNativeStackAllocation(Node node)
    {
        if (!_nativeStackAllocations.TryGetValue(node, out var plan)) return false;
        HExpr count = new HConv(HConvKind.U8, Value(plan.Count)) { Type = _ulong };
        Emit(new HAssign(new HLocal(plan.Pointer) { Type = plan.Pointer.Type },
            new HTypeExpr(HTypeOp.StackAlloc, _byte, count) { Type = plan.Pointer.Type }), node.Addr);
        return true;
    }

    private bool DeclareNativeStackPointerPhi(Node phi)
    {
        if (!_nativeStackPointerPhis.Contains(phi)) return false;
        TypeSig pointer = _m.Sigs.Pointer(_byte);
        HVar variable = _h.NewLocal(pointer, "nativePointer");
        _phiVar[phi] = variable; _phiOfVar[variable] = phi;
        _sem[phi] = new SVal(new HLocal(variable) { Type = pointer });
        PhiTypes[phi] = pointer;
        return true;
    }
    private bool NativeAllocationFillPointer(Node pointer, Node count, Dictionary<Node, Node> candidates)
    {
        if (candidates.ContainsKey(pointer)) return NativeStackAllocationCount(pointer, count) != null;
        return pointer is { Op: Op.Phi, Type: VT.I64, In.Length: 2 } &&
            pointer.In.Count(n => n.IsConstValue(0)) == 1 &&
            pointer.In.Where(n => !n.IsConstValue(0)).All(n =>
                candidates.ContainsKey(n) && NativeStackAllocationCount(n, count) != null);
    }

}

