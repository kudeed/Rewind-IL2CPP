using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;
using Lane = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Lane;
using Write = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Write;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A complete one-to-four-lane copy into a closed value field may already have retained
/// every managed field assignment, including the reference writes. Observe those writes
/// and their original native load/store nodes; never create or retag a managed value.
/// Generic fields use their exact instantiated signatures and known layouts.
/// </summary>
internal static partial class ManagedClosedAggregateCopyBarrierProof
{
    internal sealed record Witness(Lane[] Lanes, Node Receiver, Node Stack, int SourceOffset,
        HField Target, HExpr Owner, HLocal Source, HVar Variable, TypeSig OwnerType, TypeSig Type,
        LayoutCalculator Layouts, SigFactory Sigs, int PointerSize, IReadOnlyList<Block> NativeBlocks)
    {
        // A pre-existing PieceCopy can already have emitted one complete typed value assignment.
        // Its native members and exact GC slots still need the same proof as separate leaf writes.
        internal HAssign? WholeAssignment { get; init; }
        internal ClassOwnerWitness? ClassOwner { get; init; }
        internal int? DestinationFrameOffset { get; init; }
        internal HVar? DestinationVariable { get; init; }
        internal Function? NativeFunction { get; init; }
        internal ScalarGap[] ScalarGaps { get; init; } = [];
        internal FrameMirror[] FrameMirrors { get; init; } = [];
    }
    internal sealed record ScalarGap(Node Store, Node Address, Node StoredValue,
        HAssign Assignment, HField Target, HExpr Value);
    private sealed record Leaf(FieldDef[] Path, TypeSig Type, int Offset, int Size, bool Reference);

    internal static Witness? Record(IReadOnlyList<Lane> lanes, Node receiver, Node stack, int sourceOffset,
        HField target, HArg owner, HLocal source, LayoutCalculator layouts, SigFactory sigs,
        int pointerSize, IReadOnlyList<Block> nativeBlocks, ClassOwnerWitness? classOwner = null)
    {
        if (target.Type == null || owner.Type == null || lanes.Count is < 1 or > 4) return null;
        var proof = new Witness(lanes.ToArray(), receiver, stack, sourceOffset, target, owner, source,
            source.Variable, owner.Type, target.Type, layouts, sigs, pointerSize, nativeBlocks)
            { ClassOwner = classOwner };
        proof = CaptureFrameMirrors(proof);
        return Validate(proof, out _, out _) ? proof : null;
    }

    internal static Witness? RecordWhole(IReadOnlyList<Node> members, HAssign assignment,
        Node receiver, Node stack, int sourceOffset, HField target, HArg owner, HLocal source,
        LayoutCalculator layouts, SigFactory sigs, int pointerSize, IReadOnlyList<Block> nativeBlocks,
        ClassOwnerWitness? classOwner = null) =>
        RecordWholeCore(members, assignment, receiver, stack, sourceOffset, target, owner, source,
            layouts, sigs, pointerSize, nativeBlocks, null, null, classOwner: classOwner);

    internal static Witness? RecordFrameWhole(IReadOnlyList<Node> members, HAssign assignment,
        Function function, Node stack, int sourceOffset, int destinationOffset,
        HField target, HLocal owner, HLocal source, LayoutCalculator layouts, SigFactory sigs, int pointerSize,
        IReadOnlyList<ScalarGap>? scalarGaps = null) =>
        RecordWholeCore(members, assignment, stack, stack, sourceOffset, target, owner, source,
            layouts, sigs, pointerSize, function.Blocks, destinationOffset, function, scalarGaps);

    private static Witness? RecordWholeCore(IReadOnlyList<Node> members, HAssign assignment,
        Node receiver, Node stack, int sourceOffset, HField target, HExpr owner, HLocal source,
        LayoutCalculator layouts, SigFactory sigs, int pointerSize, IReadOnlyList<Block> nativeBlocks,
        int? destinationOffset, Function? function, IReadOnlyList<ScalarGap>? scalarGaps = null,
        ClassOwnerWitness? classOwner = null)
    {
        if (target.Type == null || owner.Type == null ||
            !ReferenceEquals(assignment.Target, target) || !ReferenceEquals(assignment.Value, source)) return null;
        var lanes = new List<Lane>();
        foreach (Node member in members)
        {
            if (member.Op != Op.Store) continue;
            if (member.In.Length != 2 || member.In[1] is not
                { Op: Op.Load, Dead: false, Aux: null, Type: VT.I64, In.Length: 1 } load) return null;
            lanes.Add(new(member, member.In[0], load, load.In[0], []));
        }
        if (lanes.Count is < 1 or > 4 || members.Count != lanes.Count * 2 ||
            members.Distinct().Count() != members.Count ||
            !members.ToHashSet().SetEquals(lanes.SelectMany(lane => new[] { lane.Load, lane.Store }))) return null;
        var proof = new Witness(lanes.ToArray(), receiver, stack, sourceOffset, target, owner, source,
            source.Variable, owner.Type, target.Type, layouts, sigs, pointerSize, nativeBlocks)
            { WholeAssignment = assignment, DestinationFrameOffset = destinationOffset,
                DestinationVariable = (owner as HLocal)?.Variable, NativeFunction = function,
                ScalarGaps = scalarGaps?.ToArray() ?? [], ClassOwner = classOwner };
        proof = CaptureFrameMirrors(proof);
        return Validate(proof, out _, out _) ? proof : null;
    }

    internal static bool CanElide(Witness proof, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(proof, out Block? block, out HashSet<long> referenceSlots) ||
            !ManagedAggregateSnapshotCopyProof.Validate(proof.Lanes, current) || address == null ||
            call.Dead || call.Type != VT.None || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, proof.Receiver, out long marked) || !referenceSlots.Contains(marked)) return false;
        HAssign[] assignments = proof.WholeAssignment is { } whole
            ? [.. proof.ScalarGaps.Select(gap => gap.Assignment), whole]
            : proof.Lanes.SelectMany(lane => lane.Writes).Select(write => write.Assignment).ToArray();
        if (current.Statements.Count < assignments.Length) return false;
        for (int i = 0; i < assignments.Length; i++)
            if (!ReferenceEquals(current.Statements[current.Statements.Count - assignments.Length + i],
                assignments[i])) return false;
        // The physical mark-only helper preserves registers even though its managed signature is void.
        // Any live projection in any block keeps the original call and its diagnostics.
        foreach (Node node in proof.NativeBlocks.SelectMany(b => b.Nodes))
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node))
                return false;
        Block native = block!;
        int before = native.Nodes.IndexOf(proof.Lanes[^1].Store), after = native.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out HashSet<long> referenceSlots)
    {
        block = null; referenceSlots = [];
        int size = p.Lanes.Length * 8;
        if (p.PointerSize != 8 || p.Lanes.Length is < 1 or > 4 ||
            p.SourceOffset >= 0 || (long)p.SourceOffset + size > 0 ||
            p.Receiver is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            (p.DestinationFrameOffset == null
                ? ReferenceEquals(p.Receiver, p.Stack) || p.Owner is not HArg { Index: -1 } ||
                    p.DestinationVariable != null || p.NativeFunction != null
                : p.WholeAssignment == null || !ReferenceEquals(p.Receiver, p.Stack) ||
                    p.Owner is not HLocal || p.DestinationVariable == null ||
                    p.NativeFunction is not { } fn || !ReferenceEquals(fn.Regs, RegisterModel.Arm64) ||
                    !fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? nativeSp) ||
                    !ReferenceEquals(nativeSp, p.Stack)) ||
            (p.ClassOwner == null ? !ValueDefinition(p.OwnerType, out _) : !ClassOwnerValid(p)) ||
            !ValueDefinition(p.Type, out _) ||
            !Same(p.Owner.Type, p.OwnerType) || !ReferenceEquals(p.Target.Object, p.Owner) ||
            !Same(p.Target.Type, p.Type) || !ReferenceEquals(p.Source.Variable, p.Variable) ||
            !Same(p.Source.Type, p.Type) || !Same(p.Variable.Type, p.Type) ||
            !p.Variable.AddressTaken || !ExactField(p.Target, p.OwnerType, p, out FieldSlot target) ||
            target.Size != size || !CheckedOwnerLayout(p.OwnerType, p, out TypeLayout? ownerLayout) ||
            target.Offset < 0 || target.Offset > ownerLayout!.Size - size) return false;

        long targetAt = target.Offset;
        if (p.DestinationFrameOffset is int destination)
        {
            var owner = (HLocal)p.Owner;
            if (destination >= 0 || (long)destination + ownerLayout!.Size > 0 ||
                !ReferenceEquals(owner.Variable, p.DestinationVariable) || !owner.Variable.AddressTaken ||
                !Same(owner.Variable.Type, p.OwnerType) ||
                ReferenceEquals(owner.Variable, p.Variable) ||
                p.OwnerType.Definition?.IsByRefLike == true || p.Type.Definition?.IsByRefLike == true ||
                ((long)destination < (long)p.SourceOffset + size &&
                    p.SourceOffset < (long)destination + ownerLayout.Size)) return false;
            targetAt += destination;
            if (targetAt % 8 != 0 || p.SourceOffset % 8 != 0) return false;
        }
        var leaves = new List<Leaf>();
        if (!Layout(p.Type, size, 0, [], p, leaves, 0) || !leaves.Any(leaf => leaf.Reference)) return false;
        foreach (Leaf leaf in leaves.Where(leaf => leaf.Reference))
            referenceSlots.Add(targetAt + leaf.Offset);

        var offsets = new HashSet<int>();
        var members = new HashSet<Node>();
        var laneOffsets = new int[p.Lanes.Length];
        int firstLoad = int.MaxValue, lastLoad = -1, firstStore = int.MaxValue, lastStore = -1;
        for (int index = 0; index < p.Lanes.Length; index++)
        {
            Lane lane = p.Lanes[index];
            if (lane.Store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
                lane.Load is not { Op: Op.Load, Dead: false, Aux: null, Type: VT.I64, In.Length: 1 } ||
                !ReferenceEquals(lane.Store.In[0], lane.Address) || !ReferenceEquals(lane.Store.In[1], lane.Load) ||
                !ReferenceEquals(lane.Load.In[0], lane.From) || !ReferenceEquals(lane.Load.Block, native) ||
                !At(lane.Address, p.Receiver, out long to) || !At(lane.From, p.Stack, out long from) ||
                to - targetAt < 0 || to - targetAt > size - 8 || (to - targetAt) % 8 != 0 ||
                from != (long)p.SourceOffset + to - targetAt ||
                (p.WholeAssignment == null ? lane.Writes.Length is < 1 or > 8 : lane.Writes.Length != 0)) return false;
            block ??= native;
            if (!ReferenceEquals(block, native) || !p.NativeBlocks.Contains(native)) return false;
            int laneAt = (int)(to - targetAt);
            if (!offsets.Add(laneAt) || !members.Add(lane.Load) || !members.Add(lane.Store)) return false;
            laneOffsets[index] = laneAt;
            int loadIndex = native.Nodes.IndexOf(lane.Load), storeIndex = native.Nodes.IndexOf(lane.Store);
            if (loadIndex < 0 || storeIndex <= lastStore) return false;
            firstLoad = Math.Min(firstLoad, loadIndex);
            lastLoad = Math.Max(lastLoad, loadIndex);
            firstStore = Math.Min(firstStore, storeIndex);
            lastStore = storeIndex;
        }
        // The destination order may be high lane then low lanes. Every source lane must still
        // precede every destination write; the retained HIR writes remain in the native order.
        if (lastLoad >= firstStore || firstLoad < 0 || block == null) return false;
        if (!ScalarGaps(p, block, firstLoad, lastStore, targetAt, size, out HashSet<Node> independent)) return false;
        if (!FrameMirrors(p, block, lastLoad, firstStore, out HashSet<Node> mirrors)) return false;
        independent.UnionWith(mirrors);
        for (int index = firstLoad; index <= lastStore; index++)
            if (!block.Nodes[index].Dead && block.Nodes[index].IsEffect &&
                !members.Contains(block.Nodes[index]) && !independent.Contains(block.Nodes[index]))
                return false;

        if (p.WholeAssignment is { } whole)
            return ReferenceEquals(whole.Target, p.Target) && ReferenceEquals(whole.Value, p.Source) &&
                Same(whole.Target.Type, p.Type) && Same(whole.Value.Type, p.Type);

        if (!ManagedAggregateSnapshotCopyProof.Validate(p.Lanes)) return false;
        var written = new HashSet<int>();
        for (int index = 0; index < p.Lanes.Length; index++)
            foreach (Write write in p.Lanes[index].Writes)
            {
                if (!ReferenceEquals(write.Assignment.Target, write.Target) ||
                    !ReferenceEquals(write.Assignment.Value, write.Value) ||
                    !Path(write.Target, p.Target, p, out FieldDef[] targetPath) ||
                    !ManagedAggregateSnapshotCopyProof.TrySource(p.Lanes[index], write, out HExpr source) ||
                    !Path(source, p.Source, p, out FieldDef[] sourcePath) ||
                    !targetPath.SequenceEqual(sourcePath)) return false;
                int at = leaves.FindIndex(leaf => leaf.Path.SequenceEqual(targetPath));
                if (at < 0 || !written.Add(at)) return false;
                Leaf leaf = leaves[at];
                if (leaf.Offset < laneOffsets[index] || leaf.Offset + leaf.Size > laneOffsets[index] + 8 ||
                    !Same(write.Target.Type, leaf.Type) || !Same(write.Value.Type, leaf.Type) ||
                    !ManagedAggregateSnapshotCopyProof.MatchesLeaf(p.Lanes[index], write,
                        leaf.Offset - laneOffsets[index], leaf.Size)) return false;
            }
        return written.Count == leaves.Count;
    }

    // A pointer-sized typed local can be copied after the compiler has written an
    // independent scalar sibling between its load and store. Keep both existing HIR
    // assignments, in their original store order. The scalar must be disjoint from
    // the complete source local and from the copied field, with an exact typed width.
    private static bool ScalarGaps(Witness p, Block block, int firstLoad, int lastStore,
        long targetAt, int size, out HashSet<Node> members)
    {
        members = [];
        if (p.ScalarGaps.Length == 0) return true;
        if (p.ScalarGaps.Length > 4 || p.Lanes.Length != 1 || p.WholeAssignment == null ||
            p.DestinationFrameOffset is not int destination || p.Owner is not HLocal owner) return false;
        int prior = firstLoad;
        foreach (ScalarGap gap in p.ScalarGaps)
        {
            if (gap.Store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2 } ||
                !ReferenceEquals(gap.Store.Block, block) ||
                !ReferenceEquals(gap.Store.In[0], gap.Address) || !ReferenceEquals(gap.Store.In[1], gap.StoredValue) ||
                gap.StoredValue.Dead || gap.StoredValue.Op == Op.Undef ||
                !ReferenceEquals(gap.Assignment.Target, gap.Target) || !ReferenceEquals(gap.Assignment.Value, gap.Value) ||
                gap.Assignment.Address != gap.Store.Addr ||
                gap.Target.Object is not HLocal local || !ReferenceEquals(local.Variable, owner.Variable) ||
                !Same(local.Type, p.OwnerType) || !Same(local.Variable.Type, p.OwnerType) ||
                !ExactField(gap.Target, p.OwnerType, p, out FieldSlot field) ||
                !Scalar(field.Type) || !Same(gap.Value.Type, field.Type) ||
                gap.Value is not (HArg or HLocal) ||
                gap.Value is HLocal valueLocal && !Same(valueLocal.Type, valueLocal.Variable.Type) ||
                gap.StoredValue.Type.Bytes() != field.Size ||
                !At(gap.Address, p.Stack, out long at) || at != (long)destination + field.Offset ||
                at < (long)p.SourceOffset + size && p.SourceOffset < at + field.Size ||
                at < targetAt + size && targetAt < at + field.Size || !members.Add(gap.Store)) return false;
            int index = block.Nodes.IndexOf(gap.Store);
            if (index <= prior || index >= lastStore) return false;
            prior = index;
        }
        return true;
    }

    private static bool Scalar(TypeSig type)
    {
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };
    }

    private static bool Path(HExpr expression, HExpr root, Witness p, out FieldDef[] path)
    {
        var fields = new List<FieldDef>();
        for (int depth = 0; depth < 12; depth++)
        {
            if (SameLocation(expression, root)) { fields.Reverse(); path = fields.ToArray(); return true; }
            if (expression is not HField { Object: { } receiver } field || receiver.Type == null ||
                !ExactField(field, receiver.Type, p, out _)) break;
            fields.Add(field.Field); expression = receiver;
        }
        path = []; return false;
    }

    private static bool SameLocation(HExpr first, HExpr second) => first switch
    {
        HLocal x when second is HLocal y => ReferenceEquals(x.Variable, y.Variable) &&
            Same(x.Type, x.Variable.Type) && Same(y.Type, y.Variable.Type),
        HArg x when second is HArg y => x.Index == y.Index && Same(x.Type, y.Type),
        HField x when second is HField y => ReferenceEquals(x.Field, y.Field) && Same(x.Type, y.Type) &&
            ((x.DeclaringType == null && y.DeclaringType == null) || Same(x.DeclaringType, y.DeclaringType)) &&
            x.Object != null && y.Object != null && SameLocation(x.Object, y.Object),
        _ => false,
    };

    private static bool ExactField(HField field, TypeSig owner, Witness p, out FieldSlot selected)
    {
        selected = default;
        if (p.ClassOwner != null && ReferenceEquals(owner, p.OwnerType))
        {
            if (!ClassOwnerValid(p) || !ReferenceEquals(field, p.Target) || !ReferenceEquals(owner, p.OwnerType) ||
                !ManagedObjectAggregateStoreBarrierProof.ObjectField(field, owner, p.Layouts, p.Sigs,
                    out int offset, out int size)) return false;
            FieldSlot[] slots = p.Layouts.Of(owner).Fields.Where(slot => ReferenceEquals(slot.Field, field.Field)).ToArray();
            if (slots.Length != 1 || slots[0].Offset != offset || slots[0].Size != size || slots[0].Type != field.Type)
                return false;
            selected = slots[0]; return true;
        }
        if (!ValueDefinition(owner, out TypeDef? definition) ||
            field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
            !definition!.Fields.Contains(field.Field) || field.Object == null || !Same(field.Object.Type, owner) ||
            field.DeclaringType != null && !Same(field.DeclaringType, owner) ||
            owner is GenericInstSig && !Same(field.DeclaringType, owner) ||
            !Same(field.Type, Substitute(field.Field.Type, owner, p.Sigs)) ||
            !CheckedLayout(owner, p, out TypeLayout? layout)) return false;
        FieldSlot[] matches = layout!.Fields.Where(slot => ReferenceEquals(slot.Field, field.Field)).ToArray();
        if (matches.Length != 1) return false;
        selected = matches[0];
        return Same(selected.Type, field.Type);
    }

    private static bool CheckedLayout(TypeSig type, Witness p, out TypeLayout? layout)
    {
        layout = null;
        if (!ValueDefinition(type, out TypeDef? definition)) return false;
        TypeLayout candidate = p.Layouts.Of(type);
        if (!candidate.Known || candidate.Size <= 0 || candidate.Size > 4096 ||
            candidate.Fields.Length != definition!.Fields.Count(field => !field.IsStatic)) return false;
        var seen = new HashSet<FieldDef>();
        int end = 0;
        foreach (FieldSlot slot in candidate.Fields.OrderBy(slot => slot.Offset))
        {
            var size = p.Layouts.SizeOf(slot.Type);
            if (slot.Field.IsStatic || !ReferenceEquals(slot.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(slot.Field) || !seen.Add(slot.Field) ||
                !Same(slot.Type, Substitute(slot.Field.Type, type, p.Sigs)) || !Closed(slot.Type) ||
                !size.Known || size.Size != slot.Size || slot.Size <= 0 || slot.Offset < end ||
                slot.Offset > candidate.Size - slot.Size ||
                type is TypeDefSig && slot.Offset != slot.Field.Offset - 16) return false;
            end = slot.Offset + slot.Size;
        }
        layout = candidate; return true;
    }

    private static bool Layout(TypeSig type, int size, int at, FieldDef[] path, Witness p,
        List<Leaf> leaves, int depth)
    {
        if (depth >= 12 || !Closed(type) || !p.Layouts.SizeOf(type).Known ||
            p.Layouts.SizeOf(type).Size != size) return false;
        bool reference = type is PrimitiveSig { Element: Il2CppTypeEnum.Object or Il2CppTypeEnum.String } ||
            type is SzArraySig or ArraySig || type.Definition is { IsValueType: false };
        if (reference)
        {
            if (size != 8 || at % 8 != 0) return false;
            leaves.Add(new(path, type, at, size, true)); return true;
        }
        if (type is PrimitiveSig primitive)
        {
            if (primitive.Element is not (Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8)) return false;
            leaves.Add(new(path, type, at, size, false)); return true;
        }
        if (!CheckedLayout(type, p, out TypeLayout? layout) || layout!.Size != size) return false;
        foreach (FieldSlot slot in layout.Fields.OrderBy(slot => slot.Offset))
            if (!Layout(slot.Type, slot.Size, at + slot.Offset, [.. path, slot.Field], p, leaves, depth + 1))
                return false;
        return true;
    }

    private static bool ValueDefinition(TypeSig type, out TypeDef? definition)
    {
        definition = type.Definition;
        return definition is { IsValueType: true, IsEnum: false } &&
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout &&
            (type is TypeDefSig or GenericInstSig) && Closed(type);
    }

    private static TypeSig Substitute(TypeSig field, TypeSig owner, SigFactory sigs) =>
        sigs.Substitute(field, owner is GenericInstSig generic ? generic.Arguments : [], []);

    private static bool Closed(TypeSig type, int depth = 0) => depth < 12 && (type switch
    {
        PrimitiveSig primitive => primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or
            Il2CppTypeEnum.String or Il2CppTypeEnum.Object,
        TypeDefSig named => named.Definition.GenericParameters.Length == 0,
        GenericInstSig generic => generic.Arguments.Length > 0 &&
            generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
            generic.Arguments.All(argument => Closed(argument, depth + 1)),
        SzArraySig array => Closed(array.ElementType, depth + 1),
        ArraySig array => Closed(array.ElementType, depth + 1),
        _ => false,
    });

    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
    private static bool At(Node expression, Node expected, out long offset) =>
        ManagedZeroFillBarrierProof.TryAddress(expression, out Node root, out offset) &&
        ReferenceEquals(root, expected);
}
