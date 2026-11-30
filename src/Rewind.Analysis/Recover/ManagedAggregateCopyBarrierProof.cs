using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Two ordinary native lanes may copy a closed value containing a reference and scalar
/// data. Only the existing, complete typed field writes witness its mark-only barrier.
/// This proof neither lowers a copy nor introduces a default or a managed assignment.
/// </summary>
internal static class ManagedAggregateCopyBarrierProof
{
    internal sealed record Write(HAssign Assignment, HExpr Target, HExpr Value)
    {
        // The write still consumes its already emitted snapshot local. This is provenance,
        // not a replacement expression or permission to re-read the source field.
        internal LoadedPartSnapshot? Snapshot { get; init; }
    }
    internal sealed record Lane(Node Store, Node Address, Node Load, Node From, Write[] Writes)
    {
        internal HBlock? HirBlock { get; init; }
        internal object? SnapshotScope { get; init; }
    }
    internal sealed record Witness(Lane Low, Lane High, Node Receiver, Node Stack, int SourceOffset,
        HField Target, HArg Owner, HLocal Source, HVar Variable, TypeSig OwnerType, TypeSig Type,
        LayoutCalculator Layouts, SigFactory Sigs, int PointerSize, IReadOnlyList<Block> NativeBlocks);
    private sealed record Leaf(FieldDef[] Path, TypeSig Type, int Offset, int Size, bool Reference);

    internal static Lane? Capture(Node store, IReadOnlyList<HStmt> statements, HBlock? current = null,
        IReadOnlyDictionary<HVar, LoadedPartSnapshot>? snapshots = null, object? scope = null)
    {
        if (store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2 } ||
            store.In[1] is not { Op: Op.Load, Dead: false, Aux: null, Type: VT.I64, In.Length: 1 } load ||
            statements.Count is < 1 or > 8 || statements.Any(s => s is not HAssign)) return null;
        Write[] writes = statements.Cast<HAssign>().Select(assignment =>
        {
            LoadedPartSnapshot? snapshot = null;
            if (assignment.Value is HLocal local && snapshots != null)
                snapshots.TryGetValue(local.Variable, out snapshot);
            return new Write(assignment, assignment.Target, assignment.Value) { Snapshot = snapshot };
        }).ToArray();
        var lane = new Lane(store, store.In[0], load, load.In[0], writes)
            { HirBlock = current, SnapshotScope = scope };
        // A present but stale record never falls back to treating the snapshot as a frame root.
        foreach (Write write in writes)
            if (!ManagedAggregateSnapshotCopyProof.TrySource(lane, write, out _)) return null;
        return lane;
    }

    internal static Witness? Record(Lane low, Lane high, Node receiver, Node stack, int sourceOffset,
        HField target, HArg owner, HLocal source, LayoutCalculator layouts, SigFactory sigs, int pointerSize, IReadOnlyList<Block> nativeBlocks)
    {
        if (target.Type == null || owner.Type == null) return null;
        var proof = new Witness(low, high, receiver, stack, sourceOffset, target, owner, source,
            source.Variable, owner.Type, target.Type, layouts, sigs, pointerSize, nativeBlocks);
        return Validate(proof, out _, out _) ? proof : null;
    }

    internal static bool CanElide(Witness proof, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(proof, out Block? block, out HashSet<long> references) ||
            !ManagedAggregateSnapshotCopyProof.Validate([proof.Low, proof.High], current) || address == null ||
            call.Dead || call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, proof.Receiver, out long offset) || !references.Contains(offset)) return false;
        Write[] writes = [.. proof.Low.Writes, .. proof.High.Writes];
        if (current.Statements.Count < writes.Length) return false;
        for (int i = 0; i < writes.Length; i++)
            if (!ReferenceEquals(current.Statements[current.Statements.Count - writes.Length + i], writes[i].Assignment)) return false;
        Block native = block!;
        foreach (Node node in proof.NativeBlocks.SelectMany(b => b.Nodes))
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node)) return false;
        int last = native.Nodes.IndexOf(proof.High.Store), after = native.Nodes.IndexOf(call);
        if (after <= last) return false;
        for (int i = last + 1; i < after; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out HashSet<long> references)
    {
        block = null; references = [];
        // This first rule is exactly two complete 8-byte lanes. Larger or partial copies
        // retain their diagnostics until their complete native extent is independently proved.
        if (p.PointerSize != 8 || p.SourceOffset >= 0 || (long)p.SourceOffset + 16 > 0 ||
            p.Receiver is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            ReferenceEquals(p.Receiver, p.Stack) || p.Owner.Index != -1 ||
            p.OwnerType is not TypeDefSig { Definition: { IsValueType: true, GenericParameters.Length: 0 } owner } ||
            !Same(p.Owner.Type, p.OwnerType) || !ReferenceEquals(p.Target.Object, p.Owner) ||
            !Same(p.Target.Type, p.Type) || !ReferenceEquals(p.Source.Variable, p.Variable) ||
            !Same(p.Source.Type, p.Type) || !Same(p.Variable.Type, p.Type) ||
            p.Type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false, GenericParameters.Length: 0 } } ||
            !ExactField(p.Target, p.OwnerType, p.Layouts, p.Sigs, out FieldSlot targetSlot) || targetSlot.Size != 16 ||
            (owner.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        TypeLayout ownerLayout = p.Layouts.Of(p.OwnerType);
        if (!ownerLayout.Known || targetSlot.Offset < 0 || targetSlot.Offset > ownerLayout.Size - 16 ||
            ownerLayout.Fields.Length != owner.Fields.Count(f => !f.IsStatic) ||
            ownerLayout.Fields.Any(f => f.Field.IsStatic || !ReferenceEquals(f.Field.DeclaringType, owner) ||
                !owner.Fields.Contains(f.Field) || f.Offset != f.Field.Offset - 16 ||
                !Same(f.Type, f.Field.Type) || !Closed(f.Type) || !p.Layouts.SizeOf(f.Type).Known ||
                p.Layouts.SizeOf(f.Type).Size != f.Size)) return false;
        var leaves = new List<Leaf>();
        if (!Layout(p.Type, 16, 0, [], p, leaves, 0) || !leaves.Any(f => f.Reference)) return false;
        foreach (Leaf leaf in leaves.Where(l => l.Reference)) references.Add(targetSlot.Offset + leaf.Offset);

        Lane[] lanes = [p.Low, p.High];
        for (int i = 0; i < lanes.Length; i++)
        {
            Lane lane = lanes[i];
            if (lane.Store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } b } ||
                lane.Load is not { Op: Op.Load, Dead: false, Aux: null, Type: VT.I64, In.Length: 1 } ||
                !ReferenceEquals(lane.Store.In[0], lane.Address) || !ReferenceEquals(lane.Store.In[1], lane.Load) ||
                !ReferenceEquals(lane.Load.In[0], lane.From) || !ReferenceEquals(lane.Load.Block, b) ||
                !At(lane.Address, p.Receiver, out long to) || to != targetSlot.Offset + i * 8L ||
                !At(lane.From, p.Stack, out long from) || from != p.SourceOffset + i * 8L) return false;
            block ??= b;
            if (!ReferenceEquals(block, b) || lane.Writes.Length is < 1 or > 8) return false;
        }
        Block native = block!;
        if (!p.NativeBlocks.Contains(native)) return false;
        int l0 = native.Nodes.IndexOf(p.Low.Load), l1 = native.Nodes.IndexOf(p.High.Load);
        int s0 = native.Nodes.IndexOf(p.Low.Store), s1 = native.Nodes.IndexOf(p.High.Store);
        if (l0 < 0 || l1 <= l0 || s0 <= l1 || s1 <= s0) return false;
        var members = new HashSet<Node> { p.Low.Load, p.High.Load, p.Low.Store, p.High.Store };
        for (int i = l0; i <= s1; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect && !members.Contains(native.Nodes[i])) return false;

        if (!ManagedAggregateSnapshotCopyProof.Validate(lanes)) return false;
        var written = new HashSet<int>();
        for (int laneIndex = 0; laneIndex < lanes.Length; laneIndex++)
            foreach (Write write in lanes[laneIndex].Writes)
            {
                if (!ReferenceEquals(write.Assignment.Target, write.Target) || !ReferenceEquals(write.Assignment.Value, write.Value) ||
                    !Path(write.Target, p.Target, p, out FieldDef[] targetPath) ||
                    !ManagedAggregateSnapshotCopyProof.TrySource(lanes[laneIndex], write, out HExpr source) ||
                    !Path(source, p.Source, p, out FieldDef[] sourcePath) ||
                    !targetPath.SequenceEqual(sourcePath)) return false;
                int index = leaves.FindIndex(f => f.Path.SequenceEqual(targetPath));
                if (index < 0 || !written.Add(index)) return false;
                Leaf leaf = leaves[index];
                if (leaf.Offset < laneIndex * 8 || leaf.Offset + leaf.Size > (laneIndex + 1) * 8 ||
                    !Same(write.Target.Type, leaf.Type) || !Same(write.Value.Type, leaf.Type) ||
                    !ManagedAggregateSnapshotCopyProof.MatchesLeaf(lanes[laneIndex], write,
                        leaf.Offset - laneIndex * 8, leaf.Size)) return false;
            }
        return written.Count == leaves.Count;
    }

    private static bool Path(HExpr expression, HExpr root, Witness p, out FieldDef[] path)
    {
        var fields = new List<FieldDef>();
        for (int depth = 0; depth < 12; depth++)
        {
            if (SameLocation(expression, root)) { fields.Reverse(); path = fields.ToArray(); return true; }
            if (expression is not HField { Object: { } owner } field || owner.Type == null ||
                !ExactField(field, owner.Type, p.Layouts, p.Sigs, out _)) break;
            fields.Add(field.Field); expression = owner;
        }
        path = []; return false;
    }

    private static bool SameLocation(HExpr a, HExpr b) => a switch
    {
        HLocal x when b is HLocal y => ReferenceEquals(x.Variable, y.Variable) && Same(x.Type, x.Variable.Type) &&
            Same(y.Type, y.Variable.Type),
        HArg x when b is HArg y => x.Index == y.Index && Same(x.Type, y.Type),
        HField x when b is HField y => ReferenceEquals(x.Field, y.Field) && Same(x.Type, y.Type) &&
            ((x.DeclaringType == null && y.DeclaringType == null) || Same(x.DeclaringType, y.DeclaringType)) &&
            x.Object != null && y.Object != null && SameLocation(x.Object, y.Object),
        _ => false,
    };

    private static bool ExactField(HField field, TypeSig owner, LayoutCalculator layouts, SigFactory sigs, out FieldSlot slot)
    {
        slot = default;
        if (owner is not TypeDefSig { Definition: { IsValueType: true, GenericParameters.Length: 0 } definition } ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout || field.Field.IsStatic ||
            !ReferenceEquals(field.Field.DeclaringType, definition) || !definition.Fields.Contains(field.Field) ||
            field.Object == null || !Same(field.Object.Type, owner) ||
            field.DeclaringType != null && !Same(field.DeclaringType, owner) || !Same(field.Type, field.Field.Type)) return false;
        TypeLayout layout = layouts.Of(owner);
        if (!layout.Known) return false;
        FieldSlot[] matches = layout.Fields.Where(f => ReferenceEquals(f.Field, field.Field)).ToArray();
        if (matches.Length != 1) return false;
        slot = matches[0];
        FieldSlot selected = slot;
        return selected.Offset == field.Field.Offset - 16 && slot.Offset >= 0 && slot.Size > 0 &&
            slot.Offset <= layout.Size - slot.Size && Same(slot.Type, field.Type) &&
            Same(slot.Type, sigs.Substitute(field.Field.Type, [], [])) &&
            layout.Fields.All(f => ReferenceEquals(f.Field, field.Field) ||
                f.Offset >= selected.Offset + selected.Size || f.Offset + f.Size <= selected.Offset);
    }

    private static bool Layout(TypeSig type, int size, int at, FieldDef[] path, Witness p, List<Leaf> leaves, int depth)
    {
        if (depth >= 12 || !Closed(type) || !p.Layouts.SizeOf(type).Known || p.Layouts.SizeOf(type).Size != size) return false;
        bool reference = type is PrimitiveSig { Element: Il2CppTypeEnum.Object or Il2CppTypeEnum.String } ||
            type is SzArraySig or ArraySig || type.Definition is { IsValueType: false };
        if (reference)
        {
            if (size != 8 || at % 8 != 0) return false;
            leaves.Add(new(path, type, at, size, true)); return true;
        }
        if (type is PrimitiveSig primitive)
        {
            if (primitive.Element is not (Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or
                Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8)) return false;
            leaves.Add(new(path, type, at, size, false)); return true;
        }
        if (type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false, GenericParameters.Length: 0 } definition } ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        TypeLayout layout = p.Layouts.Of(type);
        if (!layout.Known || layout.Size != size || layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        int end = 0; var seen = new HashSet<FieldDef>();
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(field.Field) || !seen.Add(field.Field) ||
                field.Offset < end || field.Size <= 0 || field.Offset > size - field.Size ||
                field.Offset != field.Field.Offset - 16 || !Same(field.Type, field.Field.Type) ||
                !Layout(field.Type, field.Size, at + field.Offset, [.. path, field.Field], p, leaves, depth + 1)) return false;
            end = field.Offset + field.Size;
        }
        return true;
    }

    private static bool Closed(TypeSig type, int depth = 0) => depth < 12 && (type switch
    {
        PrimitiveSig => true,
        TypeDefSig named => named.Definition.GenericParameters.Length == 0,
        GenericInstSig generic => generic.Arguments.Length > 0 && generic.Arguments.Length == generic.Definition.GenericParameters.Length &&
            generic.Arguments.All(a => Closed(a, depth + 1)),
        SzArraySig array => Closed(array.ElementType, depth + 1),
        ArraySig array => Closed(array.ElementType, depth + 1),
        _ => false,
    });
    private static bool Same(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
    private static bool At(Node address, Node expected, out long offset) =>
        ManagedZeroFillBarrierProof.TryAddress(address, out Node root, out offset) && ReferenceEquals(root, expected);
}
