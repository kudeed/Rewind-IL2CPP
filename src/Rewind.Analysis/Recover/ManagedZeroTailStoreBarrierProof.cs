using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// One exact 16-byte stack value receives a reference word followed by a zero
/// word. All existing field assignments, including bool/enum fields in the
/// second word, remain in place. Only the next proved mark-only helper can be
/// consumed. Padding is not a field and no source or store is synthesized.
/// </summary>
internal static class ManagedZeroTailStoreBarrierProof
{
    internal sealed record Evidence(Node LowStore, Node ZeroStore, HAssign ReferenceWrite,
        HAssign[] TailWrites, HExpr SourceBinding, HLocal Owner, Node Stack, int FrameOffset,
        LayoutCalculator Layouts, IReadOnlyList<Block> Blocks, int PointerSize);

    internal static bool FindStores(Node call, out Node? low, out Node? zero)
    {
        low = zero = null;
        if (call.Block is not { } block) return false;
        int at = block.Nodes.IndexOf(call);
        if (at < 0) return false;
        for (int i = at - 1, budget = 0; i >= 0 && budget++ < 32; i--)
        {
            Node n = block.Nodes[i];
            if (n.Dead || !n.IsEffect) continue;
            if (n is not { Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2 } ||
                n.In[1] is not { Type: VT.I64, Dead: false }) return false;
            if (zero == null)
            {
                if (n.In[1] is not { Op: Op.Const, In.Length: 0, UImm: 0 }) return false;
                zero = n;
            }
            else { low = n; return true; }
        }
        return false;
    }

    internal static bool CanElide(Evidence p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (p.PointerSize != 8 || address == null ||
            !Layout(p.Owner.Variable.Type, p.Layouts, out FieldSlot[] fields) ||
            !p.Owner.Variable.AddressTaken || !Same(p.Owner.Type, p.Owner.Variable.Type) ||
            p.FrameOffset >= 0 || p.FrameOffset % 8 != 0 || (long)p.FrameOffset + 16 > 0 ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            !FindStores(call, out Node? low, out Node? zero) ||
            !ReferenceEquals(low, p.LowStore) || !ReferenceEquals(zero, p.ZeroStore) ||
            call.Block is not { } block || !p.Blocks.Contains(block) ||
            !Store(p.LowStore, block, p.Stack, p.FrameOffset) ||
            !Store(p.ZeroStore, block, p.Stack, p.FrameOffset + 8) ||
            p.LowStore.Addr == 0 || p.LowStore.Addr != p.ZeroStore.Addr ||
            p.ZeroStore.In[1] is not { Op: Op.Const, Type: VT.I64, In.Length: 0, UImm: 0 } ||
            p.ReferenceWrite.Address != p.LowStore.Addr ||
            !Target(p.ReferenceWrite.Target, fields[0], p.Owner) ||
            !Source(p, fields[0].Type) || p.TailWrites.Length != fields.Length - 1 ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.Stack, out long marked) || marked != p.FrameOffset) return false;

        int h = current.Statements.Count - fields.Length;
        if (h < 0 || !ReferenceEquals(current.Statements[h], p.ReferenceWrite)) return false;
        for (int i = 0; i < p.TailWrites.Length; i++)
        {
            HAssign write = p.TailWrites[i]; FieldSlot slot = fields[i + 1];
            if (!ReferenceEquals(current.Statements[h + i + 1], write) ||
                write.Address != p.ZeroStore.Addr || !Target(write.Target, slot, p.Owner) ||
                write.Value is not HConst value || !Same(value.Type, slot.Type) ||
                !(slot.Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean }
                    ? value.Value is false : value.Value is int and 0)) return false;
        }
        foreach (Node n in p.Blocks.SelectMany(b => b.Nodes))
            if (!n.Dead && n.Op == Op.Proj && n.In.Length == 1 &&
                ReferenceEquals(n.In[0], call) && used(n)) return false;
        int before = block.Nodes.IndexOf(p.LowStore), after = block.Nodes.IndexOf(call);
        int high = block.Nodes.IndexOf(p.ZeroStore);
        if (before < 0 || high <= before || after <= high) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect &&
                !ReferenceEquals(block.Nodes[i], p.ZeroStore)) return false;
        return true;
    }

    // Full original field metadata is compared with the cached layout, including
    // the bool at byte 12 of some messages. Only trailing/inter-field padding is
    // absent from HIR; the native eight-byte zero store remains in the evidence.
    internal static bool Layout(TypeSig type, LayoutCalculator layouts, out FieldSlot[] fields)
    {
        fields = [];
        if (type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false,
                IsByRefLike: false, GenericParameters.Length: 0 } definition } ||
            !ReferenceEquals(definition.Sig, type) ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout ||
            definition.PackingSize != 0 || !definition.PackingSizeIsDefault || !definition.ClassSizeIsDefault ||
            definition.Sizes.InstanceSize != 32 || definition.Sizes.NativeSize is not (-1 or 16)) return false;
        TypeLayout layout = layouts.Of(type);
        if (!layout.Known || layout.Size != 16 || layout.Align != 8 ||
            layout.Fields.Length is < 2 or > 3 ||
            layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        FieldSlot[] ordered = layout.Fields.OrderBy(f => f.Offset).ToArray();
        var seen = new HashSet<FieldDef>(); int end = 0;
        for (int i = 0; i < ordered.Length; i++)
        {
            FieldSlot slot = ordered[i];
            int expected = i == 0 ? ReferenceType(slot.Type) ? 8 : 0 : ScalarSize(slot.Type);
            var size = layouts.SizeOf(slot.Type);
            if (expected == 0 || !size.Known || size.Size != expected || slot.Size != expected ||
                slot.Field.IsStatic || !ReferenceEquals(slot.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(slot.Field) || !seen.Add(slot.Field) ||
                !Same(slot.Field.Type, slot.Type) || slot.Offset != slot.Field.Offset - 16 ||
                slot.Offset < end || slot.Offset > 16 - slot.Size ||
                (i == 0 ? slot.Offset != 0 : slot.Offset < 8)) return false;
            end = slot.Offset + slot.Size;
        }
        if (layout.DataSize != end) return false;
        fields = ordered; return true;
    }

    private static int ScalarSize(TypeSig type)
    {
        if (type is PrimitiveSig p)
            return p.Element == Il2CppTypeEnum.Boolean ? 1 :
                p.Element is Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 ? 4 : 0;
        if (type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: true,
                IsByRefLike: false, GenericParameters.Length: 0 } definition } ||
            !ReferenceEquals(definition.Sig, type) ||
            definition.EnumUnderlyingType is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 } underlying)
            return 0;
        FieldDef[] instance = definition.Fields.Where(f => !f.IsStatic).ToArray();
        return instance.Length == 1 && ReferenceEquals(instance[0].DeclaringType, definition) &&
            instance[0].Offset == 16 && Same(instance[0].Type, underlying) ? 4 : 0;
    }

    private static bool Source(Evidence p, TypeSig expected)
    {
        Node source = p.LowStore.In[1]; HExpr value = p.ReferenceWrite.Value;
        // Removing the barrier may let DeadStores remove this private frame and
        // HirCleanup remove a source capture. Admit only original non-reading
        // producers. In particular, neither a deferred HField nor a captured
        // HLocal from Op.Load is safe merely because the current store remains.
        if (source is not { Type: VT.I64, Dead: false, In.Length: 0 } ||
            source.Op is not (Op.Param or Op.SlotValue) ||
            !ManagedRetainedReferenceStoreBarrierProof.SameExpression(value, p.SourceBinding) ||
            !Assignable(value.Type, expected)) return false;
        return value switch
        {
            HArg => source.Op == Op.Param,
            HConst { Value: string, Type: PrimitiveSig { Element: Il2CppTypeEnum.String } } =>
                source.Op == Op.SlotValue,
            HLocal local when Same(local.Type, local.Variable.Type) =>
                source.Op == Op.Param || source.Op == Op.SlotValue &&
                    local.Type is PrimitiveSig { Element: Il2CppTypeEnum.String },
            _ => false,
        };
    }

    private static bool Assignable(TypeSig? source, TypeSig target)
    {
        if (!ReferenceType(source) || !ReferenceType(target)) return false;
        if (Same(source, target)) return true;
        var seen = new HashSet<TypeDef>();
        for (int i = 0; i < 16 && OrdinaryClass(source); i++)
        {
            TypeDef definition = source!.Definition!;
            if (!seen.Add(definition)) return false;
            source = definition.BaseType;
            if (Same(source, target)) return OrdinaryClass(target);
        }
        return false;
    }

    private static bool ReferenceType(TypeSig? type) =>
        type is PrimitiveSig { Element: Il2CppTypeEnum.String } || OrdinaryClass(type);

    private static bool OrdinaryClass(TypeSig? type) =>
        type is TypeDefSig { Definition: { IsValueType: false, IsInterface: false,
            IsByRefLike: false, GenericParameters.Length: 0 } definition } &&
        ReferenceEquals(definition.Sig, type) && (definition.Flags & 0x5000) == 0 &&
        (definition.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout;

    private static bool Target(HExpr expression, FieldSlot slot, HLocal owner) =>
        expression is HField { Object: HLocal local } field &&
        ReferenceEquals(local.Variable, owner.Variable) &&
        Same(local.Type, owner.Type) && Same(local.Variable.Type, owner.Type) &&
        ReferenceEquals(field.Field, slot.Field) && Same(field.Type, slot.Type) &&
        (field.DeclaringType == null || Same(field.DeclaringType, owner.Type));

    private static bool Store(Node store, Block block, Node stack, long offset) =>
        store is { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } &&
        ReferenceEquals(store.Block, block) && store.In[0].Type == VT.I64 &&
        store.In[1] is { Type: VT.I64, Dead: false } &&
        At(store.In[0], stack, out long actual) && actual == offset;

    private static bool Same(TypeSig? a, TypeSig? b) => a != null && ReferenceEquals(a, b);
    private static bool At(Node address, Node expected, out long offset) =>
        ManagedZeroFillBarrierProof.TryAddress(address, out Node root, out offset) && ReferenceEquals(root, expected);
}
