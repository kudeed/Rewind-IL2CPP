using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The exact x0/x1 result of an already retained managed call is stored into closed
/// stack value storage. Its two existing typed field assignments retain the complete
/// reference and 16-bit payload. Only the following mark of that reference may be
/// consumed. This rule neither creates a value nor changes native or managed stores.
/// </summary>
internal static partial class ManagedPairedReturnStoreBarrierProof
{
    // The source and layout checks are common to the original frame rule and
    // the separately proved original value-this field destination.
    internal abstract record ValueEvidence(Node Producer, HAssign Produced, HCall Invocation,
        HVar Snapshot, TypeSig Type, MethodAbi Abi, LayoutCalculator Layouts,
        SigFactory Sigs, IReadOnlyList<Block> Blocks);

    internal sealed record Evidence(Node Producer, HAssign Produced, HCall Invocation,
        HVar Snapshot, TypeSig Type, MethodAbi Abi, Node LowStore, Node HighStore,
        HAssign LowWrite, HAssign HighWrite, HLocal Owner, Node Stack, int FrameOffset,
        LayoutCalculator Layouts, SigFactory Sigs, IReadOnlyList<Block> Blocks)
        : ValueEvidence(Producer, Produced, Invocation, Snapshot, Type, Abi, Layouts, Sigs, Blocks);

    // This is a bounded lookup, not a search through intervening memory effects.
    // The full ordering and source checks are repeated by CanElide.
    internal static bool FindStores(Node call, out Node? low, out Node? high)
    {
        low = high = null;
        if (call.Block is not { } block) return false;
        int at = block.Nodes.IndexOf(call);
        if (at < 0) return false;
        for (int i = at - 1, count = 0; i >= 0 && count++ < 32; i--)
        {
            Node n = block.Nodes[i];
            if (n.Dead || !n.IsEffect && n.Op != Op.Load) continue;
            if (n is not { Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2 } ||
                n.In[1] is not { Op: Op.Proj, Type: VT.I64, Dead: false, In.Length: 1 }) return false;
            if (high == null) high = n;
            else { low = n; return true; }
        }
        return false;
    }

    internal static bool CanElide(Evidence p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (address == null || !ValueLayout(p, out FieldSlot reference, out FieldSlot payload) ||
            !Producer(p, out Block? block) ||
            p.LowWrite.Target is not HField lowTarget || p.HighWrite.Target is not HField highTarget ||
            lowTarget.Object is not { } container || highTarget.Object is not { } highContainer ||
            !SameLocation(container, highContainer) || !Same(container.Type, p.Type) ||
            !Field(lowTarget, reference, container, p.Type) || !Field(highTarget, payload, highContainer, p.Type) ||
            !Source(p.LowWrite.Value, reference, p, payload: false) ||
            !Source(p.HighWrite.Value, payload, p, payload: true) ||
            !TargetOffset(container, p, out long withinOwner, out int ownerSize) ||
            p.FrameOffset >= 0 || (long)p.FrameOffset + ownerSize > 0 ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            !Store(p.LowStore, p, block!, CallResult.IntReturn, p.FrameOffset + withinOwner) ||
            !Store(p.HighStore, p, block!, CallResult.IntReturn2, p.FrameOffset + withinOwner + 8) ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.Stack, out long marked) || marked != p.FrameOffset + withinOwner || marked % 8 != 0)
            return false;

        // These are the original statements, including the one evaluation of the
        // managed producer. A merged, rewritten, partial, or moved store cannot witness.
        int h = current.Statements.Count;
        if (h < 3 || !ReferenceEquals(current.Statements[h - 3], p.Produced) ||
            !ReferenceEquals(current.Statements[h - 2], p.LowWrite) ||
            !ReferenceEquals(current.Statements[h - 1], p.HighWrite) ||
            p.Produced.Address != p.Producer.Addr || p.LowWrite.Address != p.LowStore.Addr ||
            p.HighWrite.Address != p.HighStore.Addr) return false;

        foreach (Node n in p.Blocks.SelectMany(b => b.Nodes))
            if (!n.Dead && n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], call) && used(n))
                return false;
        int producer = block!.Nodes.IndexOf(p.Producer), low = block.Nodes.IndexOf(p.LowStore),
            high = block.Nodes.IndexOf(p.HighStore), after = block.Nodes.IndexOf(call);
        if (producer < 0 || low <= producer || high <= low || after <= high) return false;
        for (int i = producer + 1; i < after; i++)
        {
            Node n = block.Nodes[i];
            if (n.Dead || ReferenceEquals(n, p.LowStore) || ReferenceEquals(n, p.HighStore)) continue;
            if (n.IsEffect || n.Op is Op.Load or Op.Call or Op.TailCall) return false;
        }
        return true;
    }

    private static bool Producer(ValueEvidence p, out Block? block)
    {
        block = null;
        if (p.Producer is not { Op: Op.Call, Type: VT.None, Dead: false, Block: { } native } ||
            p.Producer.Aux is not CallInfo { Intrinsic: null, NoReturn: false } || !p.Blocks.Contains(native) ||
            !ReferenceEquals(p.Produced.Value, p.Invocation) ||
            p.Produced.Target is not HLocal result || !ReferenceEquals(result.Variable, p.Snapshot) ||
            !p.Snapshot.AddressTaken || !Same(result.Type, p.Type) || !Same(p.Snapshot.Type, p.Type) ||
            !Same(p.Invocation.Type, p.Type) || !p.Abi.Known ||
            p.Abi.Return != ReturnKind.StructInRegisterPair || p.Abi.ReturnSize != 16 ||
            !Same(p.Abi.ReturnType, p.Type) || p.Abi.UsesFullySharedRuntime || p.Abi.UsesFullySharedReturnBuffer)
            return false;
        TypeSig[] arguments = p.Invocation.DeclaringType is GenericInstSig generic ? generic.Arguments : [];
        if (!Same(p.Sigs.Substitute(p.Invocation.Method.ReturnType, arguments, p.Invocation.MethodArguments), p.Type))
            return false;
        block = native;
        return true;
    }

    private static bool Store(Node store, Evidence p, Block block, int lane, long at) =>
        store is { Op: Op.Store, Type: VT.None, Aux: null, Dead: false, In.Length: 2 } &&
        ReferenceEquals(store.Block, block) && store.In[0].Type == VT.I64 &&
        store.In[1] is { Op: Op.Proj, Type: VT.I64, Dead: false, In.Length: 1 } projection &&
        projection.Imm == lane && ReferenceEquals(projection.In[0], p.Producer) &&
        ReferenceEquals(projection.Block, block) &&
        At(store.In[0], p.Stack, out long actual) && actual == at;

    private static bool ValueLayout(ValueEvidence p, out FieldSlot reference, out FieldSlot payload)
    {
        reference = payload = default!;
        if (p.Type is not TypeDefSig || !Layout(p.Type, p, out TypeLayout? layout) ||
            layout is not { Size: 16, Align: 8, DataSize: 10, Fields.Length: 2 })
            return false;
        FieldSlot[] fields = layout.Fields.OrderBy(f => f.Offset).ToArray();
        reference = fields[0]; payload = fields[1];
        return reference.Offset == 0 && reference.Size == 8 && ReferenceType(reference.Type) &&
            payload.Offset == 8 && payload.Size == 2 &&
            payload.Type is PrimitiveSig { Element: Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 };
    }

    private static bool Source(HExpr expression, FieldSlot slot, ValueEvidence p, bool payload)
    {
        for (int depth = 0; payload && expression is HConv conversion && depth < 8; depth++)
        {
            // These conversions retain all low sixteen bits. Byte conversions,
            // arithmetic, overflow checks and reference/numeric retags are rejected.
            if (conversion.Kind is not (HConvKind.I2 or HConvKind.U2 or HConvKind.I4 or
                HConvKind.U4 or HConvKind.I8 or HConvKind.U8)) return false;
            expression = conversion.Operand;
        }
        return expression is HField { Object: HLocal local } field &&
            ReferenceEquals(local.Variable, p.Snapshot) && Same(local.Type, p.Type) &&
            Field(field, slot, local, p.Type);
    }

    private static bool Field(HField field, FieldSlot slot, HExpr owner, TypeSig ownerType) =>
        ReferenceEquals(field.Object, owner) && ReferenceEquals(field.Field, slot.Field) &&
        Same(field.Type, slot.Type) && Same(owner.Type, ownerType) &&
        Same(field.DeclaringType, ownerType);

    private static bool TargetOffset(HExpr container, Evidence p, out long offset, out int ownerSize)
    {
        offset = 0; ownerSize = 0;
        if (!p.Owner.Variable.AddressTaken || !Same(p.Owner.Type, p.Owner.Variable.Type) ||
            !Layout(p.Owner.Variable.Type, p, out TypeLayout? ownerLayout)) return false;
        ownerSize = ownerLayout!.Size;
        HExpr current = container;
        for (int depth = 0; depth < 12; depth++)
        {
            if (current is HLocal local && ReferenceEquals(local.Variable, p.Owner.Variable) &&
                Same(local.Type, p.Owner.Type))
                return offset >= 0 && offset <= ownerSize - 16;
            if (current is not HField { Object: { Type: { } type } parent, Type: { } fieldType } field ||
                !Layout(type, p, out TypeLayout? layout) || field.Field.IsStatic ||
                !ReferenceEquals(field.Field.DeclaringType, type.Definition) ||
                field.DeclaringType != null && !Same(field.DeclaringType, type) ||
                type is GenericInstSig && !Same(field.DeclaringType, type)) return false;
            FieldSlot[] matches = layout!.Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
            if (matches.Length != 1 || !Same(matches[0].Type, fieldType)) return false;
            offset += matches[0].Offset;
            current = parent;
        }
        return false;
    }

    // Validate each complete inline owner against the original field identities and
    // offsets. Explicit layouts, unknown layouts, overlaps and open types fail closed.
    private static bool Layout(TypeSig type, ValueEvidence p, out TypeLayout? result)
    {
        result = null;
        TypeDef? definition = type.Definition;
        if (definition is not { IsValueType: true, IsEnum: false } || !Closed(type) ||
            type is not (TypeDefSig or GenericInstSig) ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        TypeLayout layout = p.Layouts.Of(type);
        if (!layout.Known || layout.Size <= 0 || layout.Size > 4096 ||
            layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        int end = 0; var seen = new HashSet<FieldDef>();
        TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
        foreach (FieldSlot slot in layout.Fields.OrderBy(f => f.Offset))
        {
            var size = p.Layouts.SizeOf(slot.Type);
            if (slot.Field.IsStatic || !ReferenceEquals(slot.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(slot.Field) || !seen.Add(slot.Field) || !Closed(slot.Type) ||
                !Same(slot.Type, p.Sigs.Substitute(slot.Field.Type, arguments, [])) ||
                !size.Known || size.Size != slot.Size || slot.Size <= 0 || slot.Offset < end ||
                slot.Offset > layout.Size - slot.Size ||
                type is TypeDefSig && slot.Offset != slot.Field.Offset - 16) return false;
            end = slot.Offset + slot.Size;
        }
        result = layout;
        return true;
    }

    private static bool Closed(TypeSig type, int depth = 0) => depth < 12 && (type switch
    {
        PrimitiveSig p => p.Element is not (Il2CppTypeEnum.Void or Il2CppTypeEnum.TypedByRef),
        TypeDefSig d => d.Definition.GenericParameters.Length == 0,
        GenericInstSig g => g.Arguments.Length != 0 && g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => Closed(a, depth + 1)),
        SzArraySig a => Closed(a.ElementType, depth + 1),
        ArraySig a => Closed(a.ElementType, depth + 1),
        _ => false,
    });
    private static bool SameLocation(HExpr a, HExpr b) => (a, b) switch
    {
        (HLocal x, HLocal y) => ReferenceEquals(x.Variable, y.Variable) &&
            Same(x.Type, x.Variable.Type) && Same(y.Type, y.Variable.Type),
        (HField x, HField y) => ReferenceEquals(x.Field, y.Field) && Same(x.Type, y.Type) &&
            (x.DeclaringType == null && y.DeclaringType == null || Same(x.DeclaringType, y.DeclaringType)) &&
            x.Object != null && y.Object != null && SameLocation(x.Object, y.Object),
        _ => false,
    };
    private static bool ReferenceType(TypeSig type) => type is
        PrimitiveSig { Element: Il2CppTypeEnum.Object or Il2CppTypeEnum.String } or SzArraySig or ArraySig ||
        type.Definition is { IsValueType: false };
    private static bool Same(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
    private static bool At(Node address, Node expected, out long offset) =>
        ManagedZeroFillBarrierProof.TryAddress(address, out Node root, out offset) && ReferenceEquals(root, expected);
}
