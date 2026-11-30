using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained reference field store inside exact closed value storage performs its own
/// managed GC write. The native address, generic substitutions, source snapshot, and every
/// inline field offset must agree. Reference-valued owner reloads are deliberately excluded.
/// </summary>
internal static class ManagedClosedFieldStoreBarrierProof
{
    internal sealed record Link(HField Expression, HExpr Owner, FieldDef Field, TypeSig OwnerType,
        TypeSig FieldType, TypeSig? Annotation, int Offset, int Size);
    internal sealed record Witness(Node Store, Node Address, Node StoredValue, HAssign Assignment,
        HField Target, HExpr Value, HExpr NativeValueBinding, TypeSig SourceType,
        HVar? SourceVariable, int SourceArgumentIndex, bool NullSource, HExpr Root, TypeSig RootType,
        Node NativeRoot, long RootOffset, HVar? Variable, LayoutCalculator Layouts, SigFactory Sigs,
        IReadOnlyList<Block> Blocks, Link[] Links, long FieldOffset);

    internal static Witness? Record(Node store, HAssign assignment, HExpr valueBinding,
        HExpr root, Node nativeRoot, long rootOffset, LayoutCalculator layouts, SigFactory sigs,
        int pointerSize, IReadOnlyList<Block> blocks)
    {
        if (pointerSize != 8 || store.In.Length != 2 || assignment.Target is not HField target ||
            root.Type == null || !ReferenceType(target.Type) ||
            !StableValue(assignment.Value, valueBinding) ||
            !Path(target, root, layouts, sigs, out Link[] links, out long offset)) return null;
        var proof = new Witness(store, store.In[0], store.In[1], assignment, target, assignment.Value,
            valueBinding, assignment.Value.Type!, (assignment.Value as HLocal)?.Variable,
            (assignment.Value as HArg)?.Index ?? int.MinValue, assignment.Value is HConst { Value: null },
            root, root.Type, nativeRoot, rootOffset, (root as HLocal)?.Variable,
            layouts, sigs, blocks, links, offset);
        return Validate(proof, out _) ? proof : null;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!Validate(p, out Block? block) || address == null ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], p.Assignment) ||
            call.Dead || call.Type != VT.None || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.NativeRoot, out long marked) || marked != p.RootOffset + p.FieldOffset) return false;
        foreach (Node node in p.Blocks.SelectMany(b => b.Nodes))
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node))
                return false;
        int before = block!.Nodes.IndexOf(p.Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block)
    {
        block = null;
        if (p.Store is not { Op: Op.Store, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
            !p.Blocks.Contains(native) || native.Nodes.IndexOf(p.Store) < 0 ||
            !ReferenceEquals(p.Store.In[0], p.Address) || !ReferenceEquals(p.Store.In[1], p.StoredValue) ||
            p.Address.Type != VT.I64 || p.StoredValue.Type != VT.I64 || p.StoredValue.Dead ||
            p.StoredValue.Op == Op.Undef || !ReferenceEquals(p.Assignment.Target, p.Target) ||
            !ReferenceEquals(p.Assignment.Value, p.Value) || !ReferenceType(p.Target.Type) ||
            !StableValue(p.Value, p.NativeValueBinding) || !Same(p.Value.Type, p.SourceType) ||
            !ReferenceEquals((p.Value as HLocal)?.Variable, p.SourceVariable) ||
            ((p.Value as HArg)?.Index ?? int.MinValue) != p.SourceArgumentIndex ||
            (p.Value is HConst { Value: null }) != p.NullSource ||
            !(p.Value is HConst { Value: null } ? p.StoredValue is { Op: Op.Const, In.Length: 0, UImm: 0 } :
                Same(p.Value.Type, p.Target.Type)) ||
            p.NativeRoot is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
            !Same(p.Root.Type, p.RootType) || !Layout(p.RootType, p.Layouts, p.Sigs, out TypeLayout? rootLayout) ||
            !Path(p.Target, p.Root, p.Layouts, p.Sigs, out Link[] links, out long offset) ||
            offset != p.FieldOffset || !p.Links.SequenceEqual(links) ||
            offset < 0 || offset > rootLayout!.Size - 8 || (p.RootOffset + offset) % 8 != 0 ||
            !At(p.Address, p.NativeRoot, out long storedAt) || storedAt != p.RootOffset + offset) return false;
        if (p.Root is HArg argument)
        {
            if (argument.Index != -1 || p.RootOffset != 0 || p.Variable != null) return false;
        }
        else if (p.Root is HLocal local)
        {
            if (!ReferenceEquals(local.Variable, p.Variable) || !local.Variable.AddressTaken ||
                !Same(local.Variable.Type, p.RootType) || p.RootOffset >= 0 ||
                p.RootOffset + rootLayout.Size > 0) return false;
        }
        else return false;
        block = native; return true;
    }

    // Only an already materialized source or exact null is a stable snapshot. No Eval,
    // ValueFor, inferred cast, deferred field read, new call, or typed opaque is admitted.
    internal static bool StableValue(HExpr value, HExpr binding) => (value, binding) switch
    {
        (HArg a, HArg b) => a.Index == b.Index && ReferenceType(a.Type) && Same(a.Type, b.Type),
        (HLocal a, HLocal b) => ReferenceEquals(a.Variable, b.Variable) && ReferenceType(a.Variable.Type) &&
            Same(a.Type, a.Variable.Type) && Same(b.Type, b.Variable.Type),
        (HConst { Value: null }, HConst { Value: null }) => ReferenceType(value.Type) && ReferenceType(binding.Type),
        _ => false,
    };

    private static bool Path(HField target, HExpr root, LayoutCalculator layouts, SigFactory sigs,
        out Link[] links, out long offset)
    {
        var path = new List<Link>(); HExpr current = target; offset = 0;
        for (int depth = 0; depth < 12; depth++)
        {
            if (ReferenceEquals(current, root)) { links = path.ToArray(); return path.Count != 0; }
            if (current is not HField { Object: { Type: { } ownerType } owner, Type: { } fieldType } field ||
                !Layout(ownerType, layouts, sigs, out TypeLayout? layout) ||
                field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, ownerType.Definition) ||
                !ownerType.Definition!.Fields.Contains(field.Field) ||
                field.DeclaringType != null && !Same(field.DeclaringType, ownerType) ||
                ownerType is GenericInstSig && !Same(field.DeclaringType, ownerType)) break;
            FieldSlot[] slots = layout!.Fields.Where(f => ReferenceEquals(f.Field, field.Field)).ToArray();
            if (slots.Length != 1 || !Same(slots[0].Type, fieldType) ||
                !Same(Substitute(field.Field.Type, ownerType, sigs), fieldType)) break;
            FieldSlot slot = slots[0]; offset += slot.Offset;
            path.Add(new(field, owner, field.Field, ownerType, fieldType, field.DeclaringType, slot.Offset, slot.Size));
            current = owner;
        }
        links = []; offset = 0; return false;
    }

    private static bool Layout(TypeSig type, LayoutCalculator layouts, SigFactory sigs, out TypeLayout? result)
    {
        result = null;
        TypeDef? definition = type.Definition;
        if (definition is not { IsValueType: true, IsEnum: false } || !Closed(type) ||
            type is not (TypeDefSig or GenericInstSig) || (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        TypeLayout layout = layouts.Of(type);
        if (!layout.Known || layout.Size <= 0 || layout.Size > 4096 ||
            layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
        int end = 0; var seen = new HashSet<FieldDef>();
        foreach (FieldSlot slot in layout.Fields.OrderBy(f => f.Offset))
        {
            var size = layouts.SizeOf(slot.Type);
            if (slot.Field.IsStatic || !ReferenceEquals(slot.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(slot.Field) || !seen.Add(slot.Field) || !Closed(slot.Type) ||
                !Same(slot.Type, Substitute(slot.Field.Type, type, sigs)) || !size.Known || size.Size != slot.Size ||
                slot.Size <= 0 || slot.Offset < end || slot.Offset > layout.Size - slot.Size ||
                type is TypeDefSig && slot.Offset != slot.Field.Offset - 16) return false;
            end = slot.Offset + slot.Size;
        }
        result = layout; return true;
    }

    private static TypeSig Substitute(TypeSig field, TypeSig owner, SigFactory sigs) =>
        sigs.Substitute(field, owner is GenericInstSig generic ? generic.Arguments : [], []);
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
    private static bool ReferenceType(TypeSig? type) => type is
        PrimitiveSig { Element: Il2CppTypeEnum.Object or Il2CppTypeEnum.String } or SzArraySig or ArraySig ||
        type?.Definition is { IsValueType: false };
    private static bool Same(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
    private static bool At(Node n, Node root, out long offset) =>
        ManagedZeroFillBarrierProof.TryAddress(n, out Node actual, out offset) && ReferenceEquals(actual, root);
}
