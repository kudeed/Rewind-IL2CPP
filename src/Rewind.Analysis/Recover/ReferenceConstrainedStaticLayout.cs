using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Static GC slots with an exact owner substitution and parameter-independent
/// sizes. A class constraint is a reference proof; the current shared-code
/// ReferenceParameters set alone is not. Interfaces, object, ValueType and Enum
/// constraints do not by themselves exclude value-type instantiations.
/// </summary>
internal static class ReferenceConstrainedStaticLayout
{
    internal static bool Reference(TypeSig? type) => Reference(type, new HashSet<GenericParam>(), 0);

    private static bool Reference(TypeSig? type, HashSet<GenericParam> active, int depth)
    {
        if (type == null || depth >= 16) return false;
        if (ParametricReferenceFieldLayout.Reference(type)) return true;
        if (type is not GenericParamSig parameter || !ParametricReferenceFieldLayout.Signature(type) ||
            (parameter.Parameter.Flags & GenericParam.NotNullableValueTypeConstraint) != 0 ||
            !active.Add(parameter.Parameter)) return false;
        try
        {
            if ((parameter.Parameter.Flags & GenericParam.ReferenceTypeConstraint) != 0) return true;
            foreach (TypeSig constraint in parameter.Parameter.Constraints)
            {
                if (constraint is GenericParamSig && Reference(constraint, active, depth + 1)) return true;
                if (constraint is not GenericParamSig && ParametricReferenceFieldLayout.Signature(constraint) &&
                    constraint.Definition is { IsValueType: false, IsInterface: false } definition &&
                    !(definition.Namespace == "System" && definition.Name is ("Object" or "ValueType" or "Enum")))
                    return true;
            }
            return false;
        }
        finally { active.Remove(parameter.Parameter); }
    }

    internal static bool TryField(TypeSig owner, FieldDef field, TypeSig type, int offset,
        LayoutCalculator layouts, SigFactory sigs)
    {
        if (offset < 0 || offset % 8 != 0 || !Reference(type) ||
            owner.Definition is not { IsValueType: false, IsInterface: false } definition ||
            !ParametricReferenceFieldLayout.OwnerSignature(owner) ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout ||
            definition.GenericParameters.Length != 0 && owner is not GenericInstSig ||
            field is not { IsStatic: true, IsLiteral: false, IsThreadStatic: false, Offset: >= 0 } ||
            !ReferenceEquals(field.DeclaringType, definition) || !definition.Fields.Contains(field) ||
            !Same(sigs.Substitute(field.Type, Arguments(owner), []), type) ||
            definition.Fields.Any(f => f.IsStatic && !f.IsLiteral && f.Offset < 0)) return false;
        List<FieldSlot> slots = layouts.Statics(owner);
        FieldDef[] declared = definition.Fields.Where(f => f.IsStatic && !f.IsLiteral && !f.IsThreadStatic && f.Offset >= 0).ToArray();
        if (slots.Count != declared.Length) return false;
        int end = 0; bool found = false;
        for (int i = 0; i < declared.Length; i++)
        {
            FieldSlot slot = slots[i]; FieldDef current = declared[i];
            TypeSig expected = sigs.Substitute(current.Type, Arguments(owner), []);
            if (!ReferenceEquals(slot.Field, current) || !Same(slot.Type, expected) ||
                !IndependentSize(expected, layouts, sigs, new HashSet<TypeSig>(), 0, out int size, out int align)) return false;
            if (definition.PackingSize > 0) align = Math.Min(align, definition.PackingSize);
            if (align <= 0 || align > 16) return false;
            int at = definition.GenericParameters.Length == 0 ? current.Offset : (end + align - 1) / align * align;
            if (at < end || at > 65536 - size || slot.Offset != at || slot.Size != size) return false;
            end = at + size;
            if (!ReferenceEquals(current, field)) continue;
            if (found || at != offset || size != 8 || !Same(slot.Type, type)) return false;
            found = true;
        }
        return found;
    }

    private static bool IndependentSize(TypeSig type, LayoutCalculator layouts, SigFactory sigs,
        HashSet<TypeSig> active, int depth, out int size, out int align)
    {
        size = 0; align = 0;
        if (depth >= 16) return false;
        if (Reference(type)) { size = align = 8; return true; }
        if (type is PrimitiveSig primitive && ParametricReferenceFieldLayout.Signature(type))
        {
            size = primitive.SizeOf(8); align = size;
            return size is 1 or 2 or 4 or 8;
        }
        if (!ParametricReferenceFieldLayout.Signature(type) ||
            type.Definition is not { IsValueType: true } definition) return false;
        if (definition.IsEnum)
            return definition.EnumUnderlyingType != null &&
                IndependentSize(definition.EnumUnderlyingType, layouts, sigs, active, depth + 1, out size, out align);
        if ((definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout || !active.Add(type)) return false;
        try
        {
            TypeLayout layout = layouts.Of(type);
            if (!layout.Known || layout.Size <= 0 || layout.Size > 65536 || layout.Align is <= 0 or > 16 ||
                layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
            int end = 0; var seen = new HashSet<FieldDef>();
            foreach (FieldSlot slot in layout.Fields.OrderBy(s => s.Offset))
            {
                if (slot.Field.IsStatic || !ReferenceEquals(slot.Field.DeclaringType, definition) ||
                    !definition.Fields.Contains(slot.Field) || !seen.Add(slot.Field) ||
                    !Same(slot.Type, sigs.Substitute(slot.Field.Type, Arguments(type), [])) ||
                    !IndependentSize(slot.Type, layouts, sigs, active, depth + 1, out int fieldSize, out _) ||
                    slot.Size != fieldSize || slot.Offset < end || slot.Offset > layout.Size - fieldSize ||
                    type is not GenericInstSig && slot.Offset != slot.Field.Offset - 16) return false;
                end = slot.Offset + fieldSize;
            }
            size = layout.Size; align = layout.Align;
            return true;
        }
        finally { active.Remove(type); }
    }

    private static TypeSig[] Arguments(TypeSig owner) => owner is GenericInstSig generic ? generic.Arguments : [];
    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
}
