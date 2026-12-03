using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An open type argument inside a reference (Func&lt;T&gt;, T[], etc.) does not change
/// that field's size. A bare T does. Prove the whole owner/base layout without
/// consulting LayoutCalculator.ReferenceParameters before trusting a generic field.
/// Closed ordinary owners use the same full-layout proof for retained scalar sibling writes.
/// This is deliberately limited to Android-style 64-bit layouts supplied by the caller.
/// </summary>
internal static class ParametricReferenceFieldLayout
{
    internal static bool TryField(TypeSig owner, FieldDef field, TypeSig type,
        LayoutCalculator layouts, SigFactory sigs, out FieldSlot selected, bool allowScalar = false)
    {
        selected = default;
        if (owner.Definition is not { IsValueType: false, IsInterface: false } ||
            !OwnerSignature(owner) || field.IsStatic ||
            FieldOwner(owner, field) is not { } declaring ||
            !declaring.Definition!.Fields.Contains(field) || !(Reference(type) || allowScalar && Scalar(type)) ||
            !Same(sigs.Substitute(field.Type, Arguments(declaring), []), type) ||
            !Layout(owner, layouts, sigs, new HashSet<TypeSig>(), 0)) return false;
        FieldSlot[] slots = layouts.Of(declaring).Fields.Where(s => ReferenceEquals(s.Field, field)).ToArray();
        int size = Reference(type) ? 8 : ScalarSize(type);
        if (slots.Length != 1 || slots[0].Size != size || !Same(slots[0].Type, type)) return false;
        selected = slots[0];
        return selected.Offset >= 16 && selected.Offset % size == 0;
    }

    // An inherited field keeps its original declaring definition and absolute object offset.
    // Only a finite, ordinary closed-class base chain is admitted; a same-name field is
    // never a substitute and hidden/duplicate names keep this extension conservative.
    internal static TypeSig? FieldOwner(TypeSig owner, FieldDef field)
    {
        if (ReferenceEquals(owner.Definition, field.DeclaringType)) return owner;
        if (owner is not TypeDefSig { Definition.GenericParameters.Length: 0 }) return null;
        var seen = new HashSet<TypeDef>();
        TypeSig? current = owner, found = null;
        for (int depth = 0; current != null && depth < 16; depth++)
        {
            if (current is not (TypeDefSig or PrimitiveSig { Element: Il2CppTypeEnum.Object }) ||
                current.Definition is not { IsValueType: false, IsInterface: false, IsEnum: false,
                    GenericParameters.Length: 0 } definition || !seen.Add(definition)) return null;
            if (ReferenceEquals(definition, field.DeclaringType))
            {
                if (found != null || definition.Fields.Count(f => f.Name == field.Name) != 1) return null;
                found = current;
            }
            else if (definition.Fields.Any(f => f.Name == field.Name)) return null;
            current = definition.BaseType;
        }
        return current == null ? found : null;
    }

    internal static bool Scalar(TypeSig? type) => ScalarSize(type) != 0;

    internal static int ScalarSize(TypeSig? type)
    {
        // Enum stores retain their exact declared type and bits. No bool, narrow integer,
        // float, pointer, bare T or aggregate can stand for an integer sibling write.
        if (type is TypeDefSig { Definition: { IsValueType: true, IsEnum: true,
                GenericParameters.Length: 0, EnumUnderlyingType: PrimitiveSig underlying } })
            type = underlying;
        return type is PrimitiveSig scalar ? scalar.Element switch
        {
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 => 4,
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 => 8,
            _ => 0,
        } : 0;
    }

    internal static bool Reference(TypeSig? type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Object or Il2CppTypeEnum.String,
        TypeDefSig d => !d.IsValueType && d.Definition.GenericParameters.Length == 0,
        GenericInstSig g => !g.IsValueType && Signature(g, 0),
        SzArraySig a => Signature(a.ElementType, 0),
        ArraySig a => Signature(a.ElementType, 0),
        _ => false,
    };

    internal static bool OwnerSignature(TypeSig owner) => owner switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Object or Il2CppTypeEnum.String && p.Definition != null,
        TypeDefSig d => Parameters(d.Definition),
        GenericInstSig g => Signature(g, 0),
        _ => false,
    };

    internal static bool Signature(TypeSig type, int depth = 0)
    {
        if (depth >= 16) return false;
        return type switch
        {
            PrimitiveSig p => p.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or
                Il2CppTypeEnum.Object or Il2CppTypeEnum.String,
            TypeDefSig d => d.Definition.GenericParameters.Length == 0,
            GenericInstSig g => g.Arguments.Length > 0 &&
                g.Arguments.Length == g.Definition.GenericParameters.Length && Parameters(g.Definition) &&
                g.Arguments.All(a => Signature(a, depth + 1)),
            GenericParamSig p => Parameter(p.Parameter),
            SzArraySig a => Signature(a.ElementType, depth + 1),
            ArraySig a => Signature(a.ElementType, depth + 1),
            _ => false,
        };
    }

    private static bool Parameter(GenericParam p)
    {
        GenericParam[]? parameters = p.IsMethodParameter ? p.OwnerMethod?.GenericParameters : p.OwnerType?.GenericParameters;
        return p.Position >= 0 && parameters != null && p.Position < parameters.Length &&
            ReferenceEquals(parameters[p.Position], p) &&
            (p.IsMethodParameter ? p.OwnerType == null : p.OwnerMethod == null);
    }

    private static bool Parameters(TypeDef definition) => definition.GenericParameters
        .Select((p, i) => p.Position == i && !p.IsMethodParameter &&
            ReferenceEquals(p.OwnerType, definition) && p.OwnerMethod == null).All(valid => valid);

    private static TypeSig[] Arguments(TypeSig owner) => owner is GenericInstSig g ? g.Arguments : [];

    private static bool Size(TypeSig type, LayoutCalculator layouts, SigFactory sigs,
        HashSet<TypeSig> active, int depth, out int size)
    {
        size = 0;
        if (depth >= 16) return false;
        if (Reference(type)) { size = 8; return true; }
        // NativeArray<T> and similar closed inline storage may contain an opaque void*.
        // It only occupies measured bytes in the whole-owner layout: never a selected
        // reference/scalar write or GC slot. No pointed-to type or generic size is inferred.
        if (type is PointerSig { ElementType: PrimitiveSig { Element: Il2CppTypeEnum.Void } } &&
            layouts.SizeOf(type) is { Known: true, Size: 8 }) { size = 8; return true; }
        if (type is PrimitiveSig p && Signature(type))
        {
            size = p.SizeOf(8);
            return size is 1 or 2 or 4 or 8;
        }
        // No ReferenceParameters or generic-constraint guess can authorize a bare T.
        if (type is GenericParamSig || !Signature(type) || type.Definition is not { IsValueType: true } definition)
            return false;
        if (definition.IsEnum)
            return definition.EnumUnderlyingType != null &&
                Size(definition.EnumUnderlyingType, layouts, sigs, active, depth + 1, out size);
        if (!Layout(type, layouts, sigs, active, depth + 1)) return false;
        size = layouts.Of(type).Size;
        return size > 0;
    }

    internal static bool CompleteLayout(TypeSig type, LayoutCalculator layouts, SigFactory sigs) =>
        Layout(type, layouts, sigs, new HashSet<TypeSig>(), 0);

    private static bool Layout(TypeSig type, LayoutCalculator layouts, SigFactory sigs,
        HashSet<TypeSig> active, int depth)
    {
        if (depth >= 16 || !OwnerSignature(type) || type.Definition is not { } definition ||
            definition.IsInterface || definition.IsEnum ||
            (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout || !active.Add(type)) return false;
        try
        {
            TypeLayout layout = layouts.Of(type);
            if (!layout.Known || layout.Size <= 0 || layout.Size > 65536 ||
                layout.DataSize < 0 || layout.DataSize > layout.Size ||
                layout.Fields.Length != definition.Fields.Count(f => !f.IsStatic)) return false;
            int floor = definition.IsValueType ? 0 : 16;
            if (!definition.IsValueType && definition.BaseType != null)
            {
                TypeSig parent = sigs.Substitute(definition.BaseType, Arguments(type), []);
                if (parent.IsValueType || !Layout(parent, layouts, sigs, active, depth + 1)) return false;
                TypeLayout baseLayout = layouts.Of(parent);
                floor = layouts.ReuseBaseTailPadding ? baseLayout.DataSize : baseLayout.Size;
            }
            var seen = new HashSet<FieldDef>();
            int end = floor;
            foreach (FieldSlot slot in layout.Fields.OrderBy(s => s.Offset))
            {
                FieldDef field = slot.Field;
                TypeSig expected = sigs.Substitute(field.Type, Arguments(type), []);
                if (field.IsStatic || !ReferenceEquals(field.DeclaringType, definition) ||
                    !definition.Fields.Contains(field) || !seen.Add(field) ||
                    !Same(expected, slot.Type) || !Size(expected, layouts, sigs, active, depth + 1, out int size) ||
                    layouts.SizeOf(expected) is not { Known: true } measured || measured.Size != size ||
                    slot.Size != size || slot.Offset < end || slot.Offset > layout.Size - size ||
                    type is not GenericInstSig && slot.Offset != field.Offset - (definition.IsValueType ? 16 : 0)) return false;
                end = slot.Offset + size;
            }
            return end <= layout.DataSize;
        }
        finally { active.Remove(type); }
    }

    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
}
