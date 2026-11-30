using System.Runtime.CompilerServices;
using Rewind.Runtime;

namespace Rewind.Model;

/// <summary>A source dependency for an original proven zero operation. It names
/// original fields, so a different runtime layout before them cannot move the
/// operation onto unrelated storage.</summary>
public sealed class OriginalZeroRangeInfo
{
    public required Il2CppModel Model { get; init; }
    public required MethodDef Method { get; init; }
    public required TypeSig Owner { get; init; }
    public required int Offset { get; init; }
    public required int Size { get; init; }
    public required int OwnerSize { get; init; }
    public required int PointerSize { get; init; }
    public required FieldSlot[] Fields { get; init; }

    public bool Validate(LayoutCalculator layouts) => OriginalZeroRanges.Validate(this, layouts);
}

public static class OriginalZeroRanges
{
    private sealed class OwnerEntries
    {
        public readonly Dictionary<(int Offset, int Size), OriginalZeroRangeInfo> Ranges = [];
    }
    private static readonly ConditionalWeakTable<TypeDef, OwnerEntries> ByOwner = new();
    private static readonly ConditionalWeakTable<MethodDef, OriginalZeroRangeInfo> ByMethod = new();
    private sealed record Proof(int OwnerSize, FieldSlot[] Fields);

    // Default(T) is exactly all-zero bytes for these original complete
    // representations. No references, native pointers, padding, unions,
    // fixed-size extensions, or generic runtime-dependent layouts qualify.
    private static bool ExactZeroValue(LayoutCalculator layouts, TypeSig type,
        HashSet<TypeSig> active, int depth = 0)
    {
        if (depth > 16 || type.ContainsGenericParameter ||
            layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent) return false;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying })
            return layouts.SizeOf(underlying) is { Known: true } bytes && bytes.Size == extent.Size &&
                ExactZeroValue(layouts, underlying, active, depth + 1);
        if (type is not TypeDefSig { Definition: var definition } ||
            !definition.IsValueType || definition.IsGenericDefinition ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout || !active.Add(type))
            return false;
        try
        {
            TypeLayout layout = layouts.Of(type);
            if (!layout.Known || layout.Size != extent.Size || layout.Fields.Length is < 1 or > 256) return false;
            int cursor = 0;
            foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
            {
                if (field.Field.IsStatic || field.Offset != cursor || field.Size <= 0 ||
                    field.Field.Offset - 16 != field.Offset ||
                    layouts.SizeOf(field.Type) is not { Known: true } bytes || bytes.Size != field.Size ||
                    !ExactZeroValue(layouts, field.Type, active, depth + 1)) return false;
                cursor = checked(cursor + field.Size);
            }
            return cursor == extent.Size;
        }
        finally { active.Remove(type); }
    }

    private static Proof? Prove(Il2CppModel model, LayoutCalculator layouts, TypeSig owner, int offset, int size)
    {
        if (model.Image.PointerSize != 8 || offset < 0 || size is <= 0 or > 65536 ||
            owner is not TypeDefSig { Definition: var definition } || !definition.IsValueType ||
            definition.IsEnum || definition.IsGenericDefinition || owner.ContainsGenericParameter ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout) return null;
        TypeLayout layout = layouts.Of(owner);
        if (!layout.Known || layout.Size <= 0 || (long)offset + size > layout.Size) return null;
        FieldSlot[] fields = layout.Fields.Where(f => f.Offset < (long)offset + size &&
            offset < (long)f.Offset + f.Size).OrderBy(f => f.Offset).ToArray();
        if (fields.Length is < 1 or > 256) return null;
        int cursor = offset;
        foreach (FieldSlot field in fields)
        {
            if (field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                !ReferenceEquals(field.Field.DeclaringType, definition) ||
                field.Offset != cursor || field.Size <= 0 || field.Field.Offset - 16 != field.Offset ||
                layouts.SizeOf(field.Type) is not { Known: true } bytes || bytes.Size != field.Size ||
                !ExactZeroValue(layouts, field.Type, [])) return null;
            cursor = checked(cursor + field.Size);
        }
        return cursor == (long)offset + size ? new Proof(layout.Size, fields) : null;
    }

    internal static bool Validate(OriginalZeroRangeInfo info, LayoutCalculator layouts)
    {
        if (info.Model.Image.PointerSize != info.PointerSize ||
            Prove(info.Model, layouts, info.Owner, info.Offset, info.Size) is not { } proof ||
            proof.OwnerSize != info.OwnerSize || proof.Fields.Length != info.Fields.Length ||
            !ReferenceEquals(info.Method.DeclaringType, info.Owner.Definition) ||
            !info.Method.IsStatic || !info.Method.ReturnType.IsVoid ||
            info.Method.Parameters is not [{ Type: ByRefSig argument }] || argument.ElementType.Key != info.Owner.Key)
            return false;
        for (int i = 0; i < proof.Fields.Length; i++)
        {
            FieldSlot current = proof.Fields[i], recorded = info.Fields[i];
            if (!ReferenceEquals(current.Field, recorded.Field) || current.Type.Key != recorded.Type.Key ||
                current.Offset != recorded.Offset || current.Size != recorded.Size) return false;
        }
        return true;
    }

    public static MethodDef? GetOrCreate(Il2CppModel model, LayoutCalculator layouts, TypeSig owner, int offset, int size)
    {
        if (Prove(model, layouts, owner, offset, size) is not { } proof || owner.Definition is not { } definition)
            return null;
        OwnerEntries entries = ByOwner.GetValue(definition, _ => new OwnerEntries());
        lock (entries)
        {
            if (entries.Ranges.TryGetValue((offset, size), out OriginalZeroRangeInfo? existing))
                return ReferenceEquals(existing.Model, model) && existing.Validate(layouts) ? existing.Method : null;
            string name = $"__rewind_zero_fields_{offset:X4}_{size:X4}";
            if (definition.Methods.Any(m => m.Name == name)) return null;
            var method = new MethodDef
            {
                Index = -1, Token = 0, Name = name, DeclaringType = definition,
                Flags = (ushort)(MethodDef.Static | MethodDef.HideBySig | 3),
                ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Name = "value", Position = 0, Type = model.Sigs.ByRef(owner) }]
            };
            var info = new OriginalZeroRangeInfo
            {
                Model = model, Method = method, Owner = owner, Offset = offset, Size = size,
                OwnerSize = proof.OwnerSize, PointerSize = 8, Fields = proof.Fields
            };
            entries.Ranges.Add((offset, size), info);
            ByMethod.Add(method, info);
            return method;
        }
    }

    public static bool TryGet(Il2CppModel model, MethodDef method, out OriginalZeroRangeInfo? info)
    {
        if (ByMethod.TryGetValue(method, out info) && ReferenceEquals(info.Model, model)) return true;
        info = null;
        return false;
    }
}
