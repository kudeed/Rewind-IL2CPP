using System.Runtime.CompilerServices;
using Rewind.Runtime;

namespace Rewind.Model;

/// <summary>
/// Compiler-owned storage for an original, explicitly written alignment hole.
/// The original metadata graph is never changed. Source projection must carry
/// this emitted field together with every body that refers to it.
/// </summary>
public static class OriginalPaddingFields
{
    public sealed class Certificate
    {
        public required Il2CppModel Model { get; init; }
        public required TypeDef Owner { get; init; }
        public required FieldDef Field { get; init; }
        public required FieldDef? FollowingField { get; init; }
        public required int Offset { get; init; }
        public required int Size { get; init; }
        public required int OwnerSize { get; init; }
        public required int OwnerAlignment { get; init; }
        public required int PointerSize { get; init; }
        public required FieldSlot[] OriginalFields { get; init; }
        public required int[] OriginalAlignments { get; init; }

        public bool Validate(LayoutCalculator layouts) =>
            Model.Image.PointerSize == PointerSize && ReferenceEquals(Field.DeclaringType, Owner) &&
            Field.Index == -1 && Field.Token == 0 && Field.Attrs == (3 | FieldDef.NotSerialized) &&
            Field.Offset == 16L + Offset &&
            Field.Type is PrimitiveSig primitive &&
            primitive.Element == (Size == 1 ? Il2CppTypeEnum.U1 : Size == 2 ? Il2CppTypeEnum.U2 : Il2CppTypeEnum.U4) &&
            Prove(Model, layouts, Owner.Sig, Offset, Size) is { } proof &&
            proof.OwnerSize == OwnerSize && proof.Alignment == OwnerAlignment &&
            ReferenceEquals(proof.Following, FollowingField) &&
            proof.Fields.Length == OriginalFields.Length &&
            proof.Fields.Select((slot, i) =>
                ReferenceEquals(slot.Field, OriginalFields[i].Field) &&
                slot.Type.Key == OriginalFields[i].Type.Key &&
                slot.Offset == OriginalFields[i].Offset && slot.Size == OriginalFields[i].Size &&
                proof.Alignments[i] == OriginalAlignments[i]).All(same => same);
    }

    private sealed class OwnerEntries
    {
        public readonly Dictionary<int, Certificate> Fields = [];
    }
    private static readonly ConditionalWeakTable<TypeDef, OwnerEntries> ByOwner = new();
    private static readonly ConditionalWeakTable<FieldDef, Certificate> ByField = new();

    private sealed record Proof(int OwnerSize, int Alignment, FieldDef? Following,
        FieldSlot[] Fields, int[] Alignments);

    private static Proof? Prove(Il2CppModel model, LayoutCalculator layouts, TypeSig owner, int offset, int size)
    {
        if (model.Image.PointerSize != 8 || size is not (1 or 2 or 4) || offset < 0 || offset % size != 0 ||
            owner is not TypeDefSig { Definition: var definition } ||
            !definition.IsValueType || definition.IsEnum || definition.IsGenericDefinition ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout ||
            definition.Fields.Any(f => !f.IsStatic && (f.Type.ContainsGenericParameter || f.Offset < 16)))
            return null;
        TypeLayout layout = layouts.Of(owner);
        if (!layout.Known || layout.Size <= 0 || layout.Align < size ||
            (long)offset + size > layout.Size ||
            layout.Fields.Any(f => f.Offset < (long)offset + size && offset < (long)f.Offset + f.Size))
            return null;
        FieldDef[] original = definition.Fields.Where(f => !f.IsStatic).ToArray();
        if (original.Length == 0 || original.Length != layout.Fields.Length) return null;
        var slots = new FieldSlot[original.Length];
        var alignments = new int[original.Length];
        long ordinary = 0, augmented = 0;
        int aggregateAlign = 1;
        bool inserted = false;
        FieldDef? following = null;
        static long Aligned(long value, int align) => (value + align - 1) / align * align;
        for (int i = 0; i < original.Length; i++)
        {
            FieldDef field = original[i];
            FieldSlot[] matching = layout.Fields.Where(f => ReferenceEquals(f.Field, field)).ToArray();
            if (matching.Length != 1) return null;
            FieldSlot slot = matching[0];
            var extent = layouts.SizeOf(slot.Type);
            if (!extent.Known || extent.Size <= 0 || extent.Size != slot.Size || extent.Align <= 0 ||
                field.Offset - 16 != slot.Offset) return null;
            int align = definition.PackingSize > 0 ? Math.Min(extent.Align, definition.PackingSize) : extent.Align;
            if (align <= 0) return null;
            aggregateAlign = Math.Max(aggregateAlign, align);
            ordinary = Aligned(ordinary, align);
            if (ordinary != slot.Offset) return null; // recorded and computed layouts must agree
            if (!inserted && slot.Offset >= offset + size)
            {
                int paddingAlign = definition.PackingSize > 0 ? Math.Min(size, definition.PackingSize) : size;
                if (Aligned(augmented, paddingAlign) != offset) return null;
                augmented = offset + size;
                inserted = true; following = field;
            }
            augmented = Aligned(augmented, align);
            if (augmented != slot.Offset) return null;
            ordinary += slot.Size; augmented += slot.Size;
            if (ordinary > int.MaxValue || augmented > int.MaxValue) return null;
            slots[i] = slot; alignments[i] = align;
        }
        if (!inserted)
        {
            // A real trailing alignment hole has no following metadata field.
            // Appending this scalar must consume only that original hole and
            // leave both the original aggregate extent and alignment intact.
            int paddingAlign = definition.PackingSize > 0 ? Math.Min(size, definition.PackingSize) : size;
            if (Aligned(augmented, paddingAlign) != offset || offset < ordinary ||
                (long)offset + size > layout.Size) return null;
            augmented = (long)offset + size;
            inserted = true;
        }
        if (!inserted || aggregateAlign != layout.Align ||
            Aligned(ordinary, aggregateAlign) != layout.Size ||
            Aligned(augmented, aggregateAlign) != layout.Size) return null;
        return new Proof(layout.Size, layout.Align, following, slots, alignments);
    }

    public static FieldDef? GetOrCreate(Il2CppModel model, LayoutCalculator layouts,
        TypeSig owner, int offset, int size)
    {
        if (Prove(model, layouts, owner, offset, size) is not { } proof || owner.Definition is not { } definition)
            return null;
        OwnerEntries entries = ByOwner.GetValue(definition, _ => new OwnerEntries());
        lock (entries)
        {
            if (entries.Fields.TryGetValue(offset, out Certificate? existing))
                return existing.Size == size && ReferenceEquals(existing.Model, model) && existing.Validate(layouts) ? existing.Field : null;
            if (entries.Fields.Values.Any(p => p.Offset < (long)offset + size && offset < (long)p.Offset + p.Size)) return null;
            string name = $"__rewind_native_padding_{offset:X4}_u{size}";
            if (definition.Fields.Any(f => f.Name == name)) return null;
            var field = new FieldDef
            {
                Index = -1, Token = 0, DeclaringType = definition, Name = name,
                Type = model.Sigs.Primitive(size == 1 ? Il2CppTypeEnum.U1 : size == 2 ? Il2CppTypeEnum.U2 : Il2CppTypeEnum.U4),
                Attrs = 3 | FieldDef.NotSerialized,
                Offset = checked(16 + offset)
            };
            var certificate = new Certificate
            {
                Model = model, Owner = definition, Field = field, FollowingField = proof.Following,
                Offset = offset, Size = size, OwnerSize = proof.OwnerSize,
                OwnerAlignment = proof.Alignment, PointerSize = 8,
                OriginalFields = proof.Fields, OriginalAlignments = proof.Alignments
            };
            entries.Fields.Add(offset, certificate); ByField.Add(field, certificate);
            return field;
        }
    }

    public static bool TryGet(FieldDef field, out Certificate? certificate) => ByField.TryGetValue(field, out certificate);
}
