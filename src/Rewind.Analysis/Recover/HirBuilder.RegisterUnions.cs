using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private List<Part>? RegisterUnionLeaves(HExpr owner, TypeSig type, int offset, int size)
    {
        if (NoUnions || type.Definition is not { } definition ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout ||
            !IsUnmanagedBlockType(type)) return null;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size is <= 0 or > 16 || offset < 0 || size <= 0 ||
            (long)offset + size > layout.Size) return null;
        var covered = new bool[size];
        var leaves = new List<Part>();
        // Prefer a whole native word when several public scalar aliases cover
        // it. Never split a field, fabricate a layout or leave any byte absent.
        foreach (bool visible in new[] { true, false })
            foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset).ThenByDescending(f => f.Size))
            {
                if (((field.Field.Attrs & FieldDef.AccessMask) == 6) != visible ||
                    field.Type is not PrimitiveSig && field.Type is not PointerSig ||
                    field.Size is not (1 or 2 or 4 or 8) || field.Offset < offset ||
                    (long)field.Offset + field.Size > (long)offset + size) continue;
                int start = field.Offset - offset;
                bool free = true;
                for (int i = start; i < start + field.Size; i++) free &= !covered[i];
                if (!free) continue;
                for (int i = start; i < start + field.Size; i++) covered[i] = true;
                HExpr value = new HField { Object = owner, Field = field.Field, DeclaringType = type, Type = field.Type };
                leaves.Add(new Part(start, field.Size, value));
            }
        if (covered.Any(bit => !bit)) return null;
        leaves.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        return leaves;
    }
}
