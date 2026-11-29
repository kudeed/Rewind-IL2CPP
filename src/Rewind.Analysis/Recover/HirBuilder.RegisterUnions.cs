using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// An explicitly overlaid scalar union still has one exact byte representation in integer ABI words.
    /// Choose a complete nonoverlapping set of its numeric fields, always using the same view for incoming
    /// arguments, call results and reconstruction. No GC reference, boolean normalization, pointer or padding
    /// is inferred from raw integer bits. HFA classification continues to use the ordinary distinct leaves.
    /// </summary>
    private List<Part>? RegisterUnionLeaves(HExpr owner, TypeSig type, int offset, int size)
    {
        if (NoUnions || _m.Image.Arch is not (CpuArch.Arm64 or CpuArch.X64) ||
            type.Definition is not { IsValueType: true, IsEnum: false } definition ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout || type.ContainsGenericParameter ||
            type is GenericInstSig || definition.GenericParameters.Length != 0 ||
            _p.Layouts.Of(type) is not { Known: true, Size: > 0 and <= 16 } layout ||
            size <= 0 || offset < 0 || size > layout.Size || offset > layout.Size - size || layout.Fields.Length == 0)
            return null;
        // CLR and IL2CPP reject generic explicit-layout types, even when all arguments are closed.
        // Validate even the overlapping fields which will not be selected: an integer view must never hide
        // a managed reference or a runtime-dependent alternative in another view of the same storage.
        foreach (FieldSlot field in layout.Fields)
            if (!ReferenceEquals(field.Field.DeclaringType, definition) || field.Field.IsStatic ||
                field.Size is not (1 or 2 or 4 or 8) || field.Offset < 0 || field.Offset > layout.Size - field.Size ||
                field.Type.ContainsGenericParameter || PackedFieldWidth(field.Type) != field.Size * 8)
                return null;

        var chosen = new List<FieldSlot>();
        for (int end = 0; end < layout.Size;)
        {
            // A selected scalar must fit one physical word. A shorter alternative remains available when
            // an explicit field straddles a word boundary, but every byte must still have a named view.
            FieldSlot? next = layout.Fields.Where(f => f.Offset == end && f.Size <= 8 - end % 8)
                .OrderByDescending(f => f.Size).ThenBy(f => f.Field.Index).Select(f => (FieldSlot?)f).FirstOrDefault();
            if (next is not { } field) return null;
            chosen.Add(field);
            end += field.Size;
        }
        var leaves = new List<Part>();
        foreach (FieldSlot field in chosen)
        {
            if (field.Offset >= offset + size || field.Offset + field.Size <= offset) continue;
            if (field.Offset < offset || field.Offset + field.Size > offset + size) return null;
            leaves.Add(new Part(field.Offset - offset, field.Size,
                new HField { Object = owner, Field = field.Field, DeclaringType = type, Type = field.Type }));
        }
        return leaves.Count != 0 && leaves.Sum(p => p.Size) == size ? leaves : null;
    }
}
