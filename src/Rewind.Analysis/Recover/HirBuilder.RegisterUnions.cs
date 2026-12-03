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
        // Validate every alternative, including nested numeric unions. A direct integer field must not hide
        // a GC reference, a boolean, a pointer, unknown layout or padding inside another overlaid view.
        var fields = new List<Part>();
        if (!RegisterUnionScalars(owner, type, layout.Size, 0, fields, new HashSet<string>(), 0)) return null;

        var chosen = new List<Part>();
        for (int end = 0; end < layout.Size;)
        {
            // A selected scalar must fit one physical word. Stable ordering of the complete field paths
            // makes the same byte view available to both argument binding and result reconstruction.
            Part? next = fields.Where(f => f.Offset == end && f.Size <= 8 - end % 8)
                .OrderByDescending(f => f.Size).Select(f => (Part?)f).FirstOrDefault();
            if (next is not { } field) return null;
            chosen.Add(field);
            end += field.Size;
        }
        var leaves = new List<Part>();
        foreach (Part field in chosen)
        {
            if (field.Offset >= offset + size || field.Offset + field.Size <= offset) continue;
            if (field.Offset < offset || field.Offset + field.Size > offset + size) return null;
            leaves.Add(new Part(field.Offset - offset, field.Size, field.Value));
        }
        return leaves.Count != 0 && leaves.Sum(p => p.Size) == size ? leaves : null;
    }

    private bool RegisterUnionScalars(HExpr owner, TypeSig type, int size, int offset,
        List<Part> fields, HashSet<string> path, int depth)
    {
        if (depth >= 16 || type.ContainsGenericParameter || type is not (TypeDefSig or GenericInstSig) ||
            type.Definition is not { IsValueType: true, IsEnum: false } definition ||
            (definition.Flags & TypeDef.LayoutMask) is not (TypeDef.SequentialLayout or TypeDef.ExplicitLayout) ||
            _p.Layouts.Of(type) is not { Known: true, Size: > 0 and <= 16 } layout || layout.Size != size ||
            layout.Fields.Length == 0 || layout.Fields.Length > 256 || !path.Add(type.Key))
            return false;
        try
        {
            bool overlaid = (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout;
            // CLR and IL2CPP reject generic explicit-layout types even when all arguments are closed.
            if (overlaid && (type is GenericInstSig || definition.GenericParameters.Length != 0)) return false;
            if (type is GenericInstSig instance ? instance.Arguments.Length != definition.GenericParameters.Length :
                definition.GenericParameters.Length != 0) return false;
            var covered = new bool[size];
            foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset).ThenBy(f => f.Field.Index))
            {
                if (!ReferenceEquals(field.Field.DeclaringType, definition) || field.Field.IsStatic ||
                    field.Size <= 0 || field.Offset < 0 || field.Offset > size - field.Size || field.Type.ContainsGenericParameter)
                    return false;
                for (int i = field.Offset; i < field.Offset + field.Size; i++)
                {
                    if (!overlaid && covered[i]) return false;
                    covered[i] = true;
                }
                var member = new HField { Object = owner, Field = field.Field, DeclaringType = type, Type = field.Type };
                if (field.Size is 1 or 2 or 4 or 8 && PackedFieldWidth(field.Type) == field.Size * 8)
                {
                    if (fields.Count >= 256) return false;
                    fields.Add(new Part(offset + field.Offset, field.Size, member));
                }
                else if (!RegisterUnionScalars(member, field.Type, field.Size, offset + field.Offset, fields, path, depth + 1))
                    return false;
            }
            return covered.All(value => value);
        }
        finally { path.Remove(type.Key); }
    }
}
