using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record RepresentedCopyPadding(TypeSig Owner, FieldDef[] Path, FieldDef Field,
        int RelativeOffset, int Size);

    // zeroAt certifies the original copied bytes, never managed initialization.
    // A certificate is supplied by the existing exact zero-copy proof or by
    // the existing sole-observer zero scratch-buffer plan.
    private List<RepresentedCopyPadding>? PlanOriginalPaddingCopy(TypeSig owner, int offset, int size,
        IReadOnlyList<FieldSlot> fields, Func<int, int, bool> zeroAt, bool includeNestedPadding = true)
    {
        if (offset < 0 || size <= 0 || size > 65536 || (long)offset + size > int.MaxValue)
            return null;
        var padding = new List<RepresentedCopyPadding>();
        var active = new HashSet<TypeSig>();
        bool Gap(TypeSig type, FieldDef[] path, int rootBase, int begin, int end)
        {
            for (int at = begin; at < end;)
            {
                // Explicit-size/fixed-buffer bytes are data, never padding.
                if (!IsPadding(type, at, 1)) return false;
                int available = end - at;
                int width = at % 4 == 0 && available >= 4 ? 4 : at % 2 == 0 && available >= 2 ? 2 : 1;
                if (path.Any(field => field.IsStatic || (field.Attrs & FieldDef.InitOnly) != 0 ||
                        (field.Attrs & FieldDef.AccessMask) != 6 &&
                            !ReferenceEquals(field.DeclaringType, _method.DeclaringType)) ||
                    type.Definition == null ||
                    !ReferenceEquals(type.Definition.Assembly, _method.DeclaringType.Assembly) ||
                    !zeroAt(checked(rootBase + at - offset), width) ||
                    OriginalPaddingFields.GetOrCreate(_m, _p.Layouts, type, at, width) is not { } backing)
                    return false;
                padding.Add(new RepresentedCopyPadding(type, path, backing, checked(rootBase + at), width));
                at += width;
            }
            return true;
        }
        bool Nested(TypeSig type, FieldDef[] path, int rootBase, int depth)
        {
            if (!IsStructType(type)) return true;
            if (depth > 12 || !active.Add(type)) return false;
            try
            {
                TypeLayout nested = _p.Layouts.Of(type);
                if (!nested.Known || nested.Size <= 0) return false;
                int cursor = 0;
                foreach (FieldSlot field in nested.Fields.OrderBy(f => f.Offset))
                {
                    if (field.Offset < cursor || field.Size <= 0 ||
                        (long)field.Offset + field.Size > nested.Size) return false;
                    // Unnamed fixed-buffer payload is carried by the whole
                    // typed value. Only actual implicit padding needs backing.
                    for (int pos = cursor; pos < field.Offset;)
                    {
                        if (!IsPadding(type, pos, 1)) { pos++; continue; }
                        int first = pos++;
                        while (pos < field.Offset && IsPadding(type, pos, 1)) pos++;
                        if (!Gap(type, path, rootBase, first, pos)) return false;
                    }
                    if (!Nested(field.Type, [.. path, field.Field], checked(rootBase + field.Offset), depth + 1))
                        return false;
                    cursor = checked(field.Offset + field.Size);
                }
                for (int pos = cursor; pos < nested.Size;)
                {
                    if (!IsPadding(type, pos, 1)) { pos++; continue; }
                    int first = pos++;
                    while (pos < nested.Size && IsPadding(type, pos, 1)) pos++;
                    if (!Gap(type, path, rootBase, first, pos)) return false;
                }
                return true;
            }
            finally { active.Remove(type); }
        }
        int next = offset;
        foreach (FieldSlot field in fields)
        {
            if (field.Offset < next ||
                !Gap(owner, [], 0, next, field.Offset) ||
                (includeNestedPadding && !Nested(field.Type, [field.Field], field.Offset, 0))) return null;
            next = checked(field.Offset + field.Size);
        }
        if (!Gap(owner, [], 0, next, checked(offset + size))) return null;
        return padding;
    }

    private void EmitOriginalPaddingCopyWrites(HExpr destination, TypeSig owner,
        IEnumerable<RepresentedCopyPadding> padding, ulong address)
    {
        foreach (RepresentedCopyPadding part in padding)
        {
            HExpr parent = destination; TypeSig parentType = owner;
            foreach (FieldDef field in part.Path)
            {
                TypeSig fieldType = _p.Layouts.Of(parentType).Fields.Single(f => ReferenceEquals(f.Field, field)).Type;
                parent = new HField { Object = parent, DeclaringType = parentType, Field = field, Type = fieldType };
                parentType = fieldType;
            }
            Emit(new HAssign(new HField { Object = parent, DeclaringType = part.Owner,
                Field = part.Field, Type = part.Field.Type }, new HConst(0, part.Field.Type)), address);
            _h.Notes.Add($"original padding field dependency: {part.Owner.Definition!.Assembly.Name}:{part.Owner.Definition.ReflectionName}::{part.Field.Name}; source declaration required");
        }
    }
}
