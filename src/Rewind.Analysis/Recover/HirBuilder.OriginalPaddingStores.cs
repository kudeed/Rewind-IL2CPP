using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Only the exact original store caller may request this backing field.
    // It receives no implicit initialization assumption: the original captured
    // bits are assigned explicitly at that store's original effect boundary.
    private HExpr? OriginalPaddingStore(HExpr owner, TypeSig ownerType, int offset, int size)
    {
        if (ownerType.Definition is not { } definition ||
            !ReferenceEquals(definition.Assembly, _method.DeclaringType.Assembly) ||
            !IsPadding(ownerType, offset, size) ||
            OriginalPaddingFields.GetOrCreate(_m, _p.Layouts, ownerType, offset, size) is not { } field)
            return null;
        _h.Notes.Add($"original padding field dependency: {definition.Assembly.Name}:{definition.ReflectionName}::{field.Name}; offset={offset}; bytes={size}; source declaration required");
        return new HField { Object = owner, DeclaringType = ownerType, Field = field, Type = field.Type };
    }
}
