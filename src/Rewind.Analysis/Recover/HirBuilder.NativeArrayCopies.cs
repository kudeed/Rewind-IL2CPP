using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // NativeArray's original void* buffer carries T storage, unlike an arbitrary
    // void*. Preserve its original field identity, closed owner and whole-element
    // displacement; never infer T merely from a memcpy's byte count.
    private TypeSig? NativeArrayBufferElement(HExpr expression)
    {
        if (expression is HLocal local && _fieldTemps.TryGetValue(local.Variable, out HField? loaded))
            expression = loaded;
        if (expression is not HField { Object: not null, DeclaringType: GenericInstSig owner } field ||
            owner.Definition.ReflectionName != "Unity.Collections.NativeArray`1" ||
            owner.Definition.Assembly.Name != "UnityEngine.CoreModule" || owner.Arguments.Length != 1 ||
            field.Field.IsStatic || field.Field.Name != "m_Buffer" ||
            !ReferenceEquals(field.Field.DeclaringType, owner.Definition) ||
            !owner.Definition.Fields.Any(f => ReferenceEquals(f, field.Field)) ||
            field.Type is not PointerSig { ElementType.IsVoid: true }) return null;
        TypeSig element = owner.Arguments[0];
        return !Open(element) && IsUnmanagedBlockType(element) ? element : null;
    }

    private Place? NativeArrayElementBlockPlace(Node address, int size)
    {
        AddressParts parts = Decompose(address);
        if (size <= 0 || parts.BaseSem is not SVal value || NativeArrayBufferElement(value.Expr) is not { } element ||
            !CopiesWhole(element, size) || parts.Scale < 0 ||
            parts.Offset % size != 0 || parts.Index != null && parts.Scale % size != 0) return null;
        Place place = NativeStructPointerPlace(parts, value.Expr, element, size);
        return place is PLocation ? place : null;
    }

    // A byref declaration is an explicit owner, but existing observations may
    // name its first field. Keep incompatible/overlapping lifetimes as conflicts.
    private bool PromoteDeclaredFrameOwner(int offset, TypeSig owner) =>
        _p.Layouts.SizeOf(owner) is { Known: true, Size: > 0 } layout &&
        PromoteCompatibleFrameOwner(offset, layout.Size, owner, refine: false);
}
