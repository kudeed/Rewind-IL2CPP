using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Storage whose width and field offsets do not depend on an owned generic value's runtime layout.
    /// T* and references occupy a pointer; an inline T is deliberately not proved by reference sharing.
    /// </summary>
    private bool RuntimeIndependentStorage(TypeSig type, bool unmanaged = false)
    {
        var visiting = new HashSet<TypeSig>();
        return Known(type, 0);

        bool Known(TypeSig current, int depth)
        {
            if (depth > 32 || !Nameable(current) || Open(current) || current is GenericParamSig or OpaqueSig ||
                current is TypeDefSig { Definition.IsGenericDefinition: true } ||
                _p.Layouts.SizeOf(current) is not { Known: true, Size: > 0 }) return false;
            if (unmanaged && (IsReference(current) || current is ByRefSig or SzArraySig or ArraySig ||
                current is PrimitiveSig { Element: Rewind.Runtime.Il2CppTypeEnum.TypedByRef })) return false;
            if (current is PrimitiveSig or PointerSig or ByRefSig or SzArraySig or ArraySig ||
                current.Definition is { IsValueType: false }) return true;
            if (current.Definition is not { } owner) return false;
            if (owner.IsEnum) return owner.EnumUnderlyingType is { } underlying && Known(underlying, depth + 1);
            if (!visiting.Add(current)) return false;
            try
            {
                if (_p.Layouts.Of(current) is not { Known: true, Size: > 0 } layout) return false;
                FieldDef[] fields = owner.Fields.Where(f => !f.IsStatic).ToArray();
                if (fields.Length != layout.Fields.Length) return false;
                TypeSig[] arguments = current is GenericInstSig generic ? generic.Arguments : [];
                foreach (FieldSlot slot in layout.Fields)
                {
                    if (!fields.Any(f => ReferenceEquals(f, slot.Field)) || slot.Offset < 0 || slot.Size <= 0 ||
                        (long)slot.Offset + slot.Size > layout.Size ||
                        _m.Sigs.Substitute(slot.Field.Type, arguments, []).Key != slot.Type.Key ||
                        !Known(slot.Type, depth + 1) || _p.Layouts.SizeOf(slot.Type).Size != slot.Size) return false;
                }
                return true;
            }
            finally { visiting.Remove(current); }
        }
    }

}
