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

    /// <summary>
    /// A scalar-width access through a pointer to a larger value is only those bytes, not an assignment
    /// of the entire pointed-to struct. Name an exact field where the layout proves one; otherwise keep
    /// one scalar-width unmanaged access. Splitting a word into field reads/writes would duplicate the
    /// address computation, weaken its memory-access boundary, and could change an aliasing pointer.
    /// </summary>
    private Place? PointerStructPart(AddressParts a, HExpr pointer, PointerSig pointerType, int size)
    {
        TypeSig element = pointerType.ElementType;
        if (!IsStructType(element) || size is not (1 or 2 or 4 or 8)) return null;
        if (!Nameable(element) || Open(element) || element is TypeDefSig { Definition: { IsGenericDefinition: true } } ||
            element.ContainsGenericParameter && !RuntimeIndependentStorage(element) ||
            _p.Layouts.Of(element) is not { Known: true, Size: > 0 } layout)
            return new PUnknown("pointer element layout unknown");

        HExpr ByteAddress(long displacement)
        {
            HExpr address = pointer;
            if (a.Index != null)
            {
                // Keep the original index width and extension. In particular, a 64-bit byte offset must
                // not be converted to int merely because a typed pointer is being recovered.
                HExpr scaled = new HConv(HConvKind.I, IntValue(a.Index)) { Type = _nint };
                if (a.Scale != 1)
                    scaled = new HBinary(HBinaryOp.Mul, scaled, new HConst(a.Scale, _nint)) { Type = _nint };
                address = new HBinary(HBinaryOp.Add, address, scaled) { Type = pointerType };
            }
            if (displacement != 0)
                address = new HBinary(HBinaryOp.Add, address, new HConst(displacement, _nint)) { Type = pointerType };
            return address;
        }

        // The variable part advances by whole elements. The displacement then identifies one element
        // and an offset within it, including negative constant offsets. Do not divide the live index.
        bool wholeIndex = a.Index == null || a.Scale > 0 && a.Scale % layout.Size == 0;
        if (!wholeIndex && a.Index != null && a.Scale > 0)
            wholeIndex = AlwaysMultiple(a.Index, layout.Size / Gcd(layout.Size, a.Scale), false, [], 0);
        if (wholeIndex)
        {
            long inside = a.Offset % layout.Size;
            if (inside < 0) inside += layout.Size;
            if (inside == 0 && size == layout.Size)
                return new PLocation(new HDeref(ByteAddress(a.Offset)) { Type = element }, element);
            if (inside + size <= layout.Size)
            {
                var owner = new HDeref(ByteAddress(unchecked(a.Offset - inside))) { Type = element };
                if (FieldPlace(owner, element, (int)inside, size) is PLocation field &&
                    _p.Layouts.SizeOf(field.Type) is { Known: true } width && width.Size == size)
                    return field;
            }
        }

        // A word crossing fields, padding, or an element boundary still has exactly its native width.
        // An explicit unmanaged scalar view preserves that one access, with no invented array bounds,
        // whole-struct read, partial-field assignment, or repeated pointer/index evaluation.
        if (!RuntimeIndependentStorage(element, unmanaged: true))
            return new PUnknown("partial pointer access overlaps managed or unproved storage");
        TypeSig scalar = TypeForBits(VTExtensions.IntOfBytes(size));
        var raw = new HConv(HConvKind.U, ByteAddress(a.Offset)) { Type = _m.Sigs.Pointer(scalar) };
        return new PLocation(new HDeref(raw) { Type = scalar, Unaligned = true }, scalar);
    }
}
