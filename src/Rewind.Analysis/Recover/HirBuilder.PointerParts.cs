using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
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
        if (a.Scale < 0 || a.Index is { Dead: true } || !Nameable(element) || Open(element) ||
            !PointerAggregateScalars.Nameable(element, _method.DeclaringType) || element.Definition?.IsByRefLike == true || element is TypeDefSig { Definition: { IsGenericDefinition: true } } ||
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
        if (wholeIndex)
        {
            long inside = a.Offset % layout.Size;
            if (inside < 0) inside += layout.Size;
            if (inside == 0 && size == layout.Size)
                return new PLocation(new HDeref(ByteAddress(a.Offset)) { Type = element }, element);
            if (inside + size <= layout.Size)
            {
                var owner = new HDeref(ByteAddress(unchecked(a.Offset - inside))) { Type = element };
                // A whole native pointer field is an address identity, not untyped integer bits.
                // Keep its pointee for a later indexed load, with one original-width read.
                FieldSlot[] overlapping = layout.Fields.Where(f => f.Offset < inside + size &&
                    inside < (long)f.Offset + f.Size).ToArray();
                if (size == _ptr && overlapping is [{ Type: PointerSig, Offset: var start, Size: var width } pointerSlot] &&
                    start == inside && width == size && Nameable(pointerSlot.Type) && !Open(pointerSlot.Type) &&
                    (pointerSlot.Field.Attrs & FieldDef.InitOnly) == 0 &&
                    AccessorFolding.IsAccessible(pointerSlot.Field, _method) &&
                    ProtectedFieldReceiver.Allows(pointerSlot.Field, _method, owner))
                    return new PLocation(new HField { Object = owner, Field = pointerSlot.Field,
                        DeclaringType = element, Type = pointerSlot.Type }, pointerSlot.Type);
                if (PointerAggregateScalars.Field(element, false, 0, inside, size, _p.Layouts.Of, _m.Sigs) is { } slot &&
                    (slot.Field.Attrs & FieldDef.InitOnly) == 0 &&
                    PointerAggregateScalars.Nameable(element, _method.DeclaringType) &&
                    AccessorFolding.IsAccessible(slot.Field, _method) && ProtectedFieldReceiver.Allows(slot.Field, _method, owner))
                    return new PLocation(new HField { Object = owner, Field = slot.Field,
                        DeclaringType = element, Type = slot.Type }, slot.Type);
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
