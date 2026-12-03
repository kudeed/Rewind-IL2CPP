using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This is a view of one native memory operation, after exact struct fields have been considered.
    // The declared pointer element must not turn a fixed-width read into an entire unknown T, or an
    // eight-byte read through float* into just one float. Raw scalar views require unmanaged storage.
    private Place PointerMemoryView(AddressParts parts, HExpr address, PointerSig pointer, int size)
    {
        TypeSig element = pointer.ElementType;
        if (element.IsVoid)
        {
            if (size >= 0 && size is not (1 or 2 or 4 or 8)) return new PUnknown("raw pointer access width is unsupported");
            TypeSig raw = size < 0 ? _byte : TypeForBits(VTExtensions.IntOfBytes(size));
            return View(raw);
        }
        if (Open(element) || !Nameable(element) || element is OpaqueSig ||
            element is TypeDefSig { Definition.IsGenericDefinition: true })
            return new PUnknown("pointer element type is not available");
        // Forming a pointer is not a read and performs no alignment/bounds check. Runtime-sized whole
        // copies have their own exact sizeof(T) gate; fixed-width consumers must prove their view below.
        if (size < 0) return new PLocation(new HDeref(address) { Type = element }, element);
        bool reference = IsReference(element) || element is ByRefSig;
        if ((!reference && !RuntimeIndependentStorage(element)) ||
            _p.Layouts.SizeOf(element) is not { Known: true, Size: > 0 } layout)
            return new PUnknown("fixed-width pointer access to a runtime-sized value");
        if (reference)
        {
            bool aligned = parts.Index == null || parts.Scale > 0 && parts.Scale % _ptr == 0 ||
                parts.Index != null && parts.Scale > 0 && AlwaysMultiple(parts.Index, _ptr / Gcd(_ptr, parts.Scale), false, [], 0);
            if (size != _ptr || layout.Size != _ptr || parts.Offset % _ptr != 0 || !aligned)
                return new PUnknown("partial or unaligned managed reference pointer access");
        }
        if (size == layout.Size) return new PLocation(new HDeref(address) { Type = element }, element);
        if (size is not (1 or 2 or 4 or 8) || !RuntimeIndependentStorage(element, unmanaged: true))
            return new PUnknown("pointer access has no exact typed or unmanaged-width view");
        return View(TypeForBits(VTExtensions.IntOfBytes(size)));

        Place View(TypeSig scalar)
        {
            HExpr raw = new HConv(HConvKind.U, address) { Type = _m.Sigs.Pointer(scalar) };
            return new PLocation(new HDeref(raw) { Type = scalar, Unaligned = true }, scalar);
        }
    }
}
