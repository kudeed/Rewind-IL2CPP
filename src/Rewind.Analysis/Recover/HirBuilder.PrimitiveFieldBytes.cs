using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A narrow native access to the low bytes of one declared primitive field
    // is a reference to exactly those bytes, not an assignment to the complete
    // wider field. Reuse the existing bounded primitive-ref contract, so a
    // two-byte FixedList header write never becomes an eight-byte RMW.
    private Place? PrimitiveFieldBytePlace(HField field, TypeSig type, int size)
    {
        TypeSig referenceType = _m.Sigs.ByRef(type);
        if (referenceType is not ByRefSig reference) return null;
        HExpr address = new HAddressOf(field) { Type = referenceType };
        return PrimitiveByRefBytePlace(new AddressParts(null, null, 0, null, 0), address, reference, size);
    }
}
