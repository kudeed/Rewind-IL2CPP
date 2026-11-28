using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A declared primitive reference proves exactly one scalar storage region.
    // Narrow native reads/writes may observe aligned bytes inside that region;
    // its type alone never proves a neighboring array element, stack object, or
    // phi-selected owner. Preserve those unresolved cross-owner accesses.
    private Place? PrimitiveByRefBytePlace(AddressParts address, HExpr reference, ByRefSig type, int size)
    {
        if (_ptr != 8 || reference.Type?.Key != type.Key || size is not (1 or 2 or 4 or 8) ||
            address.Index != null || address.Scale != 0 || address.Offset < 0 ||
            type.ElementType is not PrimitiveSig scalar ||
            scalar.Element is not (Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8) ||
            _p.Layouts.SizeOf(scalar) is not { Known: true, Size: 1 or 2 or 4 or 8 } layout ||
            size >= layout.Size || address.Offset > layout.Size - size || address.Offset % size != 0) return null;
        HExpr pointer = address.Offset == 0 ? reference
            : new HBinary(HBinaryOp.Add, reference,
                new HConv(HConvKind.I, new HConst(address.Offset, _long)) { Type = _nint }) { Type = type };
        TypeSig observed = TypeForBits(VTExtensions.IntOfBytes(size));
        return new PLocation(new HDeref(pointer) { Type = observed }, observed);
    }
}
