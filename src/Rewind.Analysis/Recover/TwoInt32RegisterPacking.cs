using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>Reconstruct exactly the bits of two adjacent Int32 fields held in one saved value.
/// Public, already-proven scalar projections read the same private snapshot; padding, references,
/// floats, aliased storage and effectful producers cannot become an integer by annotation.</summary>
internal static class TwoInt32RegisterPacking
{
    internal static HExpr? Pack(HExpr value, TypeSig target, Func<TypeSig, TypeLayout> layouts,
        SigFactory sigs, Func<FieldDef, MethodDef?> provenGetter)
    {
        if (value is not HLocal { Variable.AddressTaken: false, Type: { } type } local ||
            !ReferenceEquals(local.Variable.Type, type) ||
            target is not PrimitiveSig { Element: Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } ||
            !ReferenceEquals(target, sigs.Primitive(((PrimitiveSig)target).Element)) ||
            !ScalarAggregateProjections.WholeValue(value, 64, layouts, sigs)) return null;
        TypeLayout layout = layouts(type);
        if (layout.Size != 8 || layout.DataSize != 8 || layout.Align != 4 || layout.Fields.Length != 2 ||
            layout.Fields.Any(f => f.Size != 4 || f.Offset is not (0 or 4) ||
                f.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 }) ||
            layout.Fields.Select(f => f.Offset).Distinct().Count() != 2) return null;
        HExpr? low = ScalarAggregateProjections.Read(value, 0, 4, layouts, sigs, provenGetter);
        HExpr? high = ScalarAggregateProjections.Read(value, 4, 4, layouts, sigs, provenGetter);
        if (low == null || high == null) return null;
        TypeSig u4 = sigs.Primitive(Il2CppTypeEnum.U4), u8 = sigs.Primitive(Il2CppTypeEnum.U8);
        HExpr Bits(HExpr component) => new HConv(HConvKind.U8,
            new HConv(HConvKind.U4, component) { Type = u4 }) { Type = u8 };
        var shifted = new HBinary(HBinaryOp.Shl, Bits(high),
            new HConst(32, sigs.Primitive(Il2CppTypeEnum.I4))) { Type = u8 };
        HExpr result = new HBinary(HBinaryOp.Or, Bits(low), shifted) { Type = u8 };
        return ((PrimitiveSig)target).Element == Il2CppTypeEnum.U8 ? result :
            new HConv(HConvKind.I8, result) { Type = target };
    }
}
