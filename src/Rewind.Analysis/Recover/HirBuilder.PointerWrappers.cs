using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A whole pointer-sized value type with exactly one pointer field is carried as that pointer in
    /// an integer register. Only unwrap its value; the address of such a struct is still its storage.
    /// </summary>
    private HExpr? PointerWrapperValue(HExpr value)
    {
        if (_ptr != 8 || _m.Image.Arch is not (CpuArch.Arm64 or CpuArch.X64)) return null;
        HExpr current = value;
        for (int depth = 0; depth < 8; depth++)
        {
            if (current.Type is not { } type || !IsStructType(type) ||
                !Nameable(type) || Open(type) || type is TypeDefSig { Definition.IsGenericDefinition: true } ||
                _p.Layouts.Of(type) is not { Known: true, Size: 8, DataSize: 8, Fields.Length: 1 } layout ||
                layout.Fields[0] is not { Offset: 0, Size: 8 } slot)
                return null;
            // The computed layout must account for every instance field, with no missing/overlaid bytes.
            FieldDef[] fields = type.Definition!.Fields.Where(f => !f.IsStatic).ToArray();
            if (fields.Length != 1 || !ReferenceEquals(fields[0], slot.Field)) return null;
            TypeSig declared = _m.Sigs.Substitute(slot.Field.Type, type is GenericInstSig g ? g.Arguments : [], []);
            if (declared.Key != slot.Type.Key || !Nameable(slot.Type) || Open(slot.Type)) return null;
            // Owned type parameters behind a pointer do not change its storage width. Each enclosing
            // value still has to prove the complete, single-pointer layout; an inline T never qualifies.
            current = new HField { Object = current, Field = slot.Field, DeclaringType = type, Type = slot.Type };
            if (slot.Type is PointerSig) return current;
            // Managed references, byrefs and untyped integers are not interchangeable with native pointers.
            if (!IsStructType(slot.Type)) return null;
        }
        return null;
    }

    private HExpr? PointerWrapperNumber(HExpr value, TypeSig target)
    {
        HConvKind? conversion = target is PrimitiveSig p ? p.Element switch
        {
            Il2CppTypeEnum.I1 => HConvKind.I1, Il2CppTypeEnum.U1 => HConvKind.U1,
            Il2CppTypeEnum.I2 => HConvKind.I2, Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => HConvKind.U2,
            Il2CppTypeEnum.I4 => HConvKind.I4, Il2CppTypeEnum.U4 => HConvKind.U4,
            Il2CppTypeEnum.I8 => HConvKind.I8, Il2CppTypeEnum.U8 => HConvKind.U8,
            Il2CppTypeEnum.I => HConvKind.I, Il2CppTypeEnum.U => HConvKind.U,
            _ => null,
        } : null;
        if (conversion is not { } kind || PointerWrapperValue(value) is not { } pointer) return null;
        return new HConv(kind, pointer) { Type = target };
    }
}
