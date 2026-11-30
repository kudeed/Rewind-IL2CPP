using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This is a native byte-operation contract. It admits only fixed primitive
    // value layouts whose recorded and recomputed field offsets agree. Native
    // padding is copied as actual bytes, never defaulted or discarded. Runtime
    // containers, pointers, managed references and open/generic owners fail.
    private bool ExactValueByteLayout(TypeSig type, HashSet<TypeSig> active, int depth = 0)
    {
        if (_ptr != 8 || depth > 16 || Open(type) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent) return false;
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying })
            return ExactValueByteLayout(underlying, active, depth + 1) &&
                _p.Layouts.SizeOf(underlying).Size == extent.Size;
        if (type is not TypeDefSig { Definition: var definition } || !definition.IsValueType ||
            definition.IsGenericDefinition ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout || !active.Add(type)) return false;
        try
        {
            TypeLayout layout = _p.Layouts.Of(type);
            FieldDef[] fields = definition.Fields.Where(field => !field.IsStatic).ToArray();
            if (!layout.Known || layout.Size != extent.Size || fields.Length == 0 ||
                fields.Length != layout.Fields.Length) return false;
            long cursor = 0; int alignment = 1;
            foreach (FieldDef field in fields)
            {
                FieldSlot[] matches = layout.Fields.Where(slot => ReferenceEquals(slot.Field, field)).ToArray();
                if (matches.Length != 1 || field.Type.ContainsGenericParameter) return false;
                FieldSlot slot = matches[0]; var bytes = _p.Layouts.SizeOf(slot.Type);
                if (!bytes.Known || bytes.Size != slot.Size || bytes.Align <= 0 ||
                    field.Offset - _header != slot.Offset || !ExactValueByteLayout(slot.Type, active, depth + 1)) return false;
                int align = definition.PackingSize > 0 ? Math.Min(definition.PackingSize, bytes.Align) : bytes.Align;
                cursor = (cursor + align - 1) / align * align;
                if (cursor != slot.Offset) return false;
                cursor += slot.Size; alignment = Math.Max(alignment, align);
            }
            return alignment == layout.Align && (cursor + alignment - 1) / alignment * alignment == layout.Size;
        }
        finally { active.Remove(type); }
    }

    private HExpr? ExactValueByteAddress(Node address, int size)
    {
        if (size is <= 0 or > 65536) return null;
        AddressParts parts = Decompose(address);
        if (parts.Scale < 0 || parts.Index != null || parts.Offset < int.MinValue || parts.Offset > int.MaxValue) return null;
        HExpr? location = null; TypeSig? type = null; int offset = checked((int)parts.Offset);
        if (parts.BaseSem is SRef reference)
        { location = reference.Location; type = reference.Type; }
        else if (parts.BaseSem is SFrame frame)
        {
            long absolute = (long)frame.Offset + offset;
            if (absolute < int.MinValue || absolute > int.MaxValue) return null;
            int at = (int)absolute;
            if (FrameObjectAt(at) is not int start || !_frameTypes.TryGetValue(start, out type)) return null;
            location = new HLocal(FrameVar(start, type)) { Type = type };
            offset = at - start;
        }
        else return null;
        // A pure value embedded in a larger runtime-bearing owner remains a
        // valid independent object: address its real field, never its parent's
        // original constant offset (which can change in the Editor layout).
        for (int depth = 0; depth < 16; depth++)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || offset < 0 || (long)offset + size > extent.Size) return null;
            if (ExactValueByteLayout(type, []))
            {
                TypeSig pointer = _m.Sigs.Pointer(_byte);
                HExpr result = new HConv(HConvKind.U, new HAddressOf(location) { Type = _m.Sigs.ByRef(type) }) { Type = pointer };
                return offset == 0 ? result : new HBinary(HBinaryOp.Add, result,
                    new HConst((long)offset, _long)) { Type = pointer };
            }
            if (!IsStructType(type)) return null;
            FieldSlot[] matches = _p.Layouts.Of(type).Fields.Where(field => field.Offset <= offset &&
                (long)field.Offset + field.Size >= (long)offset + size).ToArray();
            if (matches.Length != 1) return null;
            FieldSlot field = matches[0];
            if (field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                (field.Field.Attrs & FieldDef.AccessMask) != 6 &&
                    !ReferenceEquals(field.Field.DeclaringType, _method.DeclaringType)) return null;
            location = new HField { Object = location, DeclaringType = type, Field = field.Field, Type = field.Type };
            type = field.Type; offset -= field.Offset;
        }
        return null;
    }
}
