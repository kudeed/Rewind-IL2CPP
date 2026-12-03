using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Unity's FixedBytes backing store is an explicit-layout, fully covered
    // integer byte region. Prove every field and reject gaps, aliases, pointers,
    // references and unspecified nested layouts before indexing across fields.
    private bool FixedByteStorage(TypeSig type, int depth = 0)
    {
        if (depth > 8 || type.Definition is not { } definition ||
            definition.Assembly.Name != "Unity.Collections" ||
            !definition.Name.StartsWith("FixedBytes", StringComparison.Ordinal) ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size <= 0 || layout.Fields.Length == 0) return false;
        int end = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Offset != end || field.Size <= 0) return false;
            if (field.Type is PrimitiveSig)
            {
                if (IsFloat(field.Type) || BitsOf(field.Type) != field.Size * 8 ||
                    field.Size is not (1 or 2 or 4 or 8)) return false;
            }
            else if (!FixedByteStorage(field.Type, depth + 1)) return false;
            if (_p.Layouts.SizeOf(field.Type) is not { Known: true } size || size.Size != field.Size) return false;
            end += field.Size;
        }
        return end == layout.Size;
    }

    private bool FixedListStorage(TypeSig type, int size, out FieldSlot data, out TypeSig element)
    {
        data = default;
        element = _byte;
        if (type is not GenericInstSig list || list.Arguments.Length != 1 ||
            list.Definition.Assembly.Name != "Unity.Collections" ||
            list.Definition.ReflectionName is not ("Unity.Collections.FixedList32Bytes`1" or
                "Unity.Collections.FixedList64Bytes`1" or "Unity.Collections.FixedList128Bytes`1" or
                "Unity.Collections.FixedList512Bytes`1" or "Unity.Collections.FixedList4096Bytes`1")) return false;
        element = list.Arguments[0];
        if (element is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 } ||
            size is not (1 or 2 or 4 or 8) ||
            _p.Layouts.SizeOf(element) is not { Known: true } elementLayout || elementLayout.Size != size) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Fields.Length != 1) return false;
        data = layout.Fields[0];
        return data.Field.Name == "data" && data.Offset == 0 && data.Size == layout.Size && FixedByteStorage(data.Type);
    }

    // The raw address already contains the original getter's header displacement
    // and sign/zero extension. Keep that arithmetic and all existing bounds
    // checks; only replace the unresolved stack base by its declared data field.
    private Place? FixedListFrameElement(AddressParts address, int size)
    {
        if (address.BaseSem is not SFrame frame || size <= 0 ||
            address.Index != null && address.Scale != size) return null;
        long at;
        try { at = checked((long)frame.Offset + address.Offset); }
        catch (OverflowException) { return null; }
        var candidates = _frameTypes.Where(pair =>
            _p.Layouts.SizeOf(pair.Value) is { Known: true, Size: > 0 } layout &&
            at >= pair.Key && at < (long)pair.Key + layout.Size).ToArray();
        if (candidates.Length != 1) return null;
        var (start, type) = candidates[0];
        if (!FixedListStorage(type, size, out FieldSlot data, out TypeSig element)) return null;
        long inside = at - start - data.Offset;
        if (inside < 0 || inside + size > data.Size || inside % size != 0) return null;
        HExpr? index = address.Index == null ? null : Value(address.Index);
        if (index != null && (index.Type is not PrimitiveSig || IsFloat(index.Type))) return null;
        HExpr owner = new HLocal(FrameVar(start, type)) { Type = type };
        HExpr storage = new HField { Object = owner, Field = data.Field, DeclaringType = type, Type = data.Type };
        TypeSig pointerType = _m.Sigs.Pointer(element);
        HExpr pointer = new HConv(HConvKind.U, new HAddressOf(storage) { Type = _m.Sigs.ByRef(data.Type) }) { Type = pointerType };
        if (index != null)
        {
            HExpr displacement = new HConv(HConvKind.I, index) { Type = _nint };
            if (size != 1) displacement = new HBinary(HBinaryOp.Mul, displacement, new HConst(size, _int)) { Type = _nint };
            if (inside != 0) displacement = new HBinary(HBinaryOp.Add, displacement, new HConst(checked((int)inside), _int)) { Type = _nint };
            pointer = new HBinary(HBinaryOp.Add, pointer, displacement) { Type = pointerType };
        }
        else if (inside != 0)
            pointer = new HBinary(HBinaryOp.Add, pointer, new HConst(checked((int)inside), _int)) { Type = pointerType };
        return new PLocation(new HDeref(pointer) { Type = element }, element);
    }
}
