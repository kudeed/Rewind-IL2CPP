using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record NumericWindowSlice(HExpr Field, TypeSig Type, int Width, int Shift, int Bytes, int Output);

    // An unaligned native word may cut through several floating-point fields.
    // Every requested byte must belong to a known numeric scalar. Padding,
    // references, pointers, bool normalization and overlapping layouts are excluded.
    private List<NumericWindowSlice>? NumericWindow(HExpr owner, TypeSig type, int offset, int size, bool writing)
    {
        if (offset < 0 || size is < 1 or > 8) return null;
        var result = new List<NumericWindowSlice>();
        bool Visit(HExpr value, TypeSig current, int at, int depth)
        {
            if (depth > 12) return false;
            var layout = _p.Layouts.SizeOf(current);
            if (!layout.Known || layout.Size <= 0) return false;
            long end = (long)at + layout.Size, wantedEnd = (long)offset + size;
            if (at >= wantedEnd || end <= offset) return true;
            if (current is PrimitiveSig primitive)
            {
                if (primitive.Element is not (Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                    Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char or
                    Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                    Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8) || layout.Size is not (1 or 2 or 4 or 8)) return false;
                int first = Math.Max(offset, at), last = (int)Math.Min(wantedEnd, end);
                result.Add(new(value, current, layout.Size, first - at, last - first, first - offset));
                return true;
            }
            if (!IsStructType(current) || Open(current)) return false;
            var fields = _p.Layouts.Of(current).Fields.OrderBy(f => f.Offset).ToArray();
            int previous = 0;
            foreach (FieldSlot field in fields)
            {
                if (field.Offset < previous || field.Size <= 0 || (long)field.Offset + field.Size > layout.Size ||
                    field.Field.IsStatic) return false;
                previous = field.Offset + field.Size;
                if ((long)at + field.Offset >= wantedEnd || (long)at + previous <= offset) continue;
                if (writing && (field.Field.Attrs & FieldDef.InitOnly) != 0) return false;
                var expression = new HField { Object = value, DeclaringType = current, Field = field.Field, Type = field.Type };
                if (!Visit(expression, field.Type, checked(at + field.Offset), depth + 1)) return false;
            }
            return true;
        }
        if (!Visit(owner, type, 0, 0)) return null;
        int covered = 0;
        foreach (var slice in result.OrderBy(s => s.Output))
        {
            if (slice.Output != covered || slice.Bytes <= 0) return null;
            covered += slice.Bytes;
        }
        return covered == size ? result : null;
    }

    private HExpr WindowU8(HExpr value) => new HConv(HConvKind.U8, value) { Type = _ulong };
    private HExpr WindowConst(ulong bits) => new HConst(unchecked((long)bits), _ulong);
    private HExpr WindowShift(HExpr value, int bytes, bool left) => bytes == 0 ? value :
        new HBinary(left ? HBinaryOp.Shl : HBinaryOp.ShrUn, value, new HConst(bytes * 8, _int)) { Type = _ulong };
    private static ulong WindowMask(int bytes) => bytes == 8 ? ulong.MaxValue : (1UL << (bytes * 8)) - 1;

    private HExpr? ReadNumericWindow(HExpr owner, TypeSig type, int offset, int size)
    {
        if (NumericWindow(owner, type, offset, size, false) is not { } slices) return null;
        HExpr? combined = null;
        foreach (var slice in slices)
        {
            HExpr bits = WindowShift(WindowU8(BitsOfValue(slice.Field, slice.Width)), slice.Shift, false);
            bits = new HBinary(HBinaryOp.And, bits, WindowConst(WindowMask(slice.Bytes))) { Type = _ulong };
            bits = WindowShift(bits, slice.Output, true);
            combined = combined == null ? bits : new HBinary(HBinaryOp.Or, combined, bits) { Type = _ulong };
        }
        return combined;
    }

    private bool EmitNumericWindowStore(PChunk destination, Node value, ulong address)
    {
        if (value.Type.Bytes() != destination.Size || !StablePartialCopyOwner(destination.Owner, true) ||
            NumericWindow(destination.Owner, destination.OwnerType, destination.Offset, destination.Size, true) is not { } slices)
            return false;
        static bool Integer(TypeSig? type) => type is PrimitiveSig { Element:
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 };
        Sem saved = Eval(value);
        HExpr originalBits;
        if (saved is SVal numeric && Integer(numeric.Type)) originalBits = numeric.Expr;
        else if (saved is SParts parts && parts.Size == destination.Size)
        {
            int covered = 0;
            foreach (Part part in parts.Parts.OrderBy(p => p.Offset))
            {
                if (part.Offset != covered || part.Size is not (1 or 2 or 4 or 8) ||
                    !Integer(part.Value.Type) || _p.Layouts.SizeOf(part.Value.Type!) is not { Known: true, Size: var width } ||
                    width != part.Size) return false;
                covered += part.Size;
            }
            // These are captured, fully represented bytes, not sparse fragments.
            // Combining them preserves the original load, including high bits.
            if (covered != destination.Size) return false;
            originalBits = CombineParts(parts.Parts, destination.Size);
        }
        else return false;
        HVar captured = _h.NewLocal(_ulong, "wordBits");
        Emit(new HAssign(new HLocal(captured) { Type = _ulong },
            WindowU8(BitsOfValue(originalBits, destination.Size))), address);
        foreach (var slice in slices)
        {
            HExpr bits = WindowShift(new HLocal(captured) { Type = _ulong }, slice.Output, false);
            bits = new HBinary(HBinaryOp.And, bits, WindowConst(WindowMask(slice.Bytes))) { Type = _ulong };
            bits = WindowShift(bits, slice.Shift, true);
            if (slice.Bytes != slice.Width)
            {
                ulong mask = WindowMask(slice.Bytes) << (slice.Shift * 8);
                HExpr kept = new HBinary(HBinaryOp.And, WindowU8(BitsOfValue(slice.Field, slice.Width)), WindowConst(~mask)) { Type = _ulong };
                bits = new HBinary(HBinaryOp.Or, kept, bits) { Type = _ulong };
            }
            Emit(new HAssign(slice.Field, ValueFromBits(bits, slice.Type, slice.Width)), address);
        }
        return true;
    }
}
