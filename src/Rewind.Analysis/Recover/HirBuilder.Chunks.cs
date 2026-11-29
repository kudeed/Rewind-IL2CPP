using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A native subword read wholly inside one integral field, consumed as a number.
    /// Keep SChunk itself intact: the same captured bytes can still participate in a struct copy.
    /// Numeric consumers read the existing snapshot, never the original mutable location again.
    /// </summary>
    private HExpr? ScalarChunkValue(Node use, SChunk chunk)
    {
        if (chunk.Size is not (1 or 2 or 4 or 8) || chunk.Offset < 0 ||
            chunk.Snapshot.Type.Key != chunk.Type.Key || !IsStructType(chunk.Type))
            return null;

        // ExtendSem/TruncSem deliberately preserve nonnumeric meanings. Reapply only a proved
        // chain of integer width operations here, at the point where the bytes become a number.
        // A different origin/operation must not inherit the original load's numeric meaning.
        var conversions = new List<Node>();
        Node source = use;
        while (source.Op is Op.ZExt or Op.SExt or Op.Trunc)
        {
            if (conversions.Count >= 32 || source.In.Length != 1 ||
                !source.Type.IsInt() || !source.In[0].Type.IsInt())
                return null;
            int from = source.In[0].Type.Bits(), to = source.Type.Bits();
            if (!ChunkIntegerWidth(from) || !ChunkIntegerWidth(to) ||
                (source.Op == Op.Trunc ? to >= from : to <= from))
                return null;
            conversions.Add(source);
            source = source.In[0];
        }
        if (source.Op != Op.Load || !source.Type.IsInt() || source.Type.Bits() != chunk.Size * 8 ||
            !_sem.TryGetValue(source, out Sem? original) || !ReferenceEquals(original, chunk))
            return null;

        TypeLayout layout = _p.Layouts.Of(chunk.Type);
        long end = (long)chunk.Offset + chunk.Size;
        if (!layout.Known || end > layout.Size) return null;

        // Ambiguous unions, padding, a cross-field read, references, Boolean normalization and
        // pointer-size-dependent fields are deliberately outside this scalar extraction rule.
        FieldSlot? selected = null;
        foreach (FieldSlot slot in layout.Fields)
        {
            long fieldEnd = (long)slot.Offset + slot.Size;
            if (slot.Offset >= end || fieldEnd <= chunk.Offset) continue;
            if (selected != null || slot.Offset < 0 || slot.Offset > chunk.Offset || fieldEnd < end)
                return null;
            selected = slot;
        }
        if (selected is not { } field || field.Field.IsStatic) return null;
        TypeSig scalar = field.Type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }
            ? underlying : field.Type;
        if (scalar is not PrimitiveSig primitive || primitive.Element is not
            (Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
             Il2CppTypeEnum.Char or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
             Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8) ||
            BitsOf(scalar) != field.Size * 8)
            return null;

        HExpr held = new HLocal(chunk.Snapshot) { Type = chunk.Type };
        HExpr member = new HField
        {
            Object = held, Field = field.Field, DeclaringType = chunk.Type, Type = field.Type
        };
        int width = chunk.Size * 8;
        HExpr value = ExtractPart(BitsOfValue(member, field.Size), chunk.Offset - field.Offset,
            chunk.Size, ChunkUnsignedType(width));

        for (int i = conversions.Count - 1; i >= 0; i--)
        {
            Node conversion = conversions[i];
            int from = conversion.In[0].Type.Bits(), to = conversion.Type.Bits();
            if (conversion.Op == Op.Trunc)
            {
                value = to == 1
                    ? new HCompare(HCompareOp.Ne,
                        new HBinary(HBinaryOp.And, value, new HConst(1, _int)) { Type = value.Type },
                        new HConst(0, _int)) { Type = _bool }
                    : ChunkNarrow(value, to, signed: false);
            }
            else if (conversion.Op == Op.ZExt)
            {
                value = from == 1 ? value : ChunkNarrow(value, from, signed: false);
                value = new HConv(to == 64 ? HConvKind.U8 : HConvKind.U4, value)
                    { Type = to == 64 ? _ulong : _uint };
            }
            else if (from == 1)
            {
                // Sign-extending a one-bit value produces -1, not Boolean's usual numeric 1.
                TypeSig signedType = to == 64 ? _long : _int;
                value = new HSelect(value, new HConst(to == 64 ? (object)(-1L) : -1, signedType),
                    new HConst(to == 64 ? (object)0L : 0, signedType)) { Type = signedType };
            }
            else
            {
                value = ChunkNarrow(value, from, signed: true);
                value = new HConv(to == 64 ? HConvKind.I8 : HConvKind.I4, value)
                    { Type = to == 64 ? _long : _int };
            }
        }
        return value;
    }

    private static bool ChunkIntegerWidth(int bits) => bits is 1 or 8 or 16 or 32 or 64;

    private TypeSig ChunkUnsignedType(int bits) => bits switch
    {
        8 => _byte, 16 => _ushort, 32 => _uint, _ => _ulong,
    };

    private HExpr ChunkNarrow(HExpr value, int bits, bool signed)
    {
        HConvKind kind = (bits, signed) switch
        {
            (8, false) => HConvKind.U1, (8, true) => HConvKind.I1,
            (16, false) => HConvKind.U2, (16, true) => HConvKind.I2,
            (32, false) => HConvKind.U4, (32, true) => HConvKind.I4,
            (_, false) => HConvKind.U8, _ => HConvKind.I8,
        };
        TypeSig type = signed ? bits switch { 8 => _sbyte, 16 => _short, 32 => _int, _ => _long }
            : ChunkUnsignedType(bits);
        return new HConv(kind, value) { Type = type };
    }
}
