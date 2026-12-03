using Rewind.Analysis.Hir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// An integer register can hold a whole small value type. Recover its exact little-endian bits
    /// before applying native integer arithmetic; per-field arithmetic would lose carries, borrows
    /// and signed shifts. Floating fields contribute their exact IEEE bits, not a numeric conversion.
    /// Boolean fields are read through their byte storage so noncanonical representations stay exact.
    /// </summary>
    private HExpr? PackedInteger(HExpr whole, TypeSig target)
    {
        int bits = PackedIntegerWidth(target);
        if (bits == 0 || whole.Type is not { } type || !IsStructType(type) ||
            _m.Image.Arch is not (CpuArch.Arm64 or CpuArch.X64) ||
            _p.Layouts.Of(type) is not { Known: true, Size: > 0 and <= 8 } layout ||
            layout.Size * 8 < bits)
            return null; // The bits above a smaller aggregate are not established by its fields.

        List<Part>? Parts(HExpr owner)
        {
            var fields = new List<Part>();
            // Recorded fields retain declaration order. A later overlay can evade Leaves'
            // adjacent overlap check. Accept its ordinary view only after checking the sorted
            // complete byte coverage; otherwise require the full union proof below. Keep valid
            // nonoverlapping explicit layouts, including their existing Boolean-byte handling.
            bool distinct = Leaves(owner, type, 0, layout.Size, 0, fields);
            fields.Sort((a, b) => a.Offset.CompareTo(b.Offset));
            int covered = 0;
            foreach (Part field in fields)
            {
                if (field.Offset != covered || field.Size <= 0 || field.Size > layout.Size - covered)
                {
                    distinct = false;
                    break;
                }
                covered += field.Size;
            }
            if (distinct && covered == layout.Size) return fields;
            // Reuse the complete numeric-union proof, including every overlaid alternative.
            // The existing public-field-first view avoids introducing a private overlay access
            // where public scalar fields already cover these exact bytes.
            if (RegisterUnionLeaves(owner, type, 0, layout.Size) == null ||
                !UnionLeaves(owner, type, layout.Size, fields)) return null;
            return fields;
        }
        if (Parts(whole) is not { } parts) return null;
        parts.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        int end = 0;
        foreach (Part part in parts)
        {
            if (part.Offset != end || part.Size <= 0 || part.Offset + part.Size > layout.Size ||
                PackedFieldWidth(part.Value.Type) != part.Size * 8 &&
                (NoBitCasts || part.Size != 1 || !IsBool(part.Value.Type)))
                return null; // Padding, overlap, references and pointers are not inferred from bits.
            for (HExpr current = part.Value; !ReferenceEquals(current, whole);)
            {
                if (current is not HField { Object: { } owner } ||
                    owner.Type == null || !_p.Layouts.Of(owner.Type).Known)
                    return null;
                current = owner;
            }
            end += part.Size;
        }
        if (end != layout.Size) return null;

        // Reading each field directly could repeat a getter or observe different versions of memory.
        // A value copy gives all parts the same source evaluation, including nested value types.
        HVar snapshot = SnapshotOf(whole, type, _node?.Addr ?? 0);
        if (Parts(new HLocal(snapshot) { Type = type }) is not { } held)
            throw new InvalidOperationException("A verified integer layout changed while taking its snapshot.");
        for (int i = 0; i < held.Count; i++)
        {
            Part part = held[i];
            if (!IsBool(part.Value.Type)) continue;
            // ldfld bool followed by a truth conversion would normalize any nonzero byte. Read the
            // snapshot's actual field storage as U1 instead: 0x02 stays 0x02 under an AND with 0x01.
            // The address remains a managed byref and never escapes this immediate one-byte load.
            snapshot.AddressTaken = true;
            var address = new HAddressOf(part.Value) { Type = _m.Sigs.ByRef(part.Value.Type!) };
            held[i] = new Part(part.Offset, part.Size, new HDeref(address) { Type = _byte });
        }
        HExpr packed = CombineParts(held, layout.Size);
        HConvKind conversion = target is PrimitiveSig p ? p.Element switch
        {
            Il2CppTypeEnum.I1 => HConvKind.I1,
            Il2CppTypeEnum.U1 => HConvKind.U1,
            Il2CppTypeEnum.I2 => HConvKind.I2,
            Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => HConvKind.U2,
            Il2CppTypeEnum.I4 => HConvKind.I4,
            Il2CppTypeEnum.U4 => HConvKind.U4,
            Il2CppTypeEnum.I8 => HConvKind.I8,
            _ => HConvKind.U8,
        } : HConvKind.I8;
        return new HConv(conversion, packed) { Type = target };
    }

    private static int PackedFieldWidth(TypeSig? type) => type is PrimitiveSig p ? p.Element switch
    {
        Il2CppTypeEnum.R4 => 32,
        Il2CppTypeEnum.R8 => 64,
        _ => PackedIntegerWidth(type),
    } : PackedIntegerWidth(type);

    private static int PackedIntegerWidth(TypeSig? type)
    {
        if (type?.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig p ? p.Element switch
        {
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 8,
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => 16,
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 => 32,
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 => 64,
            _ => 0,
        } : 0;
    }
}
