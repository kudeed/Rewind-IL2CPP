using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Promotion can keep only the address-observed field of a larger native value.
    // An eight-byte spill may then straddle that field's boundary. Both original
    // 32-bit lanes still exist: one in the typed field and one beside it. Never
    // clip the spill to the owner, or give it an overlapping independent long.
    private Sem? CrossingFrameWordRead(Node load)
    {
        if (load.Op != Op.Load || load.Type != VT.I64 || load.In.Length != 1 ||
            !IsFrameAddress(load.In[0], out int at)) return null;
        return CrossingFrameWordPlace(at, 8, load) is PPair pair ? new SPair(pair.Low, pair.High) : null;
    }

    private Place? CrossingFrameWordPlace(int offset, int size, Node? originalLoad = null)
    {
        if (size != 8 || (offset & 3) != 0 || (long)offset + size > int.MaxValue) return null;
        long end = (long)offset + size;
        // Only an actual original load may consume a computed slice. Stores and
        // ABI location probes still require assignable locations for both lanes.
        bool readIntegerSlices = originalLoad is { Op: Op.Load, Type: VT.I64 } load &&
            load.In.Length == 1 && IsFrameAddress(load.In[0], out int loadAt) && loadAt == offset;
        bool IntegerSlice(TypeSig type, int shift) => readIntegerSlices && shift is 0 or 4 &&
            type is PrimitiveSig { Element: Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 };

        bool crossesTypedBoundary = false;
        foreach (var (start, type) in _frameTypes)
        {
            var layout = _p.Layouts.SizeOf(type);
            if ((!layout.Known || layout.Size <= 0) && start < end) return null;
            if (start >= end || offset >= (long)start + layout.Size) continue;
            // An address-observed four-byte primitive also owns only its four
            // real bytes. A word spanning it and the neighboring raw integer
            // must retain both lanes, even when only the first is in _frameTypes.
            // The same per-lane numeric, overlap and assignability proofs below
            // still apply; no pointer, partial field or padding is manufactured.
            bool numericScalar = type is PrimitiveSig && layout.Size == 4 && NumericFrameRange(type, 0, 4, 0);
            if ((IsStructType(type) || numericScalar) &&
                (offset < start || end > (long)start + layout.Size)) crossesTypedBoundary = true;
        }
        if (!crossesTypedBoundary) return null;

        // Prove each lane before constructing any locations. A pointer/reference,
        // a partial scalar, padding, a union, or contradictory retained frame view
        // does not acquire a numerical field interpretation from the byte count.
        for (int lane = 0; lane < 2; lane++)
        {
            int at = offset + lane * 4;
            var owners = _frameTypes.Where(p =>
                _p.Layouts.SizeOf(p.Value) is { Known: true, Size: > 0 } extent &&
                p.Key < (long)at + 4 && at < (long)p.Key + extent.Size).ToArray();
            if (owners.Length > 1) return null;
            if (owners.Length == 1)
            {
                var held = owners[0];
                if (!NumericFrameRange(held.Value, at - held.Key, 4, 0) && !IntegerSlice(held.Value, at - held.Key)) return null;
                if (IsStructType(held.Value) &&
                    FieldPlace(new HTypeExpr(HTypeOp.Default, held.Value, null) { Type = held.Value },
                        held.Value, at - held.Key, 4) is not PLocation) return null;
            }
            foreach (var (start, width) in _rawCells)
                if (start < (long)at + 4 && at < (long)start + width && (start != at || width != 4) &&
                    !(readIntegerSlices && width == 8 && at >= start && (long)at + 4 <= (long)start + width)) return null;
            foreach (var (key, variable) in _frameVars)
            {
                var extent = _p.Layouts.SizeOf(variable.Type);
                if (!extent.Known || extent.Size <= 0 || key.Offset >= (long)at + 4 || at >= (long)key.Offset + extent.Size) continue;
                bool sameOwner = owners.Length == 1 && key.Offset == owners[0].Key && variable.Type.Key == owners[0].Value.Key;
                if (!sameOwner && (key.Offset != at || extent.Size != 4 || !NumericFrameRange(variable.Type, 0, 4, 0)) &&
                    !IntegerSlice(variable.Type, at - key.Offset)) return null;
            }
        }
        Place low = FramePlace(offset, 4), high = FramePlace(offset + 4, 4);
        HExpr? ReadLane(Place place)
        {
            if (place is PLocation location)
            {
                if (NumericFrameRange(location.Type, 0, 4, 0)) return location.Location;
                if (IntegerSlice(location.Type, 0)) return new HConv(HConvKind.I4, location.Location) { Type = _int };
            }
            if (place is PBits bits && bits.Size == 4 && IntegerSlice(bits.Variable.Type, bits.Shift))
            {
                HExpr whole = new HLocal(bits.Variable) { Type = bits.Variable.Type };
                if (bits.Shift != 0)
                    whole = new HBinary(HBinaryOp.ShrUn, whole, new HConst(bits.Shift * 8, _int)) { Type = bits.Variable.Type };
                return new HConv(HConvKind.I4, whole) { Type = _int };
            }
            return null;
        }
        HExpr? first = ReadLane(low), second = ReadLane(high);
        return first is not null && second is not null ? new PPair(first, second) : null;
    }
}
