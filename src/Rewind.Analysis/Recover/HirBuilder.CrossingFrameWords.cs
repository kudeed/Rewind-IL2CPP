using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Promotion can keep only the address-observed field of a larger native value.
    // An eight-byte spill may then straddle that field's boundary. Both original
    // 32-bit lanes still exist: one in the typed field and one beside it. Never
    // clip the spill to the owner, or give it an overlapping independent long.
    private Place? CrossingFrameWordPlace(int offset, int size)
    {
        if (size != 8 || (offset & 3) != 0 || (long)offset + size > int.MaxValue) return null;
        long end = (long)offset + size;
        bool crossesStruct = false;
        foreach (var (start, type) in _frameTypes)
        {
            var layout = _p.Layouts.SizeOf(type);
            if ((!layout.Known || layout.Size <= 0) && start < end) return null;
            if (start >= end || offset >= (long)start + layout.Size) continue;
            if (IsStructType(type) && (offset < start || end > (long)start + layout.Size)) crossesStruct = true;
        }
        if (!crossesStruct) return null;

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
                if (!NumericFrameRange(held.Value, at - held.Key, 4, 0)) return null;
                if (IsStructType(held.Value) &&
                    FieldPlace(new HTypeExpr(HTypeOp.Default, held.Value, null) { Type = held.Value },
                        held.Value, at - held.Key, 4) is not PLocation) return null;
            }
            foreach (var (start, width) in _rawCells)
                if (start < (long)at + 4 && at < (long)start + width && (start != at || width != 4)) return null;
            foreach (var (key, variable) in _frameVars)
            {
                var extent = _p.Layouts.SizeOf(variable.Type);
                if (!extent.Known || extent.Size <= 0 || key.Offset >= (long)at + 4 || at >= (long)key.Offset + extent.Size) continue;
                bool sameOwner = owners.Length == 1 && key.Offset == owners[0].Key && variable.Type.Key == owners[0].Value.Key;
                if (!sameOwner && (key.Offset != at || extent.Size != 4 || !NumericFrameRange(variable.Type, 0, 4, 0))) return null;
            }
        }
        Place low = FramePlace(offset, 4), high = FramePlace(offset + 4, 4);
        if (low is not PLocation first || high is not PLocation second ||
            !NumericFrameRange(first.Type, 0, 4, 0) || !NumericFrameRange(second.Type, 0, 4, 0)) return null;
        return new PPair(first.Location, second.Location);
    }
}
