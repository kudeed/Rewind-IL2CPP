using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A single original memset can initialize several adjacent complete stack
    // values. They need no invented larger owner or raw managed offset: each
    // already known value gets its ordinary typed default at the original fill.
    // Every native byte must belong to a named, recursively padding-free field.
    private bool TiledZeroExactRepresentation(TypeSig type, int depth = 0)
    {
        if (depth > 16 || Open(type) || !IsFixedNativeStorage(type) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent) return false;
        if (type is PrimitiveSig or PointerSig || type.Definition is { IsEnum: true }) return true;
        if (!IsStructType(type)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size != extent.Size || layout.Fields.Length is < 1 or > 4096) return false;
        int end = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Field.IsStatic || field.Offset != end || field.Size <= 0 ||
                (long)field.Offset + field.Size > extent.Size ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true } bytes || bytes.Size != field.Size ||
                !TiledZeroExactRepresentation(field.Type, depth + 1)) return false;
            end += field.Size;
        }
        return end == extent.Size;
    }

    private bool TryEmitTiledFrameZeroFill(Node toAddress, int size, ulong address)
    {
        if (TryEmitLeadingPaddingZeroFill(toAddress, size, address)) return true;
        if (TryEmitRepresentedTiledFrameZeroFill(toAddress, size, address)) return true;
        if (_ptr != 8 || size is <= 0 or > 1048576 || !IsFrameAddress(toAddress, out int start)) return false;
        long end = (long)start + size;
        var plan = new List<(int Start, TypeSig Type, int Size)>();
        long next = start;
        foreach (var (at, type) in _frameTypes.OrderBy(p => p.Key))
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= start) continue;
            if (at != next || (long)at + extent.Size > end || !TiledZeroExactRepresentation(type)) return false;
            plan.Add((at, type, extent.Size)); next += extent.Size;
            if (plan.Count > 256) return false;
        }
        if (plan.Count < 2 || next != end) return false;
        bool ExactView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= start) return true;
            return plan.Any(p => p.Start == at && p.Size == extent.Size && p.Type.Key == type.Key);
        }
        if (RefinedFrameTypes.Any(p => !ExactView(p.Key, p.Value)) ||
            _frameVars.Any(p => !ExactView(p.Key.Offset, p.Value.Type)) ||
            _rawCells.Any(p => p.Value <= 0 || p.Key < end && start < (long)p.Key + p.Value)) return false;
        // Validation is complete before emitting any assignment. A rejected
        // range leaves no partial defaults, new frame type, or hidden gap.
        foreach (var part in plan)
            Emit(new HAssign(new HLocal(FrameVar(part.Start, part.Type)) { Type = part.Type }, DefaultOf(part.Type)), address);
        return true;
    }
}
