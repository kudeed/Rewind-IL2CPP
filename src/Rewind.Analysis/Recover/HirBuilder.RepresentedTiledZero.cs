using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This is an original all-zero fill, not an inference from default locals.
    // Every byte is an original field or a certified physical alignment hole.
    private bool RepresentedZeroCompleteLayout(TypeSig type, int depth = 0)
    {
        if (depth > 16 || Open(type) || !IsFixedNativeStorage(type) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent) return false;
        if (type is PrimitiveSig or PointerSig || type.Definition is { IsEnum: true }) return true;
        if (!IsStructType(type)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size != extent.Size || layout.Fields.Length is < 1 or > 4096) return false;
        int next = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Field.IsStatic || field.Offset < next || field.Size <= 0 ||
                (long)field.Offset + field.Size > extent.Size ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true } bytes || bytes.Size != field.Size ||
                !RepresentedZeroCompleteLayout(field.Type, depth + 1)) return false;
            for (int at = next; at < field.Offset; at++)
                if (!IsPadding(type, at, 1)) return false;
            next = checked(field.Offset + field.Size);
        }
        for (int at = next; at < extent.Size; at++)
            if (!IsPadding(type, at, 1)) return false;
        return true;
    }

    private bool TryEmitRepresentedTiledFrameZeroFill(Node toAddress, int size, ulong address)
    {
        if (_ptr != 8 || size is <= 0 or > 65536 || !IsFrameAddress(toAddress, out int start)) return false;
        long end = (long)start + size, next = start;
        var plan = new List<(int Start, TypeSig Type, int Size, List<RepresentedCopyPadding> Padding)>();
        int paddingCount = 0;
        foreach (var (at, type) in _frameTypes.OrderBy(p => p.Key))
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= start) continue;
            if (at != next || (long)at + extent.Size > end) return false;
            List<RepresentedCopyPadding> padding = [];
            if (!TiledZeroExactRepresentation(type))
            {
                if (!RepresentedZeroCompleteLayout(type)) return false;
                TypeLayout layout = _p.Layouts.Of(type);
                var proved = PlanOriginalPaddingCopy(type, 0, extent.Size,
                    layout.Fields.OrderBy(f => f.Offset).ToArray(),
                    (relative, width) => relative >= 0 && width > 0 && (long)relative + width <= extent.Size);
                if (proved is not { Count: > 0 }) return false;
                padding = proved; paddingCount += proved.Count;
            }
            plan.Add((at, type, extent.Size, padding)); next += extent.Size;
            if (plan.Count > 256) return false;
        }
        if (plan.Count < 2 || next != end || paddingCount == 0) return false;
        bool ExactView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= end || (long)at + extent.Size <= start) return true;
            return plan.Any(p => p.Start == at && p.Size == extent.Size && p.Type.Key == type.Key);
        }
        if (RefinedFrameTypes.Any(p => !ExactView(p.Key, p.Value)) ||
            _frameVars.Any(p => !ExactView(p.Key.Offset, p.Value.Type)) ||
            _rawCells.Any(p => p.Value <= 0 || p.Key < end && start < (long)p.Key + p.Value) ||
            _stackBuffers.Any(p => p.Key < end && start < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < end && start < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size)))
            return false;
        foreach (var part in plan)
        {
            HExpr owner = new HLocal(FrameVar(part.Start, part.Type)) { Type = part.Type };
            Emit(new HAssign(owner, DefaultOf(part.Type)), address);
            // Registered fields are explicit source dependencies and are set
            // to the zero bytes of this original memset at this exact point.
            EmitOriginalPaddingCopyWrites(owner, part.Type, part.Padding, address);
        }
        return true;
    }
}
