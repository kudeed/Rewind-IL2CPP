using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A native temporary may hold only a proper prefix. Learn separate complete
    // source fields, never a whole owner extending into the adjacent destination.
    private bool TryEmitZeroPrefixFrameCopy(Node toAddress, Node fromAddress, int size, ulong address)
    {
        if (size <= 0 || !IsFrameAddress(toAddress, out int target) || !IsFrameAddress(fromAddress, out int source) ||
            (long)target < (long)source + size && (long)source < (long)target + size ||
            !_frameTypes.TryGetValue(target, out TypeSig? owner) || !IsStructType(owner) || Open(owner) ||
            !IsFixedNativeStorage(owner)) return false;
        var layout = _p.Layouts.Of(owner);
        if (!layout.Known || size >= layout.Size || !PartialPaddingUnobserved(target, owner, 0, size)) return false;
        var fields = layout.Fields.Where(f => f.Offset < size).OrderBy(f => f.Offset).ToArray();
        if (fields.Length < 2) return false;
        int cursor = 0;
        bool zeroWitness = false;
        foreach (var field in fields)
        {
            if (field.Offset < cursor || field.Size <= 0 || (long)field.Offset + field.Size > size ||
                field.Field.IsStatic || (field.Field.Attrs & FieldDef.AccessMask) != 6 ||
                (field.Field.Attrs & FieldDef.InitOnly) != 0) return false;
            if (field.Offset > cursor)
            {
                if (!ProvenZeroCopyRange(source, cursor, field.Offset - cursor)) return false;
                zeroWitness = true;
            }
            cursor = field.Offset + field.Size;
        }
        if (cursor != size) return false;
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var (at, type) in views)
            {
                var extent = _p.Layouts.SizeOf(type);
                if (!extent.Known || extent.Size <= 0) return false;
                if (at >= (long)source + size || (long)at + extent.Size <= source) continue;
                if (at < source || (long)at + extent.Size > (long)source + size) return false;
                int offset = at - source;
                if (fields.Any(f => offset >= f.Offset && (long)offset + extent.Size <= (long)f.Offset + f.Size &&
                    CompatibleCopiedFrameView(f.Type, offset - f.Offset, type, extent.Size))) continue;
                if (!ProvenZeroCopyRange(source, offset, extent.Size)) return false;
                zeroWitness = true;
            }
        // Every source field byte must already have a typed storage view or
        // an original dominating zero write. A missing field is not default(T).
        foreach (var field in fields)
        {
            var covered = new bool[field.Size];
            foreach (var (at, type) in _frameTypes)
            {
                int bytes = _p.Layouts.SizeOf(type).Size;
                long begin = Math.Max((long)source + field.Offset, at);
                long end = Math.Min((long)source + field.Offset + field.Size, (long)at + bytes);
                for (long b = begin; b < end; b++) covered[(int)(b - source - field.Offset)] = true;
            }
            for (int b = 0; b < covered.Length;)
            {
                if (covered[b]) { b++; continue; }
                int first = b;
                while (b < covered.Length && !covered[b]) b++;
                if (!ProvenZeroCopyRange(source, field.Offset + first, b - first)) return false;
                zeroWitness = true;
            }
        }
        // Restrict this entrance to the zero-storage case, not arbitrary partial copies.
        if (!zeroWitness) return false;
        bool changed = fields.Any(f => !_frameTypes.TryGetValue(checked(source + f.Offset), out TypeSig? held) || held.Key != f.Type.Key) ||
            _frameTypes.Any(p => p.Key >= source && p.Key < (long)source + size && !fields.Any(f => source + f.Offset == p.Key));
        if (changed)
        {
            foreach (int at in _frameTypes.Keys.Where(at => at >= source && at < (long)source + size).ToArray()) _frameTypes.Remove(at);
            foreach (int at in RefinedFrameTypes.Keys.Where(at => at >= source && at < (long)source + size).ToArray()) RefinedFrameTypes.Remove(at);
            foreach (var field in fields)
            {
                int at = checked(source + field.Offset);
                _frameTypes[at] = field.Type;
                RefinedFrameTypes[at] = field.Type;
            }
            FrameTypesRefined = true;
            return false; // preceding stores/fills must be rebuilt first
        }
        HExpr destination = new HLocal(FrameVar(target, owner)) { Type = owner };
        foreach (var field in fields)
        {
            HExpr value = new HLocal(FrameVar(checked(source + field.Offset), field.Type)) { Type = field.Type };
            HExpr member = new HField { Object = destination, DeclaringType = owner, Field = field.Field, Type = field.Type };
            Emit(new HAssign(member, value), address);
        }
        _h.Notes.Add($"partial zero-storage copy preserved {size} bytes as complete fields; owner tail unchanged");
        return true;
    }
}
