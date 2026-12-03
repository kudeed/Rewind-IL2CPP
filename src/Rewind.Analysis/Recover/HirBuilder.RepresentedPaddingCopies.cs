using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A copied struct range can contain live complete fields and original
    // zeroed alignment holes. Preserve those holes as real backing fields;
    // never infer zero from managed initialization or a typed-call signature.
    private bool TryEmitRepresentedPaddingCopy(Node toAddress, Node fromAddress, int size, ulong address)
    {
        if (size is <= 0 or > 65536 || !IsFrameAddress(toAddress, out int target) ||
            !IsFrameAddress(fromAddress, out int source) ||
            (long)target < (long)source + size && source < (long)target + size ||
            FrameObjectAt(target) is not int ownerStart ||
            !_frameTypes.TryGetValue(ownerStart, out TypeSig? owner) ||
            owner is not TypeDefSig || Open(owner) || !IsFixedNativeStorage(owner) ||
            !ReferenceEquals(owner.Definition!.Assembly, _method.DeclaringType.Assembly))
            return false;
        int offset = target - ownerStart;
        TypeLayout layout = _p.Layouts.Of(owner);
        if (!layout.Known || offset < 0 || (long)offset + size > layout.Size) return false;
        FieldSlot[] fields = layout.Fields.Where(f => f.Offset < (long)offset + size &&
            offset < (long)f.Offset + f.Size).OrderBy(f => f.Offset).ToArray();
        if (fields.Length == 0 || fields.Any(f => f.Size <= 0 || f.Offset < offset ||
            (long)f.Offset + f.Size > (long)offset + size || f.Field.IsStatic ||
            (f.Field.Attrs & FieldDef.InitOnly) != 0 ||
            (f.Field.Attrs & FieldDef.AccessMask) != 6 &&
                !ReferenceEquals(f.Field.DeclaringType, _method.DeclaringType)))
            return false;
        bool Reject(string reason)
        {
            string note = $"original represented-copy proof at 0x{address:X}: {reason}";
            if (!_h.Notes.Contains(note)) _h.Notes.Add(note);
            return false;
        }
        var padding = PlanOriginalPaddingCopy(owner, offset, size, fields,
            (relative, width) => ProvenZeroCopyRange(source, relative, width));
        if (padding is not { Count: > 0 }) return Reject("original zero/padding certificate unavailable");
        // All source values are real, complete fields. For any missing or
        // differently typed field use the existing initialization certificate.
        foreach (FieldSlot field in fields)
        {
            int at = checked(source + field.Offset - offset);
            if (!_frameTypes.TryGetValue(at, out TypeSig? held) || held.Key != field.Type.Key)
                if (!ProvenZeroCopyRange(source, field.Offset - offset, field.Size) &&
                    !ProvenCompatibleFieldCopy(source, field.Offset - offset, field.Type, field.Size))
                    return Reject($"source field {field.Field.Name}@{field.Offset} ({field.Type.Key}) has neither a full zero proof nor a compatible initialized view");
        }
        var sourceViews = fields.Select(f => (At: checked(source + f.Offset - offset), Type: f.Type, Size: f.Size)).ToList();
        sourceViews.AddRange(padding.Where(p => p.Path.Length == 0).Select(p =>
            (At: checked(source + p.RelativeOffset - offset), Type: p.Field.Type, Size: p.Size)));
        bool CoveredView(int at, TypeSig type)
        {
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= (long)source + size || (long)at + extent.Size <= source) return true;
            if (at < source || (long)at + extent.Size > (long)source + size || !IsFixedNativeStorage(type))
                return false;
            if (sourceViews.Any(p => p.At == at && p.Type.Key == type.Key && p.Size == extent.Size)) return true;
            if (fields.Any(f => at >= source + f.Offset - offset &&
                (long)at + extent.Size <= (long)source + f.Offset - offset + f.Size &&
                CompatibleCopiedFrameView(f.Type, at - source - f.Offset + offset, type, extent.Size) &&
                ProvenCompatibleFieldCopy(source, f.Offset - offset, f.Type, f.Size))) return true;
            return ProvenZeroCopyRange(source, at - source, extent.Size);
        }
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var view in views)
                if (!CoveredView(view.Key, view.Value)) return Reject($"source view {view.Key}:{view.Value.Key} is incompatible");
        foreach (var view in _frameVars)
            if (!CoveredView(view.Key.Offset, view.Value.Type))
                return Reject($"emitted source view {view.Key.Offset}:{view.Value.Type.Key} is incompatible");
        bool hasRawSource = false;
        foreach (var cell in _rawCells)
        {
            if (cell.Value <= 0) return false;
            if (cell.Key >= (long)source + size || (long)cell.Key + cell.Value <= source) continue;
            TypeSig? cellType = cell.Value switch { 1 => _byte, 2 => _ushort, 4 => _uint, 8 => _ulong, _ => null };
            if (cellType == null || !CoveredView(cell.Key, cellType))
                return Reject($"raw source vote {cell.Key}/{cell.Value} lacks a complete numerical or original-zero field proof");
            hasRawSource = true;
        }
        if (_stackBuffers.Any(p => p.Key < (long)source + size && source < (long)p.Key + p.Value.Size) ||
            _fakeBoxes.Any(p => !_p.Layouts.SizeOf(p.Value).Known ||
                p.Key < (long)source + size && source < (long)p.Key + _header + Math.Max(1, _p.Layouts.SizeOf(p.Value).Size)))
            return false;
        bool changed = sourceViews.Any(p => !_frameTypes.TryGetValue(p.At, out TypeSig? held) || held.Key != p.Type.Key) ||
            _frameTypes.Any(p => p.Key >= source && p.Key < (long)source + size &&
                !sourceViews.Any(q => q.At == p.Key && q.Type.Key == p.Value.Key));
        if (changed)
        {
            foreach (int at in _frameTypes.Keys.Where(at => at >= source && at < (long)source + size).ToArray())
                _frameTypes.Remove(at);
            foreach (int at in RefinedFrameTypes.Keys.Where(at => at >= source && at < (long)source + size).ToArray())
                RefinedFrameTypes.Remove(at);
            foreach (var part in sourceViews) _frameTypes[part.At] = RefinedFrameTypes[part.At] = part.Type;
            FrameTypesRefined = true;
            return false;
        }
        // Raw integer cells may only trigger the ordinary complete-field
        // rebuild. Never emit a typed copy while a competing raw cell survives.
        if (hasRawSource) return Reject("compatible raw source votes still require a complete-field rebuild");
        var snapshots = new HVar[fields.Length];
        for (int i = 0; i < fields.Length; i++)
        {
            FieldSlot field = fields[i]; snapshots[i] = _h.NewLocal(field.Type, "copy");
            Emit(new HAssign(new HLocal(snapshots[i]) { Type = field.Type },
                new HLocal(FrameVar(checked(source + field.Offset - offset), field.Type)) { Type = field.Type }), address);
        }
        HExpr destination = new HLocal(FrameVar(ownerStart, owner)) { Type = owner };
        for (int i = 0; i < fields.Length; i++)
            Emit(new HAssign(new HField { Object = destination, DeclaringType = owner,
                Field = fields[i].Field, Type = fields[i].Type },
                new HLocal(snapshots[i]) { Type = fields[i].Type }), address);
        EmitOriginalPaddingCopyWrites(destination, owner, padding, address);
        return true;
    }
}
