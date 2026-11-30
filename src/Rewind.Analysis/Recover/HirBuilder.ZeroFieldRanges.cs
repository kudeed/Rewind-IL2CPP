using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A partially zeroed temporary may cover a middle range of a known native owner.
    // Only whole named fields cross the boundary; no larger source is invented.
    private bool TryEmitZeroFieldRangeCopy(Node toAddress, Node fromAddress, int size, ulong address)
    {
        if (size <= 0 || !IsFrameAddress(toAddress, out int target) ||
            !IsFrameAddress(fromAddress, out int source) ||
            (long)target < (long)source + size && (long)source < (long)target + size ||
            FrameObjectAt(target) is not int ownerStart ||
            !_frameTypes.TryGetValue(ownerStart, out TypeSig? owner) ||
            !IsStructType(owner) || Open(owner) || !IsFixedNativeStorage(owner)) return false;
        int offset = target - ownerStart;
        var layout = _p.Layouts.Of(owner);
        if (!layout.Known || offset < 0 || (long)offset + size > layout.Size ||
            !PartialPaddingUnobserved(ownerStart, owner, offset, size)) return false;
        var fields = layout.Fields.Where(f => f.Offset < (long)offset + size &&
            (long)f.Offset + f.Size > offset).OrderBy(f => f.Offset).ToArray();
        if (fields.Length == 0) return false;
        long end = offset;
        foreach (var field in fields)
        {
            if (field.Offset < end || field.Size <= 0 || (long)field.Offset + field.Size > (long)offset + size ||
                field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                (field.Field.Attrs & FieldDef.AccessMask) != 6 &&
                    !ReferenceEquals(field.Field.DeclaringType, _method.DeclaringType)) return false;
            if (field.Offset > end && !ZeroFieldRangeGap(owner, source, offset, checked((int)end), checked((int)(field.Offset - end)))) return false;
            int at = checked(source + field.Offset - offset);
            // An exact existing typed local uses the same value contract as a
            // normal typed copy. Missing or differently typed storage requires
            // complete original zero writes, including all later overwrites.
            if (!_frameTypes.TryGetValue(at, out TypeSig? held) || held.Key != field.Type.Key)
                if (!ProvenZeroCopyRange(source, field.Offset - offset, field.Size) &&
                    !ProvenCompatibleFieldCopy(source, field.Offset - offset, field.Type, field.Size)) return false;
            end = (long)field.Offset + field.Size;
        }
        if (end < (long)offset + size && !ZeroFieldRangeGap(owner, source, offset, checked((int)end), checked((int)((long)offset + size - end)))) return false;
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var (at, type) in views)
            {
                var extent = _p.Layouts.SizeOf(type);
                if (!extent.Known || extent.Size <= 0) return false;
                if (at >= (long)source + size || (long)at + extent.Size <= source) continue;
                if (!IsFixedNativeStorage(type)) return false;
                if (at < source || (long)at + extent.Size > (long)source + size) return false;
                if (fields.Any(f => at == source + f.Offset - offset && type.Key == f.Type.Key && extent.Size == f.Size)) continue;
                if (fields.Any(f => at >= source + f.Offset - offset &&
                    (long)at + extent.Size <= (long)source + f.Offset - offset + f.Size &&
                    CompatibleCopiedFrameView(f.Type, at - source - f.Offset + offset, type, extent.Size) &&
                    ProvenCompatibleFieldCopy(source, f.Offset - offset, f.Type, f.Size))) continue;
                if (!ProvenZeroCopyRange(source, at - source, extent.Size)) return false;
            }
        bool changed = fields.Any(f => !_frameTypes.TryGetValue(checked(source + f.Offset - offset), out TypeSig? held) || held.Key != f.Type.Key) ||
            _frameTypes.Any(p => p.Key >= source && p.Key < (long)source + size &&
                !fields.Any(f => source + f.Offset - offset == p.Key));
        if (changed)
        {
            foreach (int at in _frameTypes.Keys.Where(at => at >= source && at < (long)source + size).ToArray()) _frameTypes.Remove(at);
            foreach (int at in RefinedFrameTypes.Keys.Where(at => at >= source && at < (long)source + size).ToArray()) RefinedFrameTypes.Remove(at);
            foreach (var field in fields)
            {
                int at = checked(source + field.Offset - offset);
                _frameTypes[at] = field.Type;
                RefinedFrameTypes[at] = field.Type;
            }
            FrameTypesRefined = true;
            return false; // Rebuild the original fills/stores using exact field views.
        }
        HExpr destination = new HLocal(FrameVar(ownerStart, owner)) { Type = owner };
        foreach (var field in fields)
        {
            HExpr value = new HLocal(FrameVar(checked(source + field.Offset - offset), field.Type)) { Type = field.Type };
            HExpr member = new HField { Object = destination, DeclaringType = owner, Field = field.Field, Type = field.Type };
            Emit(new HAssign(member, value), address);
        }
        return true;
    }
    private bool ProvenCompatibleFieldCopy(int source, int offset, TypeSig fieldType, int size)
    {
        if (!IsStructType(fieldType) || Open(fieldType) || !IsFixedNativeStorage(fieldType) ||
            _p.Layouts.SizeOf(fieldType) is not { Known: true, Size: > 0 } fieldLayout || fieldLayout.Size != size) return false;
        int start = checked(source + offset);
        bool existingView = false;
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var (at, type) in views)
            {
                var extent = _p.Layouts.SizeOf(type);
                if (!extent.Known || extent.Size <= 0) return false;
                if (at >= (long)start + size || (long)at + extent.Size <= start) continue;
                if (at < start || (long)at + extent.Size > (long)start + size || !IsFixedNativeStorage(type) ||
                    !CompatibleCopiedFrameView(fieldType, at - start, type, extent.Size)) return false;
                existingView = true;
            }
        // A scalar spill can already have a materialized local/raw-cell vote
        // without a surviving frameTypes entry. It is still original evidence
        // only when wholly covered by these exact numerical field leaves.
        foreach (var view in _frameVars)
        {
            int at = view.Key.Offset; TypeSig type = view.Value.Type;
            var extent = _p.Layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0) return false;
            if (at >= (long)start + size || (long)at + extent.Size <= start) continue;
            if (at < start || (long)at + extent.Size > (long)start + size ||
                !IsFixedNativeStorage(type) ||
                !CompatibleCopiedFrameView(fieldType, at - start, type, extent.Size)) return false;
            existingView = true;
        }
        foreach (var cell in _rawCells)
        {
            if (cell.Key >= (long)start + size || (long)cell.Key + cell.Value <= start) continue;
            TypeSig? type = cell.Value switch { 1 => _byte, 2 => _ushort, 4 => _uint, 8 => _ulong, _ => null };
            if (type == null || cell.Key < start || (long)cell.Key + cell.Value > (long)start + size ||
                !CompatibleCopiedFrameView(fieldType, cell.Key - start, type, cell.Value)) return false;
            existingView = true;
        }
        return existingView && ProvenInitializedFieldCopyRange(source, offset, size);
    }

    private bool ZeroFieldRangeGap(TypeSig owner, int source, int copiedOffset, int gapOffset, int bytes)
    {
        // Unnamed fixed-buffer/explicit-size storage is data, not padding.
        for (int i = 0; i < bytes; i++)
            if (!IsPadding(owner, checked(gapOffset + i), 1)) return false;
        return ProvenZeroCopyRange(source, checked(gapOffset - copiedOffset), bytes);
    }

    // Typed assignments do not preserve native padding. Existing raw scalar
    // observation guards also need the source side of every block copy.
    private bool PartialPaddingNotCopied(int ownerStart, TypeSig owner, int offset, int size)
    {
        var padding = Enumerable.Range(offset, size).Where(i => IsPadding(owner, i, 1))
            .Select(i => (long)ownerStart + i).ToArray();
        if (padding.Length == 0) return true;
        bool FrameDependent(Node node, HashSet<Node> seen)
        {
            if (!seen.Add(node) || node.Op is Op.Load or Op.Call or Op.Proj) return false;
            if (_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(node, sp)) return true;
            return node.In.Any(input => FrameDependent(input, seen));
        }
        foreach (Node node in _fn.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead))
        {
            if (BlockCopies.Of(node, _p.Helpers, tail: true) is not { IsCopy: true } copy) continue;
            if (!IsFrameAddress(copy.Operand, out int at))
            {
                if (FrameDependent(copy.Operand, [])) return false;
                continue;
            }
            if (copy.Bytes <= 0) { if (at <= padding[^1]) return false; continue; }
            if (padding.Any(p => p >= at && p < (long)at + copy.Bytes)) return false;
        }
        return true;
    }

}
