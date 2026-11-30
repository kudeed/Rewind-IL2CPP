using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // A virtual stack view may start inside the destination's alignment gap.
    // Keep the actual zeroing at its original point. The leading bytes have
    // exactly one observer: a copy that explicitly writes those certified zero
    // bytes to physical padding backing fields in the final typed owner.
    private bool TryEmitLeadingPaddingZeroFill(Node destination, int size, ulong address)
    {
        if (_ptr != 8 || size is <= 0 or > 65536 ||
            _node is not { } fillNode ||
            BlockCopies.Of(fillNode, _p.Helpers, tail: true) is not { IsCopy: false } fill ||
            !fill.Operand.IsConstValue(0) || fill.Bytes != size ||
            !ReferenceEquals(fill.Destination, destination) || !LeadingTransportResultUnused(fillNode) ||
            !IsFrameAddress(destination, out int start) || start >= 0) return false;
        long end = (long)start + size;
        if (end > 0) return false;
        var values = _frameTypes.Where(pair => pair.Key > start && pair.Key - start < _ptr &&
            _p.Layouts.SizeOf(pair.Value) is { Known: true, Size: > 0 } extent &&
            (long)pair.Key + extent.Size == end).ToArray();
        if (values.Length != 1) return false;
        int valueStart = values[0].Key, leading = valueStart - start;
        TypeSig type = values[0].Value;
        if (!IsStructType(type) || Open(type) || !RepresentedZeroCompleteLayout(type)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size != size - leading) return false;
        foreach (var pair in _frameTypes.Concat(RefinedFrameTypes))
        {
            var extent = _p.Layouts.SizeOf(pair.Value);
            if (!extent.Known || extent.Size <= 0) return false;
            if (pair.Key >= end || (long)pair.Key + extent.Size <= start) continue;
            if (pair.Key != valueStart || pair.Value.Key != type.Key) return false;
        }
        if (_rawCells.Any(pair => pair.Key < end && start < (long)pair.Key + pair.Value) ||
            _stackBuffers.Any(pair => pair.Key < end && start < (long)pair.Key + pair.Value.Size) ||
            _fakeBoxes.Any(pair => !_p.Layouts.SizeOf(pair.Value).Known ||
                pair.Key < end && start < (long)pair.Key + _header + Math.Max(1, _p.Layouts.SizeOf(pair.Value).Size)))
            return false;
        var copies = _fn.Blocks.SelectMany(block => block.Nodes).Where(node => !node.Dead &&
            BlockCopies.Of(node, _p.Helpers, tail: true) is { IsCopy: true } copy &&
            copy.Bytes == size && IsFrameAddress(copy.Operand, out int from) && from == start).ToArray();
        if (copies.Length != 1 || !ProvenZeroCopyRangeAt(copies[0], start, 0, leading) ||
            !LeadingZeroChainEndsInOwner(copies[0], start, size, type, leading, 0)) return false;
        // Certification happens before emitting or creating a frame variable.
        var valuePadding = PlanOriginalPaddingCopy(type, 0, layout.Size,
            layout.Fields.OrderBy(field => field.Offset).ToArray(),
            (relative, width) => relative >= 0 && width > 0 && (long)relative + width <= layout.Size);
        if (valuePadding == null) return false;
        HExpr value = new HLocal(FrameVar(valueStart, type)) { Type = type };
        Emit(new HAssign(value, DefaultOf(type)), address);
        EmitOriginalPaddingCopyWrites(value, type, valuePadding, address);
        return true;
    }
    private bool LeadingTransportFieldWritable(FieldSlot field) =>
        !field.Field.IsStatic && (field.Field.Attrs & FieldDef.InitOnly) == 0 &&
        ((field.Field.Attrs & FieldDef.AccessMask) == 6 ||
         ReferenceEquals(field.Field.DeclaringType, _method.DeclaringType));

    private bool LeadingTransportResultUnused(Node call) =>
        !_fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)).Any(node =>
            !node.Dead && node.In.Any(input => ReferenceEquals(input, call)));

    private bool LeadingZeroChainEndsInOwner(Node current, int source, int size, TypeSig type, int leading, int depth)
    {
        if (depth > 16 || !LeadingTransportResultUnused(current) ||
            BlockCopies.Of(current, _p.Helpers, tail: true) is not { IsCopy: true } copy || copy.Bytes != size ||
            !IsFrameAddress(copy.Destination, out int target) || source >= 0 || target >= 0 ||
            (long)source + size > 0 || (long)target + size > 0 ||
            target < (long)source + size && source < (long)target + size) return false;
        if (FrameObjectAt(target) is int ownerStart && _frameTypes.TryGetValue(ownerStart, out TypeSig? owner) &&
            LeadingPaddingField(_p.Layouts.Of(owner), target - ownerStart, size, _ptr) is { } field &&
            field.Type.Key == type.Key && field.Offset - (target - ownerStart) == leading &&
            LeadingTransportFieldWritable(field))
            return PlanOriginalPaddingCopy(owner, target - ownerStart, size, [field],
                (relative, width) => ProvenZeroCopyRangeAt(current, source, relative, width),
                includeNestedPadding: false) is { Count: > 0 };
        if (!_frameTypes.TryGetValue(checked(target + leading), out TypeSig? intermediate) ||
            intermediate.Key != type.Key || _p.Layouts.SizeOf(type) is not { Known: true } extent ||
            extent.Size != size - leading) return false;
        Node[] next = _fn.Blocks.SelectMany(block => block.Nodes).Where(node => !node.Dead &&
            BlockCopies.Of(node, _p.Helpers, tail: true) is { IsCopy: true } operation && operation.Bytes == size &&
            IsFrameAddress(operation.Operand, out int from) && from == target).ToArray();
        return next.Length == 1 && ProvenZeroCopyRangeAt(next[0], target, 0, leading) &&
            LeadingZeroChainEndsInOwner(next[0], target, size, type, leading, depth + 1);
    }

    private bool TryEmitLeadingZeroValueCopy(Node destination, Node sourceAddress, int size, ulong address)
    {
        if (_node is not { } current || size <= 0 || !IsFrameAddress(destination, out int target) ||
            !IsFrameAddress(sourceAddress, out int source) || source >= 0 || target >= 0 ||
            (long)source + size > 0 || (long)target + size > 0 ||
            target < (long)source + size && source < (long)target + size) return false;
        var candidates = _frameTypes.Where(pair => pair.Key > source && (long)pair.Key - source < _ptr &&
            _p.Layouts.SizeOf(pair.Value) is { Known: true, Size: > 0 } extent &&
            (long)pair.Key + extent.Size == (long)source + size).ToArray();
        if (candidates.Length != 1) return false;
        int leading = candidates[0].Key - source; TypeSig type = candidates[0].Value;
        if (!_frameTypes.TryGetValue(checked(target + leading), out TypeSig? targetType) || targetType.Key != type.Key ||
            !IsStructType(type) || Open(type) || !IsFixedNativeStorage(type) ||
            !ProvenZeroCopyRangeAt(current, source, 0, leading) ||
            !LeadingZeroChainEndsInOwner(current, source, size, type, leading, 0)) return false;
        HExpr from = new HLocal(FrameVar(checked(source + leading), type)) { Type = type };
        HExpr to = new HLocal(FrameVar(checked(target + leading), type)) { Type = type };
        Emit(new HAssign(to, from), address);
        return true;
    }

}
