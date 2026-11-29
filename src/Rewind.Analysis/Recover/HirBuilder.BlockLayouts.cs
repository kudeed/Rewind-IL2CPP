using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly record struct BlockLayoutPart(int Offset, int Size, TypeSig Type);
    // A prefix of a job need not itself be a named struct. Propagate its complete fields only: this
    // neither claims the uncopied suffix nor invents a struct type for anonymous stack storage.
    private void SpreadFrameBlockLayouts(List<(int To, int From, int Size)> copies)
    {
        bool changed = true;
        for (int round = 0; changed && round < 8; round++)
        {
            changed = false;
            foreach (var (to, from, size) in copies)
            {
                changed |= PropagateFrameBlockLayout(to, from, size);
                changed |= PropagateFrameBlockLayout(from, to, size);
            }
        }
    }

    private bool ProjectBlockLayout(TypeSig type, int offset, int size, int relative,
        List<BlockLayoutPart> parts, int depth)
    {
        var (width, _, known) = _p.Layouts.SizeOf(type);
        if (depth > 8 || !known || !ClosedBlockType(type) || size <= 0 || offset < 0 ||
            (long)offset + size > width) return false;
        if (offset == 0 && size == width)
        {
            parts.Add(new BlockLayoutPart(relative, size, type));
            return true;
        }
        if (!BlockFields(type, out FieldSlot[] fields)) return false;
        foreach (FieldSlot slot in fields)
        {
            int first = Math.Max(offset, slot.Offset), last = Math.Min(offset + size, slot.Offset + slot.Size);
            if (first >= last) continue;
            if (!ProjectBlockLayout(slot.Type, first - slot.Offset, last - first,
                    relative + first - offset, parts, depth + 1)) return false;
        }
        return true;
    }

    private bool FrameBlockLayout(int offset, int size, out List<BlockLayoutPart> parts)
    {
        parts = [];
        if (size <= 0 || (long)offset + size > int.MaxValue) return false;
        int end = offset + size, covered = offset;
        foreach (var (start, type) in _frameTypes.OrderBy(kv => kv.Key))
        {
            var (width, _, known) = _p.Layouts.SizeOf(type);
            long limit = (long)start + Math.Max(1, width);
            if (start >= end || limit <= offset) continue;
            int first = Math.Max(offset, start), last = (int)Math.Min(end, limit);
            if (!known || width <= 0 || first != covered ||
                !ProjectBlockLayout(type, first - start, last - first, first - offset, parts, 0)) return false;
            covered = last;
        }
        if (covered != end || parts.Count == 0) return false;
        // A known layout does not prove that its padding is unobservable. Anonymous stack storage
        // must receive a complete byte covering: do not infer a field-only view across a padding gap.
        int occupied = 0;
        foreach (BlockLayoutPart part in parts)
        {
            if (part.Offset != occupied) return false;
            occupied += part.Size;
        }
        return occupied == size;
    }

    private bool PropagateFrameBlockLayout(int target, int source, int size)
    {
        if (target == source || size <= 0 || (long)target + size > int.MaxValue ||
            !FrameBlockLayout(source, size, out List<BlockLayoutPart> parts)) return false;
        var missing = new List<(int Start, TypeSig Type)>();
        foreach (BlockLayoutPart part in parts)
        {
            int at = target + part.Offset;
            bool present = false;
            foreach (var (start, type) in _frameTypes)
            {
                var (width, _, known) = _p.Layouts.SizeOf(type);
                if (start >= (long)at + part.Size || (long)start + Math.Max(1, width) <= at) continue;
                if (!known || start != at || width != part.Size || type.Key != part.Type.Key) return false;
                present = true;
            }
            if (!present) missing.Add((at, part.Type));
        }
        foreach (var item in missing) _frameTypes.Add(item.Start, item.Type);
        return missing.Count != 0;
    }

    // Hidden return buffers are represented as SRef(HLocal), rather than SFrame. They have the same
    // stable local-field semantics; a partial return-buffer write can therefore use the same pairing.
    private bool LocalBlockParts(Node address, int size, out List<Part> parts)
    {
        parts = [];
        AddressParts a = Decompose(address);
        if (a.Index != null || a.Offset < 0 || a.Offset > int.MaxValue ||
            a.BaseSem is not SRef { Location: HLocal owner } value) return false;
        return BlockPartsIn(owner, value.Type, (int)a.Offset, size, 0, parts, 0);
    }

    private static bool CompleteBlockParts(List<Part> parts, int size)
    {
        int end = 0;
        foreach (Part part in parts)
        {
            if (part.Offset != end || part.Size <= 0 || (long)end + part.Size > size) return false;
            end += part.Size;
        }
        return end == size && parts.Count != 0;
    }

    private bool BlockLayoutHasHole(TypeSig type, int offset, int size)
    {
        var parts = new List<BlockLayoutPart>();
        if (!ProjectBlockLayout(type, offset, size, 0, parts, 0)) return false;
        int end = 0;
        foreach (BlockLayoutPart part in parts)
        {
            if (part.Offset != end) return true;
            end += part.Size;
        }
        return end != size;
    }

    private bool UnmanagedBlockLayout(TypeSig type, int depth = 0)
    {
        if (depth > 8 || !ClosedBlockType(type) || IsReference(type) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 }) return false;
        if (type is PointerSig || type is PrimitiveSig || type.Definition is { IsEnum: true }) return true;
        return BlockFields(type, out FieldSlot[] fields) && fields.All(f => UnmanagedBlockLayout(f.Type, depth + 1));
    }

    // A void* has no eight-byte element. When exactly one whole, closed unmanaged frame value is
    // copied, that value proves the width and type of an explicit raw view on the other side.
    private bool TryEmitRawFrameBlockCopy(Node toAddress, Node fromAddress, Place? to, Place? from,
        int size, ulong address)
    {
        bool intoFrame = StackOffsetOf(toAddress, 0) != null;
        Node frameAddress = intoFrame ? toAddress : fromAddress;
        Node rawAddress = intoFrame ? fromAddress : toAddress;
        Place? frame = intoFrame ? to : from;
        if (StackOffsetOf(frameAddress, 0) == null || StackOffsetOf(rawAddress, 0) != null ||
            frame is not PLocation whole || !CopiesWhole(whole.Type, size) ||
            !UnmanagedBlockLayout(whole.Type) ||
            Eval(rawAddress) is not SVal { Expr: { Type: PointerSig rawType } pointer } ||
            !rawType.ElementType.IsVoid) return false;

        HExpr raw = pointer;
        if (!intoFrame)
        {
            // Destination argument evaluation precedes the source read, and is performed only once.
            HVar held = _h.NewLocal(rawType, "p");
            raw = new HLocal(held) { Type = rawType };
            Emit(new HAssign(raw, pointer), address);
        }
        var view = new HDeref(new HConv(HConvKind.U, raw) { Type = _m.Sigs.Pointer(whole.Type) }) { Type = whole.Type };
        HVar saved = _h.NewLocal(whole.Type, "s");
        var snapshot = new HLocal(saved) { Type = whole.Type };
        Emit(new HAssign(snapshot, intoFrame ? view : whole.Location), address);
        Emit(new HAssign(intoFrame ? whole.Location : view, snapshot), address);
        return true;
    }
}
