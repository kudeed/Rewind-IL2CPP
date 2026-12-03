using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record ByteBlockPart(int Relative, int Size, HExpr Pointer, int Inside, TypeSig Owner);

    // Partial copies include padding and noncanonical Boolean bytes. They must not be reconstructed
    // as a sequence of managed field assignments that silently changes either. A complete unmanaged
    // storage proof permits raw byte accesses; unknown layouts and every managed reference stay out.
    private bool UnmanagedBlockParts(Node address, int size, out List<ByteBlockPart> parts)
    {
        parts = [];
        if (size is <= 0 or > 4096 || _ptr != 8) return false;
        if (StackOffsetOf(address, 0) is int start)
        {
            long end = (long)start + size;
            if (end > int.MaxValue) return false;
            int covered = start;
            foreach (var (at, type) in _frameTypes.OrderBy(pair => pair.Key))
            {
                if (at >= end) continue;
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known || layout.Size <= 0) return false;
                if ((long)at + layout.Size <= start) continue;
                int first = Math.Max(start, at), last = (int)Math.Min(end, (long)at + layout.Size);
                if (first != covered || FrameConflicts.Contains(at) || !RuntimeIndependentStorage(type, unmanaged: true)) return false;
                HExpr owner = new HLocal(FrameVar(at, type)) { Type = type };
                parts.Add(new(first - start, last - first, new HAddressOf(owner) { Type = _m.Sigs.ByRef(type) }, first - at, type));
                covered = last;
            }
            return covered == end && parts.Count != 0;
        }
        AddressParts a = Decompose(address);
        if (a.Scale < 0 || a.Base == null) return false;
        HExpr? location = null;
        TypeSig? held = null;
        long inside = a.Offset;
        switch (a.BaseSem)
        {
            case SRef reference when a.Index == null:
                location = reference.Location; held = reference.Type; break;
            case SVal { Type: ByRefSig byRef } value when a.Index == null:
                location = new HDeref(value.Expr) { Type = byRef.ElementType }; held = byRef.ElementType; break;
            case SVal { Type: PointerSig pointer } value:
            {
                held = pointer.ElementType;
                if (!RuntimeIndependentStorage(held, unmanaged: true) ||
                    _p.Layouts.SizeOf(held) is not { Known: true, Size: > 0 } layout) return false;
                bool wholeIndex = a.Index == null || a.Scale > 0 && a.Scale % layout.Size == 0 ||
                    a.Index != null && a.Scale > 0 && AlwaysMultiple(a.Index, layout.Size / Gcd(layout.Size, a.Scale), false, [], 0);
                if (!wholeIndex) return false;
                inside = a.Offset % layout.Size;
                if (inside < 0) inside += layout.Size;
                if (inside + size > layout.Size) return false;
                HExpr basePointer = value.Expr;
                if (a.Index != null)
                {
                    // Preserve the already materialized native index and its original extension.
                    HExpr index = new HConv(HConvKind.I, IntValue(a.Index)) { Type = _nint };
                    if (a.Scale != 1) index = new HBinary(HBinaryOp.Mul, index, new HConst(a.Scale, _nint)) { Type = _nint };
                    basePointer = new HBinary(HBinaryOp.Add, basePointer, index) { Type = pointer };
                }
                long displacement = unchecked(a.Offset - inside);
                if (displacement != 0) basePointer = new HBinary(HBinaryOp.Add, basePointer, new HConst(displacement, _nint)) { Type = pointer };
                parts.Add(new(0, size, basePointer, (int)inside, held));
                return true;
            }
        }
        if (location == null || held == null || inside < 0 || inside > int.MaxValue ||
            !StableStorageAddress(location, 0) || !RuntimeIndependentStorage(held, unmanaged: true) ||
            _p.Layouts.SizeOf(held) is not { Known: true, Size: > 0 } extent || inside + size > extent.Size) return false;
        HExpr pointerValue = location is HDeref dereference ? dereference.Pointer
            : new HAddressOf(location) { Type = _m.Sigs.ByRef(held) };
        parts.Add(new(0, size, pointerValue, (int)inside, held));
        return true;
    }

    // An externally typed source can identify an anonymous frame temporary's complete copied
    // fields. Keep padding in separate raw scalar slots; do not assign an invented enclosing struct
    // or infer an unknown source's type from where its bytes will eventually be written.
    private bool RefineCopiedUnmanagedFrame(Node destination, Node source, int size)
    {
        if (size is <= 0 or > 4096 || StackOffsetOf(destination, 0) is not int start ||
            start >= 0 || (long)start + size > 0 || StackOffsetOf(source, 0) != null ||
            !UnmanagedBlockParts(source, size, out List<ByteBlockPart> storage)) return false;
        var fields = new List<BlockLayoutPart>();
        foreach (ByteBlockPart part in storage)
            if (!ProjectBlockLayout(part.Owner, part.Inside, part.Size, part.Relative, fields, 0)) return false;
        fields.Sort((first, second) => first.Offset.CompareTo(second.Offset));
        var complete = new List<BlockLayoutPart>();
        int cursor = 0;
        void Padding(int end)
        {
            while (cursor < end)
            {
                int count = end - cursor >= 8 ? 8 : end - cursor >= 4 ? 4 : end - cursor >= 2 ? 2 : 1;
                complete.Add(new(cursor, count, TypeForBits(VTExtensions.IntOfBytes(count))));
                cursor += count;
            }
        }
        foreach (BlockLayoutPart field in fields)
        {
            if (field.Offset < cursor || field.Size <= 0 || (long)field.Offset + field.Size > size ||
                !RuntimeIndependentStorage(field.Type, unmanaged: true)) return false;
            Padding(field.Offset);
            complete.Add(field); cursor += field.Size;
        }
        Padding(size);
        if (complete.Count == 0) return false;
        var missing = new List<(int Offset, TypeSig Type)>();
        foreach (BlockLayoutPart field in complete)
        {
            int at = start + field.Offset;
            bool present = false;
            foreach (var (existing, type) in _frameTypes.Concat(RefinedFrameTypes))
            {
                if (existing >= (long)at + field.Size) continue;
                var layout = _p.Layouts.SizeOf(type);
                if (!layout.Known || layout.Size <= 0) return false;
                if ((long)existing + layout.Size <= at) continue;
                if (existing != at || layout.Size != field.Size || type.Key != field.Type.Key || FrameConflicts.Contains(existing)) return false;
                present = true;
            }
            if (!present) missing.Add((at, field.Type));
        }
        if (missing.Count == 0) return false;
        foreach (var (offset, type) in missing) RefinedFrameTypes[offset] = type;
        FrameTypesRefined = true; // reuse the existing HIR convergence over this same lifted function
        return true;
    }

    private List<ByteBlockPart> CaptureBlockPointers(List<ByteBlockPart> parts, ulong address)
    {
        var captured = new List<ByteBlockPart>(parts.Count);
        foreach (ByteBlockPart part in parts)
        {
            // Keep managed byrefs as managed byrefs across all source reads. Convert only for each
            // immediate scalar access; an address into a movable value must not become an untracked local.
            HVar variable = _h.NewLocal(part.Pointer.Type!, "p");
            var held = new HLocal(variable) { Type = variable.Type };
            Emit(new HAssign(held, part.Pointer), address);
            captured.Add(part with { Pointer = held });
        }
        return captured;
    }

    private HExpr BlockByteAt(List<ByteBlockPart> parts, int offset)
    {
        ByteBlockPart part = parts.First(part => offset >= part.Relative && offset < part.Relative + part.Size);
        HExpr pointer = new HConv(HConvKind.U, part.Pointer) { Type = _m.Sigs.Pointer(_byte) };
        int relative = part.Inside + offset - part.Relative;
        if (relative != 0) pointer = new HBinary(HBinaryOp.Add, pointer, new HConst(relative, _nint)) { Type = pointer.Type };
        return new HDeref(pointer) { Type = _byte };
    }

    private bool TryEmitUnmanagedByteCopy(Node to, Node from, int size, ulong address)
    {
        if (!UnmanagedBlockParts(to, size, out List<ByteBlockPart> targets) ||
            !UnmanagedBlockParts(from, size, out List<ByteBlockPart> sources)) return false;
        targets = CaptureBlockPointers(targets, address);
        sources = CaptureBlockPointers(sources, address);
        var saved = new HExpr[size];
        // Byte width needs no assumed pointer alignment, preserves padding verbatim, and reads every
        // source before any destination write (the helper classification includes memmove).
        for (int offset = 0; offset < size; offset++)
        {
            HVar variable = _h.NewLocal(_byte, "b");
            saved[offset] = new HLocal(variable) { Type = _byte };
            Emit(new HAssign(saved[offset], BlockByteAt(sources, offset)), address);
        }
        for (int offset = 0; offset < size; offset++) Emit(new HAssign(BlockByteAt(targets, offset), saved[offset]), address);
        return true;
    }

    private bool TryEmitUnmanagedByteFill(Node to, int size, ulong address)
    {
        if (!UnmanagedBlockParts(to, size, out List<ByteBlockPart> targets)) return false;
        targets = CaptureBlockPointers(targets, address);
        for (int offset = 0; offset < size; offset++)
            Emit(new HAssign(BlockByteAt(targets, offset), new HConst((byte)0, _byte)), address);
        return true;
    }
}
