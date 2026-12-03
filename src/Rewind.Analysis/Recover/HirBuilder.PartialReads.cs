using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Interior bytes of a class's integral field retain their exact native access width.
    // Keep struct chunks intact: their byte provenance is also used to reconstruct aggregate copies.
    private Sem? PartialScalarFieldRead(Node load, Place place)
    {
        if (place is not PUnknown || place is PChunk ||
            place.PartialStore is not { Shift: > 0 } part ||
            !load.Type.IsInt() || load.Type.Bytes() != part.Size)
            return null;

        // Reuse the complete integral-field, closed-layout and nonoverlap proof from partial stores.
        // Only ordinary little-endian ARM64 unsigned-immediate LDR[B/H/W] instructions enter this rule.
        // Atomic/acquire, signed, vector and invented loads retain their existing interpretation.
        NativeImage image = _m.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 ||
            load.Addr < _fn.Address || load.Addr >= _fn.End || _fn.End - load.Addr < 4 ||
            (load.Addr & 3) != 0 || !image.TrySpan(load.Addr, 4, out _))
            return null;
        uint word = image.U32(load.Addr);
        if ((word & 0x3FC00000u) != 0x39400000u || (1 << (int)(word >> 30)) != part.Size)
            return null;

        // Do not turn barrier-based volatile access into an ordinary managed field read.
        if (_fn.End <= _fn.Address || _fn.End - _fn.Address > 1_048_576 ||
            (_fn.Address & 3) != 0 || (_fn.End & 3) != 0 ||
            !image.TrySpan(_fn.Address, (int)(_fn.End - _fn.Address), out _))
            return null;
        for (ulong at = _fn.Address; at < _fn.End; at += 4)
            if ((image.U32(at) & 0xFFFFF01Fu) == 0xD503301Fu) return null;

        var view = TypeForBits(load.Type);
        HExpr address = new HAddressOf(part.Field) { Type = _m.Sigs.ByRef(part.Field.Type!) };
        HExpr pointer = PartialScalarAddress(address, view, part.Shift);
        // One native-width load of the proved bytes; no read of the rest of the field and no
        // pointer-to-integer conversion that could discard the object's managed root.
        return new SVal(new HDeref(pointer) { Type = view, Unaligned = true });
    }
}
