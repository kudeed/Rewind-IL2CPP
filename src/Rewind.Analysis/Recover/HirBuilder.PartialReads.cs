using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Interior bytes of a class's integral field are a shifted, narrowed read of that field.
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

        var wide = part.FieldSize == 8 ? _ulong : _uint;
        HExpr bits = new HConv(part.FieldSize == 8 ? HConvKind.U8 : HConvKind.U4, part.Field) { Type = wide };
        bits = new HBinary(HBinaryOp.ShrUn, bits, new HConst(part.Shift * 8, _int)) { Type = wide };
        HConvKind narrow = part.Size switch { 1 => HConvKind.U1, 2 => HConvKind.I2, _ => HConvKind.I4 };
        return new SVal(new HConv(narrow, bits) { Type = TypeForBits(load.Type) });
    }
}
