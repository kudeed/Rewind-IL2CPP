using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool? _plainArrayMemoryFunction;

    private bool PlainArrayMemoryOperation(Node operation, int size)
    {
        NativeImage image = _m.Image;
        if (_ptr != 8 || image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 ||
            operation.Addr < _fn.Address || operation.Addr >= _fn.End || _fn.End - operation.Addr < 4 ||
            (operation.Addr & 3) != 0 || !image.TrySpan(operation.Addr, 4, out _)) return false;
        uint word = image.U32(operation.Addr);
        A64Instruction instruction = A64Decoder.Decode(word, operation.Addr);
        if (instruction.Mode is not (A64Mode.Offset or A64Mode.RegOffset) ||
            (operation.Op == Op.Load ? instruction.Op is not (A64Op.Ldr or A64Op.Ldp)
                                    : instruction.Op is not (A64Op.Str or A64Op.Stp)) ||
            instruction.Op is A64Op.Ldp or A64Op.Stp && (word & 0x01800000u) != 0x01000000u ||
            instruction.Size != size && !(instruction.Vector && instruction.Size == 16 && size == 8)) return false;
        // The lifter represents a Q transfer as two I64 pieces. Keep each existing piece's exact
        // width; do not borrow this path for atomics, release/acquire or barrier-based volatile code.
        if (_plainArrayMemoryFunction is not { } plain)
        {
            plain = _fn.End > _fn.Address && _fn.End - _fn.Address <= 1_048_576 &&
                (_fn.Address & 3) == 0 && (_fn.End & 3) == 0 &&
                image.TrySpan(_fn.Address, (int)(_fn.End - _fn.Address), out _);
            if (plain)
                for (ulong pc = _fn.Address; pc < _fn.End; pc += 4)
                    if ((image.U32(pc) & 0xFFFFF01Fu) == 0xD503301Fu) { plain = false; break; }
            _plainArrayMemoryFunction = plain;
        }
        return plain;
    }

    // One scalar access inside a fully unmanaged array element can span fields and padding. Keep
    // its bytes, width and load/store point instead of reading or assigning the entire element.
    private Place ArrayMemoryPart(Node operation, Place original)
    {
        if (original is not PUnknown || operation.Op is not (Op.Load or Op.Store) ||
            operation.In.Length != (operation.Op == Op.Load ? 1 : 2)) return original;
        int size = operation.Op == Op.Load ? operation.Type.Bytes() : operation.In[1].Type.Bytes();
        if (size is not (1 or 2 or 4 or 8) || !PlainArrayMemoryOperation(operation, size)) return original;
        AddressParts parts = Decompose(operation.In[0]);
        if (parts.Scale < 0 || DeferredArrayAddress(parts) is not { } address ||
            !IsStructType(address.ArrayType.ElementType) ||
            !RuntimeIndependentStorage(address.ArrayType.ElementType, unmanaged: true)) return original;
        int elementSize = FixedArrayElementSize(address.ArrayType);
        if (elementSize <= 0) return original;
        long whole = Math.DivRem(unchecked(address.Offset - (_header + 2 * _ptr)), elementSize, out long inside);
        if (inside < 0) { inside += elementSize; whole--; }
        if (inside + size > elementSize) return original;
        var element = new HElement { Array = address.Array, Index = AddArrayIndex(address.Index, whole), Type = address.ArrayType.ElementType };
        var scalar = TypeForBits(VTExtensions.IntOfBytes(size));
        HExpr pointer = new HBinary(HBinaryOp.Add,
            new HAddressOf(element) { Type = _m.Sigs.ByRef(element.Type!) }, new HConst(inside, _nint))
            { Type = _m.Sigs.ByRef(scalar) };
        return new PLocation(new HDeref(pointer) { Type = scalar, Unaligned = true }, scalar);
    }
}
