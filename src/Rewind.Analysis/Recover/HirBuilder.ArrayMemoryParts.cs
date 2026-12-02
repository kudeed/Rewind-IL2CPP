using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool? _plainMemoryPartFunction;

    private bool PlainMemoryPartOperation(Node operation, int size)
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
        if (_plainMemoryPartFunction is not { } plain)
        {
            plain = _fn.End > _fn.Address && _fn.End - _fn.Address <= 1_048_576 &&
                (_fn.Address & 3) == 0 && (_fn.End & 3) == 0 &&
                image.TrySpan(_fn.Address, (int)(_fn.End - _fn.Address), out _);
            if (plain)
                for (ulong pc = _fn.Address; pc < _fn.End; pc += 4)
                    if ((image.U32(pc) & 0xFFFFF01Fu) == 0xD503301Fu) { plain = false; break; }
            _plainMemoryPartFunction = plain;
        }
        return plain;
    }

    // One scalar access inside independently typed unmanaged storage can span fields and padding.
    // Keep its bytes, width and load/store point, including pieces of native-pointer fields.
    private Place UnmanagedMemoryPart(Node operation, Place original)
    {
        if (operation.Dead || original is not PUnknown || operation.Op is not (Op.Load or Op.Store) ||
            operation.In.Length != (operation.Op == Op.Load ? 1 : 2)) return original;
        int size = operation.Op == Op.Load ? operation.Type.Bytes() : operation.In[1].Type.Bytes();
        if (size is not (1 or 2 or 4 or 8) || !PlainMemoryPartOperation(operation, size)) return original;
        // A frame byte view must have one noncompeting, independently typed enclosing object.
        // Do not let a byte view hide a known frame conflict or supply a guessed stack extent.
        if (IsFrameAddress(operation.In[0], out int at))
        {
            TypeSig? storageType = null;
            int storageStart = 0;
            long insideFrame = 0;
            foreach (var (start, type) in _frameTypes)
            {
                var extent = _p.Layouts.SizeOf(type);
                if (start >= (long)at + size || (long)start + Math.Max(1, extent.Size) <= at) continue;
                if (storageType != null || !extent.Known || extent.Size <= 0 ||
                    FrameConflicts.Any(conflict => conflict >= start && conflict < (long)start + extent.Size) ||
                    start > at || (long)at + size > (long)start + extent.Size ||
                    !IsStructType(type) || !RuntimeIndependentStorage(type, unmanaged: true)) return original;
                storageStart = start;
                storageType = type;
                insideFrame = (long)at - start;
            }
            return storageType != null ? UnmanagedStoragePart(
                new HLocal(FrameVar(storageStart, storageType)) { Type = storageType }, storageType, insideFrame, size) ?? original : original;
        }
        if (original is PChunk chunk)
            return UnmanagedStoragePart(chunk.Owner, chunk.OwnerType, chunk.Offset, size) ?? original;
        AddressParts parts = Decompose(operation.In[0]);
        if (parts.Scale < 0) return original;
        if (parts.Index == null && parts.BaseSem is SRef reference)
            return UnmanagedStoragePart(reference.Location, reference.Type, parts.Offset, size) ?? original;
        if (parts.Index == null && parts.BaseSem is SVal { Type: ByRefSig byRef } value)
            return UnmanagedStoragePart(new HDeref(value.Expr) { Type = byRef.ElementType },
                byRef.ElementType, parts.Offset, size) ?? original;
        if (DeferredArrayAddress(parts) is not { } address ||
            !IsStructType(address.ArrayType.ElementType) ||
            !RuntimeIndependentStorage(address.ArrayType.ElementType, unmanaged: true)) return original;
        int elementSize = FixedArrayElementSize(address.ArrayType);
        if (elementSize <= 0) return original;
        long whole = Math.DivRem(unchecked(address.Offset - (_header + 2 * _ptr)), elementSize, out long inside);
        if (inside < 0) { inside += elementSize; whole--; }
        if (inside + size > elementSize) return original;
        var element = new HElement { Array = address.Array, Index = AddArrayIndex(address.Index, whole), Type = address.ArrayType.ElementType };
        return UnmanagedStoragePart(element, address.ArrayType.ElementType, inside, size) ?? original;
    }

    private Place? UnmanagedStoragePart(HExpr owner, TypeSig type, long inside, int size)
    {
        if (!IsStructType(type) || owner.Type?.Key != type.Key ||
            owner is not (HLocal or HArg or HField or HElement or HDeref) ||
            !RuntimeIndependentStorage(type, unmanaged: true) ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } extent ||
            inside < 0 || inside > extent.Size || size > extent.Size - inside) return null;
        TypeSig scalar = TypeForBits(VTExtensions.IntOfBytes(size));
        // &*p is the same already evaluated managed address. Keeping an artificial address-taking
        // layer would make a proved reference-phi consumer appear to export the pointer itself.
        HExpr origin = owner is HDeref dereference && dereference.Pointer.Type is ByRefSig reference &&
            reference.ElementType.Key == type.Key ? dereference.Pointer : new HAddressOf(owner) { Type = _m.Sigs.ByRef(type) };
        HExpr pointer = new HBinary(HBinaryOp.Add, origin, new HConst(inside, _nint))
            { Type = _m.Sigs.ByRef(scalar) };
        return new PLocation(new HDeref(pointer) { Type = scalar, Unaligned = true }, scalar);
    }
}
