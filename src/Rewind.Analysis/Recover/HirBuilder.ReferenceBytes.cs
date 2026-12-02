using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool RuntimeReferenceElementOffset(AddressParts address, TypeSig type)
    {
        if (address.Offset != 0) return false;
        if (address.Index == null) return true;
        if (address.Scale is > 0 and <= uint.MaxValue && RuntimeSizeOf(address.Index) is { } stride && stride.Key == type.Key)
            return true;
        if (address.Scale != 1 || address.Index is not { Op: Op.Mul, Type: VT.I64, In.Length: 2 } product) return false;
        for (int side = 0; side < 2; side++)
        {
            if (RuntimeSizeOf(product.In[side]) is not { } size || size.Key != type.Key) continue;
            Node index = product.In[1 - side];
            // sizeof is uint32; these signed/unsigned 32-bit indices cannot overflow its 64-bit product.
            if (index.Op is Op.ZExt or Op.SExt && index.Type == VT.I64 && index.In[0].Type == VT.I32) return true;
            if (index.IsConst && IrBuilder.SImm(index) is >= int.MinValue and <= uint.MaxValue) return true;
        }
        return false;
    }

    /// <summary>
    /// Exact byte arithmetic on an already established managed reference. Keep a managed byref on the
    /// IL stack, so an interior reference remains visible to the GC; never turn it into a native integer.
    /// </summary>
    private Place? ReferenceBytesPlace(AddressParts parts, HExpr pointer, TypeSig type, int size, Node? memoryOperation)
    {
        if (_ptr != 8) return null;
        if (!Nameable(type) || Open(type) || type.IsVoid || type is ByRefSig or OpaqueSig ||
            type is TypeDefSig { Definition.IsGenericDefinition: true })
            return new PUnknown("reference element type is not available");
        if (MergedFrameReferencePlace(parts, pointer, size) is { } mergedField) return mergedField;
        TypeSig reference = _m.Sigs.ByRef(type);
        HExpr ByteAddress(long offset)
        {
            HExpr address = pointer;
            if (parts.Index != null)
            {
                HExpr bytes = new HConv(HConvKind.I, IntValue(parts.Index)) { Type = _nint };
                if (parts.Scale != 1) bytes = new HBinary(HBinaryOp.Mul, bytes, new HConst(parts.Scale, _nint)) { Type = _nint };
                address = new HBinary(HBinaryOp.Add, address, bytes) { Type = reference };
            }
            if (offset != 0) address = new HBinary(HBinaryOp.Add, address, new HConst(offset, _nint)) { Type = reference };
            return address;
        }

        bool fixedLayout = (!type.ContainsGenericParameter || RuntimeIndependentStorage(type)) &&
            _p.Layouts.SizeOf(type) is { Known: true, Size: > 0 };
        if (!fixedLayout)
        {
            if (parts.Base is { } runtimeSource && ReferenceNamesLocalStorage(runtimeSource, [], 0) &&
                (parts.Index != null || parts.Offset != 0))
                return new PUnknown("runtime-sized local reference has no proved contiguous storage");
            return size < 0 && RuntimeSizeType(type) && RuntimeReferenceElementOffset(parts, type)
                ? new PLocation(new HDeref(ByteAddress(0)) { Type = type }, type)
                : new PUnknown("fixed-width or unproved offset through a runtime-sized reference");
        }
        int width = _p.Layouts.SizeOf(type).Size;
        if (parts.Base is { } source && ReferenceNamesLocalStorage(source, [], 0) &&
            (parts.Index != null || parts.Offset < 0 || parts.Offset >= width || size > 0 && parts.Offset + size > width) &&
            (parts.Index != null || !ReferenceStorageContains(pointer, parts.Offset, size > 0 ? size : 1)))
            return new PUnknown("reference access exceeds its proved local storage");
        bool aligned = parts.Index == null || parts.Scale > 0 && parts.Scale % width == 0;
        if (!aligned && parts.Index != null && parts.Scale > 0)
        {
            long missing = width / Gcd(width, parts.Scale);
            aligned = AlwaysMultiple(parts.Index, missing, false, [], 0);
        }
        if (aligned)
        {
            long inside = parts.Offset % width;
            if (inside < 0) inside += width;
            if (inside == 0 && (size < 0 || size == width))
                return new PLocation(new HDeref(ByteAddress(parts.Offset)) { Type = type }, type);
            if (IsStructType(type) && (size < 0 || inside + size <= width))
            {
                var owner = new HDeref(ByteAddress(unchecked(parts.Offset - inside))) { Type = type };
                if (FieldPlace(owner, type, (int)inside, size) is PLocation field &&
                    (size < 0 || _p.Layouts.SizeOf(field.Type) is { Known: true } fieldSize && fieldSize.Size == size)) return field;
            }
        }
        // A raw width is justified only by independently known unmanaged storage. A partial managed
        // reference or unknown T must not become integer bits, nor acquire a guessed whole-value type.
        if (!RuntimeIndependentStorage(type, unmanaged: true) || size >= 0 && size is not (1 or 2 or 4 or 8))
            return new PUnknown("reference byte access has no exact typed or unmanaged view");
        int rawWidth = size < 0 ? 1 : size;
        long insideRaw = parts.Offset % width;
        if (insideRaw < 0) insideRaw += width;
        // A view contained in one typed element is already justified. Crossing its end instead
        // needs an independently known enclosing unmanaged object at this exact saved address.
        if (!(aligned && insideRaw + rawWidth <= width))
        {
            if (parts.Index != null || !ReferenceStorageContains(pointer, parts.Offset, rawWidth))
                return new PUnknown("reference byte access exceeds its proved unmanaged storage");
            if (size > 0 && (memoryOperation is not { Op: Op.Load or Op.Store } operation ||
                !PlainMemoryPartOperation(operation, size)))
                return new PUnknown("cross-field reference access is not an ordinary native memory operation");
        }
        if (size > 0 && (memoryOperation is not { Op: Op.Load or Op.Store } access ||
            !PlainMemoryPartOperation(access, size)))
            return new PUnknown("reference byte view is not an ordinary native memory operation");
        TypeSig scalar = size < 0 ? _byte : TypeForBits(VTExtensions.IntOfBytes(size));
        HExpr view = new HBinary(HBinaryOp.Add, ByteAddress(parts.Offset), new HConst(0L, _nint))
            { Type = _m.Sigs.ByRef(scalar) };
        return new PLocation(new HDeref(view) { Type = scalar, Unaligned = true }, scalar);
    }

    private bool ReferenceExpressionNamesLocal(HExpr expression, HashSet<HVar> active, int depth)
    {
        if (depth > 32) return true;
        if (expression is HAddressOf address)
            return address.Target is not HDeref && StableStorageAddress(address.Target, 0) ||
                address.Target is HDeref dereference && ReferenceExpressionNamesLocal(dereference.Pointer, active, depth + 1);
        if (expression is HSelect selected)
            return ReferenceExpressionNamesLocal(selected.WhenTrue, active, depth + 1) ||
                ReferenceExpressionNamesLocal(selected.WhenFalse, active, depth + 1);
        if (expression is HBinary { Op: HBinaryOp.Add or HBinaryOp.Sub } binary)
            return ReferenceExpressionNamesLocal(binary.Left, active, depth + 1);
        if (expression is not HLocal local) return false;
        if (MergedAddressVariables.Contains(local.Variable)) return true;
        if (!active.Add(local.Variable)) return true;
        try
        {
            return _capturedValues.Values.Any(capture => capture.Saved is HLocal saved &&
                ReferenceEquals(saved.Variable, local.Variable) &&
                ReferenceExpressionNamesLocal(capture.Before, active, depth + 1));
        }
        finally { active.Remove(local.Variable); }
    }

    private bool ReferenceNamesLocalStorage(Node node, HashSet<Node> visited, int depth)
    {
        if (depth > 32 || node.Dead) return true;
        if (!visited.Add(node)) return false;
        if (_sem.TryGetValue(node, out Sem? meaning))
        {
            if (meaning is SRef { Location: HLocal or HArg } || meaning is SFrame) return true;
            if (meaning is SVal value && ReferenceExpressionNamesLocal(value.Expr, [], 0)) return true;
            if (meaning is SVal { Expr: HLocal local } && MergedAddressVariables.Contains(local.Variable)) return true;
            if (meaning is SRef { Location: HDeref { Pointer: HArg } } || meaning is SVal { Expr: HArg }) return false;
            if (meaning is SVal { Type: not (ByRefSig or PointerSig) }) return false;
        }
        if (_refLoads.TryGetValue(node, out Node? original)) return ReferenceNamesLocalStorage(original, visited, depth + 1);
        if (IsFrameAddress(node, out _)) return true;
        if (node.Op == Op.Load && node.In.Length == 1) return IsFrameAddress(node.In[0], out _);
        // CSEL chooses one of the two addresses. A cached managed byref must keep the storage
        // boundary of either local; the condition is a value, not part of that address provenance.
        if (node.Op == Op.Select && node.In.Length == 3)
            return ReferenceNamesLocalStorage(node.In[1], visited, depth + 1) ||
                   ReferenceNamesLocalStorage(node.In[2], visited, depth + 1);
        if (node.Op is Op.Phi or Op.Add or Op.Sub or Op.Or)
            foreach (Node input in node.In)
                if (ReferenceNamesLocalStorage(input, visited, depth + 1)) return true;
        return false;
    }

}
