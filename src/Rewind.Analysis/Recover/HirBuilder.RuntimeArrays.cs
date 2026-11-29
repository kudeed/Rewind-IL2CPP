using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Unlike an arbitrary object's class, an array's element_size is the size of its managed element.
    // Covariance changes only reference element types, whose storage is still one reference slot.
    private readonly Dictionary<Node, Node> _runtimeArraySizeOwners = [];

    private SVal? RuntimeArrayElementSize(Node node, AddressParts address, SObjKlass klass)
    {
        if (address.Base is not { Op: Op.Load, In.Length: 1 } classRead || classRead.Type.Bytes() != _ptr ||
            !OrdinaryMetadataPointerLoad(classRead) ||
            !MetadataAddress(classRead.In[0], out Node? objectBase, out long classOffset) || classOffset != 0 ||
            !ReferenceEquals(objectBase, klass.Object) ||
            !_sem.TryGetValue(klass.Object, out Sem? value) || value is not SVal array ||
            array.Type is not SzArraySig type || !ArrayObservedNonNull(klass.Object, classRead))
            return null;
        SVal? size = RuntimeTypeSizeRead(node, address, type.ElementType, _p.Klass.ElementSize);
        if (size != null) _runtimeArraySizeOwners[node] = klass.Object;
        return size;
    }

    // Replacing a class-data read by sizeof must not erase the array's null observation. Accept an
    // already-dominating non-null edge, or a prior branch which necessarily evaluated this array's length.
    // A descriptor read from an unrelated array (or merely the same field read at another time) is no proof.
    private bool ArrayObservedNonNull(Node array, Node at)
    {
        if (at.Block == null) return false;
        foreach (Block block in _fn.Blocks)
        {
            if (block.Nodes.LastOrDefault(n => !n.Dead) is not { Op: Op.Branch, In.Length: 1 } branch ||
                block.Succs.Count != 2) continue;
            Node condition = branch.In[0];
            if (condition.Op is Op.CmpEq or Op.CmpNe && condition.In.Length == 2 &&
                ((ReferenceEquals(condition.In[0], array) && condition.In[1].IsConstValue(0)) ||
                 (ReferenceEquals(condition.In[1], array) && condition.In[0].IsConstValue(0))))
            {
                Block nonNull = block.Succs[condition.Op == Op.CmpNe ? 0 : 1];
                if (!ReferenceEquals(block, at.Block) && nonNull.Preds.Count == 1 &&
                    ReferenceEquals(nonNull.Preds[0], block) && _cfg.Dominates(nonNull, at.Block)) return true;
            }
            if (ReferenceEquals(block, at.Block) || !_cfg.Dominates(block, at.Block)) continue;
            var pending = new Stack<Node>();
            var visited = new HashSet<Node>();
            pending.Push(condition);
            int budget = 96;
            while (pending.Count > 0 && budget-- > 0)
            {
                Node part = pending.Pop();
                if (!visited.Add(part)) continue;
                if (ArrayLengthRead(part, array)) return true;
                if (part.Op is Op.Load or Op.Phi or Op.Proj or Op.Call) continue;
                foreach (Node input in part.In) pending.Push(input);
            }
        }
        return false;
    }

    private bool ArrayLengthRead(Node node, Node array)
    {
        while (node.Op is Op.ZExt or Op.SExt && node.In.Length == 1) node = node.In[0];
        return node.Op == Op.Load && node.Type is VT.I32 or VT.I64 && node.In.Length == 1 &&
            MetadataAddress(node.In[0], out Node? basis, out long offset) &&
            ReferenceEquals(basis, array) && offset == _header + _ptr;
    }

    private bool ArrayIndexGuard(Node array, Node index, Node at)
    {
        if (at.Block == null) return false;
        static Node Word(Node n) => n.Op is Op.ZExt or Op.SExt && n.In.Length == 1 && n.In[0].Type == VT.I32 ? n.In[0] : n;
        foreach (Block block in _fn.Blocks)
        {
            if (block.Nodes.LastOrDefault(n => !n.Dead) is not { Op: Op.Branch, In.Length: 1 } branch ||
                block.Succs.Count != 2) continue;
            Node condition = branch.In[0];
            if (condition.In.Length != 2) continue;
            int valid;
            if (condition.Op == Op.CmpLtU && ReferenceEquals(Word(condition.In[0]), Word(index)) &&
                ArrayLengthRead(condition.In[1], array)) valid = 0;
            else if (condition.Op == Op.CmpLeU && ArrayLengthRead(condition.In[0], array) &&
                ReferenceEquals(Word(condition.In[1]), Word(index))) valid = 1;
            else continue;
            Block guarded = block.Succs[valid];
            if (!ReferenceEquals(block, at.Block) && guarded.Preds.Count == 1 &&
                ReferenceEquals(guarded.Preds[0], block) && _cfg.Dominates(guarded, at.Block)) return true;
        }
        return false;
    }

    /// <summary>One whole array element whose byte stride was read from the exact runtime element type.</summary>
    private Place? RuntimeArrayElementPlace(HExpr array, TypeSig elementType, AddressParts address, int size, Node? arrayNode)
    {
        if (!RuntimeSizeType(elementType) || address.Offset != _header + 2 * _ptr) return null;
        var layout = _p.Layouts.SizeOf(elementType);
        if (size >= 0 && (!layout.Known || size != layout.Size)) return null;
        if (address.Index == null)
            return new PLocation(new HElement { Array = array, Index = new HConst(0, _int), Type = elementType }, elementType);
        if (address.Scale != 1 || address.Index is not { Op: Op.Mul, Type: VT.I64, In.Length: 2 } product) return null;

        for (int side = 0; side < 2; side++)
        {
            Node stride = product.In[side], index = product.In[1 - side];
            if (stride.Type != VT.I64 || index.Type != VT.I64 ||
                RuntimeSizeOf(stride) is not { } sized || sized.Key != elementType.Key) continue;
            Node sizeRead = stride.Op is Op.ZExt or Op.SExt ? stride.In[0] : stride;
            Node? guardedArray = arrayNode;
            if (guardedArray == null && _runtimeArraySizeOwners.TryGetValue(sizeRead, out Node? owner) &&
                _sem.TryGetValue(owner, out Sem? meaning) && meaning is SVal original &&
                (ReferenceEquals(original.Expr, array) || (original.Expr is HLocal or HArg && array is HLocal or HArg && HirCleanup.Same(original.Expr, array))))
                guardedArray = owner;

            bool signed;
            if (index.Op is Op.SExt or Op.ZExt && index.In.Length == 1 && index.In[0].Type == VT.I32)
                signed = index.Op == Op.SExt;
            else if (index.IsConst && IrBuilder.SImm(index) is >= int.MinValue and <= uint.MaxValue)
                signed = IrBuilder.SImm(index) < 0;
            else if (guardedArray != null && ArrayIndexGuard(guardedArray, index, product)) signed = false;
            else continue; // arbitrary 64-bit multiplication may wrap before the address is consumed

            HExpr elementIndex;
            if (_materialize.Contains(product) || _capturedValues.ContainsKey(product))
            {
                // Do not extract an old mutable index from an already-saved byte offset. With a uint32
                // stride and a proven 32-bit index (or an in-bounds nonnegative loop index), this product
                // fits signed/unsigned 64 bits respectively, so its quotient is exact and size is nonzero.
                HExpr numerator = new HConv(signed ? HConvKind.I8 : HConvKind.U8, IntValue(product))
                    { Type = signed ? _long : _ulong };
                HExpr denominator = new HConv(HConvKind.U8,
                    new HTypeExpr(HTypeOp.SizeOf, elementType, null) { Type = _uint }) { Type = _ulong };
                elementIndex = new HBinary(signed ? HBinaryOp.Div : HBinaryOp.DivUn, numerator, denominator)
                    { Type = signed ? _long : _ulong };
            }
            else elementIndex = IntValue(index); // retain the original extension and native capture identity
            return new PLocation(new HElement { Array = array, Index = elementIndex, Type = elementType }, elementType);
        }
        return null;
    }

    private Place? RuntimeArrayReferencePlace(SRef reference, AddressParts address, int size)
    {
        if (address.Offset != 0 || reference.Location is not HElement { Array.Type: SzArraySig array, Index: HConst { Value: int first } } element ||
            first != 0 || reference.Type.Key != array.ElementType.Key) return null;
        return RuntimeArrayElementPlace(element.Array, array.ElementType,
            address with { Offset = _header + 2 * _ptr }, size, null);
    }
}
