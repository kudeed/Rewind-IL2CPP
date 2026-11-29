using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A native scalar-width read over several complete primitive array elements. The resolved element
    /// proves alignment and the element scale; its type proves how many bytes each entry contributes.
    /// Keep those entries separate so taking the high half reads the next entry, not bits above the first.
    /// </summary>
    private Sem WideArrayRead(Node load, HElement first, TypeSig elementType, int elementSize)
    {
        int size = load.Type.Bytes();
        // A pre-build peek may discover the complete range before the ordinary use-count plan.
        // Selection here is safe only before emission or at this native load, never at a later use.
        if (!_building || ReferenceEquals(_node, load)) _materialize.Add(load);
        string? why = null;
        if (first.Array.Type is not SzArraySig array || array.ElementType.Key != elementType.Key ||
            first.Type?.Key != elementType.Key)
            why = "wide array read has no exact element type";
        else if (elementType is not PrimitiveSig
                 { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                     Il2CppTypeEnum.Char or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 } ||
                 elementSize is not (1 or 2 or 4) || size is not (2 or 4 or 8) || size <= elementSize || size % elementSize != 0)
            why = "wide array read is not a complete primitive range";
        // The existing materializer reads every part at the load before later calls/stores. Without that
        // planned snapshot a consumer might retain only one lane and silently drop the other array reads.
        else if (!_materialize.Contains(load))
            why = "wide array read has no planned complete snapshot";
        else if (!RepeatableArrayOperand(first.Array) || !RepeatableArrayOperand(first.Index) ||
                 first.Index.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                     Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U })
            why = "wide array read would repeat an unproved address computation";
        if (why != null)
        {
            Problem(why);
            return new SVal(Site(new HOpaque("wide_array_read", first.Array, first.Index)
                { Type = TypeForBits(load.Type) }, why));
        }

        var parts = new List<Part>(size / elementSize);
        for (int offset = 0; offset < size; offset += elementSize)
        {
            int next = offset / elementSize;
            // Keep the native index width, including a saved 64-bit displacement. Every lane is read
            // now; no clamp, masked index, or swallowed null/bounds exception is introduced.
            TypeSig indexType = first.Index.Type!;
            HExpr step = BitsOf(indexType) == 64 ? new HConst((long)next, indexType) : new HConst(next, indexType);
            HExpr index = next == 0 ? first.Index
                : new HBinary(HBinaryOp.Add, first.Index, step) { Type = indexType };
            parts.Add(new Part(offset, elementSize,
                new HElement { Array = first.Array, Index = index, Type = elementType }));
        }
        return new SParts(parts, size);
    }

    // At the native load, an already bound array base identifies a complete primitive range even
    // when the load has just one immediate consumer. Do not evaluate unknown descriptors/loads while
    // deciding: this only selects the existing materializer, and LoadSem still proves the full address.
    private bool NeedsCompleteArraySnapshot(Node load)
    {
        if (load.Op != Op.Load || load.In.Length != 1 || _materialize.Contains(load) || !IsUsed(load) ||
            load.Type.Bytes() is not (2 or 4 or 8)) return false;
        var seen = new HashSet<Node>();
        TypeSig? Element(Node value, int depth)
        {
            if (depth > 24 || !seen.Add(value)) return null;
            if (_sem.TryGetValue(value, out Sem? bound))
                return bound switch
                {
                    SArrayAddress address => address.ArrayType.ElementType,
                    SVal { Type: SzArraySig array } => array.ElementType,
                    SNewObject { Type: SzArraySig array } => array.ElementType,
                    _ => null,
                };
            if (value.Type != VT.I64 || value.Op is not (Op.Add or Op.Sub) || value.In.Length != 2) return null;
            return Element(value.In[0], depth + 1) ?? Element(value.In[1], depth + 1);
        }
        TypeSig? element = Element(load.In[0], 0);
        if (element is not PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char or Il2CppTypeEnum.I4 or
                Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 } ||
            _p.Layouts.SizeOf(element) is not { Known: true, Size: 1 or 2 or 4 } size) return false;
        return load.Type.Bytes() > size.Size && load.Type.Bytes() % size.Size == 0;
    }

    /// <summary>
    /// Address components whose repeated evaluation between consecutive primitive reads has no call,
    /// indirect/array read, checked arithmetic, or conversion that could change state. Only immutable
    /// fields are repeated: a mutable/volatile field is not a captured native address, even when this
    /// thread performs no intervening store. A readonly field path can fail before the first read.
    /// </summary>
    private static bool RepeatableArrayOperand(HExpr e) => e switch
    {
        HArg or HLocal or HConst => true,
        HField field => (field.Field.Attrs & (FieldDef.InitOnly | FieldDef.Literal)) != 0 &&
            (field.Object == null || RepeatableArrayOperand(field.Object)),
        HUnary unary => RepeatableArrayOperand(unary.Operand),
        HBinary binary => (binary.Op is HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or HBinaryOp.And or
            HBinaryOp.Or or HBinaryOp.Xor or HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn) &&
            RepeatableArrayOperand(binary.Left) && RepeatableArrayOperand(binary.Right),
        HConv conv => conv.Kind < HConvKind.OvfI1 && RepeatableArrayOperand(conv.Operand),
        _ => false,
    };
}
