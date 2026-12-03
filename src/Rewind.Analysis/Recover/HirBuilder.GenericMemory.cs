using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// The exact managed value whose size this node denotes. The metadata word and lossless widening
    /// qualify; signed widening additionally needs an independent positive int32 range proof.
    /// </summary>
    private TypeSig? RuntimeSizeOf(Node size)
    {
        if (size.Dead) return null;
        Node original = size;
        bool signed = original.Op == Op.SExt;
        if (original.Op is Op.ZExt or Op.SExt && original.Type == VT.I64 && original.In.Length == 1 && original.In[0].Type == VT.I32)
            original = original.In[0];
        if (original.Op != Op.Load || original.Type != VT.I32 || original.In.Length != 1) return null;
        TypeSig? Proved(TypeSig type) => !signed || RuntimeSignedSizeIsPositive(original, size, type) ? type : null;
        // The same immutable descriptor proof is available before block translation. Do not Eval an
        // arbitrary load just to ask what its size means: planning must not read mutable program state.
        if (original.Dead || !MetadataAddress(original.In[0], out Node? basis, out long offset)) return null;
        Sem? meaning = MergedMetadata(basis!) ?? _sem.GetValueOrDefault(basis!);
        var address = new AddressParts(basis, meaning, offset, null, 0);
        if (meaning is SKlass klass)
        {
            if (RuntimeStackSize(original, address, klass.Type) != null) return Proved(klass.Type);
            if (klass.Type is SzArraySig array &&
                RuntimeTypeSizeRead(original, address, array.ElementType, _p.Klass.ElementSize) != null) return Proved(array.ElementType);
        }
        if (meaning is SObjKlass arrayClass && RuntimeArrayElementSize(original, address, arrayClass) is
            SVal { Expr: HTypeExpr { Op: HTypeOp.SizeOf } elementSize })
            return Proved(elementSize.Target);
        return null;
    }

    // LDRSW reads an int32 bit pattern, not a uint32 value. A valid small closed layout or a proved
    // reference slot has its high bit clear. For an unknown generic value layout, require a native
    // strictly-positive signed test of this very metadata read before the widening definition. Do not
    // erase the sign extension merely because the descriptor names some T.
    private bool RuntimeSignedSizeIsPositive(Node read, Node widened, TypeSig type)
    {
        if (_p.Layouts.SizeOf(type) is { Known: true, Size: > 0 } || RuntimeSizeReferenceType(type)) return true;
        if (_cfg == null || widened.Block == null || !_cfg.IsReachable(widened.Block)) return false;
        bool SignedWord(Node node) => !node.Dead && (ReferenceEquals(node, read) ||
            node is { Op: Op.SExt, Type: VT.I64, In.Length: 1 } && ReferenceEquals(node.In[0], read));
        foreach (Block block in _fn.Blocks)
        {
            if (ReferenceEquals(block, widened.Block) || !_cfg.IsReachable(block) ||
                block.Terminator is not { Op: Op.Branch, Dead: false, In.Length: 1 } branch || block.Succs.Count != 2 ||
                ReferenceEquals(block.Succs[0], block.Succs[1]) ||
                branch.In[0] is not { Dead: false, In.Length: 2 } comparison) continue;
            int way;
            if (comparison.Op == Op.CmpLtS && comparison.In[0].IsConstValue(0) && SignedWord(comparison.In[1])) way = 0;
            else if (comparison.Op == Op.CmpLeS && SignedWord(comparison.In[0]) && comparison.In[1].IsConstValue(0)) way = 1;
            else continue;
            Block positive = block.Succs[way];
            if (positive.Preds.Count == 1 && ReferenceEquals(positive.Preds[0], block) &&
                _cfg.Dominates(positive, widened.Block)) return true;
        }
        return false;
    }

    private static bool RuntimeSizeReferenceType(TypeSig type) => type switch
    {
        GenericParamSig parameter => (parameter.Parameter.Flags & GenericParam.ReferenceTypeConstraint) != 0,
        PrimitiveSig p => p.Element is Rewind.Runtime.Il2CppTypeEnum.Object or Rewind.Runtime.Il2CppTypeEnum.String,
        TypeDefSig or GenericInstSig => !type.IsValueType,
        SzArraySig or ArraySig => true,
        _ => false,
    };

    /// <summary>Either an exact closed layout size, or sizeof of this very type, including an owned T.</summary>
    private bool SizeMatchesWholeType(Node size, TypeSig type)
    {
        if (size.Dead || size.Type is not (VT.I32 or VT.I64)) return false;
        if (size.IsConst)
            return !Open(type) && _p.Layouts.SizeOf(type) is { Known: true, Size: > 0 } layout &&
                IrBuilder.SImm(size) == layout.Size;
        return RuntimeSizeType(type) && RuntimeSizeOf(size) is { } sized && sized.Key == type.Key;
    }

    /// <summary>
    /// An already typed complete storage location. The requested copy type must never manufacture a type
    /// for raw frame bytes, a numeric address, a partial field, or an unrelated typed pointer.
    /// </summary>
    private HExpr? WholeMemoryLocation(Node address, TypeSig type)
    {
        if (address.Dead || address.Type.Bytes() != _ptr || !RuntimeSizeType(type)) return null;
        switch (Eval(address))
        {
            case SArrayAddress array when DeferredArrayPlace(array, -1) is PLocation location && location.Type.Key == type.Key:
                return location.Location;
            case SRef reference when reference.Type.Key == type.Key && reference.Location.Type?.Key == type.Key:
                return reference.Location;
            case SVal { Type: ByRefSig byRef } value when byRef.ElementType.Key == type.Key:
                return new HDeref(value.Expr) { Type = type };
            case SVal { Type: PointerSig pointer } value when pointer.ElementType.Key == type.Key:
                return new HDeref(value.Expr) { Type = type };
            case SRuntimeBuffer buffer when buffer.Type.Key == type.Key:
                return new HLocal(buffer.Variable) { Type = type };
            case SFrame frame when !FrameConflicts.Contains(frame.Offset) && _frameTypes.TryGetValue(frame.Offset, out TypeSig? held) && held.Key == type.Key &&
                FramePlace(frame.Offset, -1) is PLocation whole && whole.Type.Key == type.Key:
                return whole.Location;
            default:
                return null;
        }
    }

    /// <summary>
    /// Shared generic code copies or clears one T with the runtime size of that T. The bytes need not be
    /// known at recovery time: typed assignment/default is exact for every valid instantiation, provided
    /// both storage identities are independently known and the size belongs to the same type.
    /// </summary>
    private bool TryEmitRuntimeSizedBlockOp(BlockOp op, ulong address)
    {
        if (!op.IsCopy && !op.Operand.IsConstValue(0)) return false;
        if (RuntimeSizeOf(op.Size) is not { } type || WholeMemoryLocation(op.Destination, type) is not { } target)
            return false;
        HExpr value;
        if (op.IsCopy)
        {
            if (WholeMemoryLocation(op.Operand, type) is not { } source) return false;
            value = source;
        }
        else value = DefaultOf(type);
        // One complete managed value is loaded before it is stored, so identical/overlapping storage does
        // not turn into a sequence of field writes that can overwrite a later source read.
        Emit(new HAssign(target, value), address);
        return true;
    }

    private readonly Dictionary<Node, TypeSig> _runtimeSizeTypes = [];
}
