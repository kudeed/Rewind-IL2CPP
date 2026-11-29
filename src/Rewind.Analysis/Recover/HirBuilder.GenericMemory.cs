using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Kept by the original metadata load, even after its numeric value is materialized into a local.
    // A class's stack-slot size is immutable. Reusing this proof does not reread a mutable program field.
    private readonly Dictionary<Node, TypeSig> _runtimeSizeTypes = [];

    /// <summary>
    /// The exact managed value whose size this node denotes. Only the proved uint32 stack_slot_size load
    /// and its lossless unsigned widening qualify; a guessed layout, signed cast or arithmetic does not.
    /// </summary>
    private TypeSig? RuntimeSizeOf(Node size)
    {
        Node original = size;
        if (original.Op == Op.ZExt && original.Type == VT.I64 && original.In.Length == 1 && original.In[0].Type == VT.I32)
            original = original.In[0];
        if (original.Op != Op.Load || original.Type != VT.I32 || original.In.Length != 1) return null;
        if (_runtimeSizeTypes.TryGetValue(original, out TypeSig? known)) return known;
        // The same immutable descriptor proof is available before block translation. Do not Eval an
        // arbitrary load just to ask what its size means: planning must not read mutable program state.
        if (original.Dead || !MetadataAddress(original.In[0], out Node? basis, out long offset)) return null;
        Sem? meaning = MergedMetadata(basis!) ?? _sem.GetValueOrDefault(basis!);
        var address = new AddressParts(basis, meaning, offset, null, 0);
        if (meaning is SKlass klass)
        {
            if (RuntimeStackSize(original, address, klass.Type) != null) return klass.Type;
            if (klass.Type is SzArraySig array &&
                RuntimeTypeSizeRead(original, address, array.ElementType, _p.Klass.ElementSize) != null) return array.ElementType;
        }
        if (meaning is SObjKlass arrayClass && RuntimeArrayElementSize(original, address, arrayClass) != null)
            return _runtimeSizeTypes[original];
        return null;
    }

    /// <summary>Either an exact closed layout size, or sizeof of this very type, including an owned T.</summary>
    private bool SizeMatchesWholeType(Node size, TypeSig type)
    {
        if (size.Type is not (VT.I32 or VT.I64)) return false;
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
        if (address.Type.Bytes() != _ptr || !RuntimeSizeType(type)) return null;
        switch (Eval(address))
        {
            case SArrayAddress array when DeferredArrayPlace(array, -1) is PLocation element && element.Type.Key == type.Key:
                return element.Location;
            case SRef reference when reference.Type.Key == type.Key && reference.Location.Type?.Key == type.Key:
                return reference.Location;
            case SVal { Type: ByRefSig byRef } value when byRef.ElementType.Key == type.Key:
                return new HDeref(value.Expr) { Type = type };
            case SVal { Type: PointerSig pointer } value when pointer.ElementType.Key == type.Key:
                return new HDeref(value.Expr) { Type = type };
            case SFrame frame when _frameTypes.TryGetValue(frame.Offset, out TypeSig? held) && held.Key == type.Key &&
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
}
