using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Native loads use byte displacements even when the recovered source names
    // a struct pointer. Dereferencing that pointer at +8 as the entire struct
    // loses the field's type (for example UnsafeList<T>.Length). Resolve the
    // original member, and express whole-element strides with managed sizeof
    // so additional target-runtime safety fields cannot change the indexing.
    private Place NativeStructPointerPlace(AddressParts parts, HExpr pointer, TypeSig owner, int size)
    {
        if (_p.Layouts.SizeOf(owner) is not { Known: true, Size: > 0 } layout)
            return new PUnknown("native struct pointer element layout is unknown");
        // A managed element reference (for example Span<Hit>) keeps GC tracking
        // while whole-element strides use target sizeof and fields use their
        // identities. Only raw native pointers require a reference-free owner.
        bool managedElement = pointer.Type is ByRefSig reference && reference.ElementType.Key == owner.Key &&
            IsStructType(owner) && !Open(owner);
        if (!managedElement && !IsFixedNativeStorage(owner))
            return new PUnknown("native struct pointer element contains managed references or an unknown field layout");
        if (parts.Index != null && (parts.Scale < 0 || parts.Scale % layout.Size != 0))
            return new PUnknown("native struct pointer index does not name whole elements");
        long element = Math.DivRem(parts.Offset, layout.Size, out long inside);
        if (inside < 0) { inside += layout.Size; element--; }
        if (size > 0 && inside + size > layout.Size)
            return new PUnknown("native struct pointer access crosses an element boundary");
        HExpr? index = null;
        if (parts.Index != null)
        {
            HExpr originalIndex = Value(parts.Index);
            if (originalIndex.Type is not PrimitiveSig || IsFloat(originalIndex.Type))
                return new PUnknown("native struct pointer index is not an integer");
            index = new HConv(HConvKind.I8, originalIndex) { Type = _long };
            long stride = parts.Scale / layout.Size;
            if (stride != 1) index = new HBinary(HBinaryOp.Mul, index, new HConst(stride, _long)) { Type = _long };
        }
        if (element != 0)
            index = index == null ? new HConst(element, _long)
                : new HBinary(HBinaryOp.Add, index, new HConst(element, _long)) { Type = _long };
        if (index != null)
        {
            HExpr width = new HConv(HConvKind.I8, new HTypeExpr(HTypeOp.SizeOf, owner, null) { Type = _int }) { Type = _long };
            HExpr displacement = new HBinary(HBinaryOp.Mul, index, width) { Type = _long };
            pointer = new HBinary(HBinaryOp.Add, pointer, new HConv(HConvKind.I, displacement) { Type = _nint })
                { Type = pointer.Type is ByRefSig ? _m.Sigs.ByRef(owner) : _m.Sigs.Pointer(owner) };
        }
        var value = new HDeref(pointer) { Type = owner };
        if (inside == 0 && (size < 0 || size == layout.Size)) return new PLocation(value, owner);
        return FieldPlace(value, owner, checked((int)inside), size);
    }

    // An open T* has a known pointer width even when T itself is runtime-sized.
    // Native container headers can therefore expose their fixed fields without
    // assigning a size or managed-reference interpretation to their element T.
    private bool IsFixedNativeStorage(TypeSig type, int depth = 0)
    {
        if (depth > 16 || type.IsVoid || type is ByRefSig || IsReference(type)) return false;
        if (type is PointerSig || type is PrimitiveSig || type.Definition is { IsEnum: true }) return true;
        if (!IsStructType(type)) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        return layout.Known && layout.Size > 0 && layout.Fields.All(field =>
            field.Size > 0 && IsFixedNativeStorage(field.Type, depth + 1));
    }

    // NativeList and similar one-word values carry a native pointer in a GPR.
    // Do not reinterpret arbitrary integer wrappers or managed references.
    private bool IsNativePointerWrapper(TypeSig type)
    {
        for (int depth = 0; depth < 4; depth++)
        {
            if (Open(type) || type.Definition is not { IsValueType: true, IsEnum: false } definition || type is PrimitiveSig ||
                _p.Layouts.SizeOf(type) is not { Known: true, Size: var size } || size != _ptr ||
                definition.Fields.Count(f => !f.IsStatic) != 1 ||
                _p.Layouts.FieldAt(type, 0) is not { Offset: 0 } only || only.Size != _ptr) return false;
            if (only.Type is PointerSig) return true;
            type = only.Type;
        }
        return false;
    }

    private HExpr? NativeBufferAddress(Node address)
    {
        AddressParts parts = Decompose(address);
        if (parts.Scale < 0) return null;
        HExpr? pointer = null;
        if (parts.BaseSem is SVal value)
        {
            HExpr expression = value.Expr;
            TypeSig? type = expression.Type;
            // A certified partial-copy phi stays a managed byte reference
            // until this original byte-operation argument is formed.
            if (parts.Base is { } phi && _exactCopyAddressPhis.ContainsKey(phi) &&
                parts.Index == null && parts.Offset == 0 &&
                type is ByRefSig reference && reference.ElementType.Key == _byte.Key)
                pointer = expression;
            for (int depth = 0; type != null && depth < 4 && IsNativePointerWrapper(type) &&
                _p.Layouts.FieldAt(type, 0) is { } field; depth++)
            {
                expression = new HField { Object = expression, Field = field.Field, DeclaringType = type, Type = field.Type };
                type = field.Type;
            }
            if (type is PointerSig) pointer = expression;
        }
        else if (parts.BaseSem is SFrame frame)
        {
            long offset = (long)frame.Offset + parts.Offset;
            if (offset < int.MinValue || offset > int.MaxValue) return null;
            if (BufferAddress((int)offset) is { } buffer)
            {
                pointer = buffer;
                // BufferAddress already includes the constant displacement.
                parts = parts with { Offset = 0 };
            }
            // Typed managed locals stay on the typed copy/default route. Their
            // target-runtime layout (for example NativeArray Editor safety data)
            // may differ from IL2CPP's original layout; a native-sized memcpy
            // must never overwrite their managed representation blindly.

        }
        if (pointer == null) return null;
        TypeSig bytes = _m.Sigs.Pointer(_byte);
        HExpr result = new HConv(HConvKind.U, pointer) { Type = bytes };
        if (parts.Index != null)
        {
            HExpr index = Value(parts.Index);
            if (index.Type is not PrimitiveSig || IsFloat(index.Type)) return null;
            HExpr offset = new HConv(HConvKind.I8, index) { Type = _long };
            if (parts.Scale != 1) offset = new HBinary(HBinaryOp.Mul, offset, new HConst(parts.Scale, _long)) { Type = _long };
            result = new HBinary(HBinaryOp.Add, result, offset) { Type = bytes };
        }
        if (parts.Offset != 0) result = new HBinary(HBinaryOp.Add, result, new HConst(parts.Offset, _long)) { Type = bytes };
        return result;
    }

    // These are exact native byte operations, including memset's low-byte value,
    // a 64-bit byte count and memmove's overlap semantics. They apply only to
    // proven native storage; a managed object's address is never manufactured.
    // UnityCsReference: Modules/ManagedKernel/Managed/Unsafe/UnsafeUtility.bindings.cs
    private bool TryEmitNativeBlock(Node call, HelperInfo helper)
    {
        Node? destination = IntAt(call, 0), source = IntAt(call, 1), length = IntAt(call, 2);
        if (destination == null || source == null || length == null) return false;
        string name = helper.Kind == HelperKind.Memset ? "MemSet" : helper.Name == "memmove" ? "MemMove" : helper.Name == "memcpy" ? "MemCpy" : "";
        return name.Length != 0 && EmitNativeBytes(call, destination, source, length, helper.Kind == HelperKind.Memset, name);
    }

    private bool TryEmitNativeBlock(Node call, Rewind.Analysis.Passes.BlockOp block)
    {
        // Only compiler-generated byte-operation intrinsics enter here. A native
        // memmove keeps its own overlap-aware helper path above.
        if (call.Aux is not CallInfo { Intrinsic: not null }) return false;
        return EmitNativeBytes(call, block.Destination, block.Operand, block.Size, !block.IsCopy, block.IsCopy ? "MemCpy" : "MemSet");
    }

    private bool EmitNativeBytes(Node call, Node destination, Node source, Node length, bool fill, string name)
    {
        if (fill && EmptyNativeFillHere(call, destination, source, length)) return true;
        int fixedCount = length.IsConst && length.Imm is > 0 and <= 65536 ? checked((int)length.Imm) : 0;
        HExpr? to = NativeBufferAddress(destination) ??
            (fixedCount != 0 ? ExactValueByteAddress(destination, fixedCount) : null);
        if (to == null) return false;
        HExpr? from = fill ? null : NativeBufferAddress(source) ??
            (fixedCount != 0 ? ExactValueByteAddress(source, fixedCount) : null);
        if (!fill && from == null) return false;
        static bool VoidPointer(TypeSig t) => t is PointerSig { ElementType.IsVoid: true };
        MethodDef? method = _m.FindType("Unity.Collections.LowLevel.Unsafe.UnsafeUtility")?.Methods.SingleOrDefault(m =>
            m.Name == name && m.IsStatic && m.GenericParameters.Length == 0 && m.ReturnType.IsVoid &&
            m.Parameters.Length == 3 && VoidPointer(m.Parameters[0].Type) &&
            (fill ? m.Parameters[1].Type is PrimitiveSig { Element: Il2CppTypeEnum.U1 } : VoidPointer(m.Parameters[1].Type)) &&
            m.Parameters[2].Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 });
        if (method == null)
        {
            Problem("native byte operation requires exact UnsafeUtility." + name + " pointer/byte/Int64 contract");
            return false;
        }
        HExpr second = fill ? new HConv(HConvKind.U1, Value(source)) { Type = _byte } : from!;
        HExpr count = new HConv(HConvKind.I8, Value(length)) { Type = _long };
        Emit(new HEval(new HCall { Method = method, Arguments = [to, second, count], Type = _void }), call.Addr);
        return true;
    }
}
