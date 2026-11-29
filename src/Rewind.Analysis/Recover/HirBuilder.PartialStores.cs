using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Validated integral-field range. Stores and interior class reads share this layout evidence.
    private sealed record PartialScalarStore(HField Field, TypeSig Scalar, int FieldSize, int Shift, int Size);

    private PartialScalarStore? PartialScalarStoreOf(HExpr owner, TypeSig ownerType, FieldSlot field, int offset, int size)
    {
        if (size is not (1 or 2 or 4) || field.Size is not (2 or 4 or 8) || size >= field.Size ||
            offset < field.Offset || (long)offset + size > (long)field.Offset + field.Size ||
            field.Field.IsStatic || field.Field.IsLiteral || Open(ownerType))
            return null;

        TypeSig scalar = field.Type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }
            ? underlying : field.Type;
        if (scalar is not PrimitiveSig primitive || primitive.Element is not
            (Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char or
             Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8) ||
            BitsOf(scalar) != field.Size * 8)
            return null;

        TypeLayout layout = _p.Layouts.Of(ownerType);
        if (!layout.Known || field.Offset < 0 || (long)field.Offset + field.Size > layout.Size) return null;
        // FieldAt searches base classes, while TypeLayout.Fields contains only the fields declared at
        // that level. Prove the whole hierarchy: a derived or base alias must not overlap the containing
        // field, and the emitted field must retain its actual (possibly instantiated) declaring type.
        int covering = 0, depth = 0;
        TypeSig? declaring = null, level = ownerType;
        var visited = new HashSet<TypeDef>();
        while (level != null)
        {
            if (++depth > 16 || Open(level) || level.Definition is not { } definition ||
                !visited.Add(definition)) return null;
            TypeLayout current = _p.Layouts.Of(level);
            if (!current.Known) return null;
            foreach (FieldSlot other in current.Fields)
            {
                if (other.Offset < 0 || other.Size <= 0 || (long)other.Offset + other.Size > current.Size)
                    return null;
                if (other.Offset >= (long)field.Offset + field.Size ||
                    (long)other.Offset + other.Size <= field.Offset) continue;
                if (!ReferenceEquals(other.Field, field.Field) || other.Offset != field.Offset ||
                    other.Size != field.Size || other.Type.Key != field.Type.Key || ++covering != 1)
                    return null;
                declaring = level;
            }
            level = definition.IsValueType || definition.BaseType == null ? null :
                _m.Sigs.Substitute(definition.BaseType, level is GenericInstSig g ? g.Arguments : [], []);
        }
        if (covering != 1 || declaring == null) return null;
        return new PartialScalarStore(new HField
        {
            Object = owner, Field = field.Field, DeclaringType = declaring, Type = field.Type
        }, scalar, field.Size, offset - field.Offset, size);
    }

    private bool PlainPartialStore(Node store, int size)
    {
        // ELF input and the ARM64 decoder read little-endian words. An ordinary unsigned-offset STR
        // or signed-offset, non-writeback STUR keeps the exact scalar width. The signed STUR offset is
        // address displacement, not a different data conversion. Release/exclusive/atomic stores,
        // writeback, vectors and synthesized stores do not borrow this ordinary byte-access proof.
        NativeImage image = _m.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 ||
            store.Addr < _fn.Address || store.Addr >= _fn.End || (_fn.End - store.Addr) < 4 ||
            (store.Addr & 3) != 0 || !image.TrySpan(store.Addr, 4, out _))
            return false;
        uint word = image.U32(store.Addr);
        bool ordinary = (word & 0x3FC00000u) == 0x39000000u ||
                        (word & 0x3FE00C00u) == 0x38000000u;
        if (!ordinary || (1 << (int)(word >> 30)) != size) return false;

        // Older volatile lowering can pair an ordinary store with a barrier. Fail closed for a function
        // containing DMB/DSB/ISB rather than discarding the original synchronization protocol.
        if (_fn.End <= _fn.Address || _fn.End - _fn.Address > 1_048_576 ||
            (_fn.Address & 3) != 0 || (_fn.End & 3) != 0 ||
            !image.TrySpan(_fn.Address, (int)(_fn.End - _fn.Address), out _))
            return false;
        for (ulong at = _fn.Address; at < _fn.End; at += 4)
            if ((image.U32(at) & 0xFFFFF01Fu) == 0xD503301Fu) return false;
        return true;
    }

    // Stabilize the location's ingredients without dereferencing the destination early. In particular,
    // ldflda on a null class receiver must not run before an unevaluated RHS call.
    private static bool CanCapturePartialOwner(HExpr owner)
    {
        if (owner.Type == null) return false;
        if (!IsStructType(owner.Type)) return true;
        return owner switch
        {
            HLocal or HArg => true,
            HDeref d => d.Pointer.Type is ByRefSig or PointerSig,
            HField { Object: { } outer } => CanCapturePartialOwner(outer),
            _ => false
        };
    }

    private HExpr CapturePartialOwner(HExpr owner, ulong address)
    {
        HExpr Capture(HExpr expression, TypeSig type)
        {
            var local = _h.NewLocal(type, "fieldOwner");
            Emit(new HAssign(new HLocal(local) { Type = type }, expression), address);
            return new HLocal(local) { Type = type };
        }
        TypeSig type = owner.Type!;
        if (!IsStructType(type)) return Capture(owner, type);
        return owner switch
        {
            HDeref d => new HDeref(Capture(d.Pointer, d.Pointer.Type!)) { Type = type, Unaligned = d.Unaligned },
            HField f => new HField
            {
                Object = CapturePartialOwner(f.Object!, address), Field = f.Field,
                DeclaringType = f.DeclaringType, Type = type
            },
            _ => new HDeref(Capture(new HAddressOf(owner) { Type = _m.Sigs.ByRef(type) },
                _m.Sigs.ByRef(type))) { Type = type }
        };
    }

    private static bool PartialStoreInteger(TypeSig type)
    {
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 };
    }

    private HExpr PartialScalarAddress(HExpr fieldAddress, TypeSig view, int displacement) =>
        new HBinary(HBinaryOp.Add, fieldAddress, new HConst(displacement, _nint))
        { Type = _m.Sigs.ByRef(view) };

    private bool EmitPartialScalarStore(Node store, Place place)
    {
        if (place.PartialStore is not { } part || store.In.Length < 2 ||
            !store.In[1].Type.IsInt() || store.In[1].Type.Bytes() != part.Size ||
            part.Field.Object is not { } owner || !CanCapturePartialOwner(owner) ||
            !PlainPartialStore(store, part.Size) ||
            Eval(store.In[1]) is not SVal { Type: { } inputType } || !PartialStoreInteger(inputType))
            return false;

        // Integer IR lanes can still carry floating/aggregate/reference semantics. Narrowing those with
        // ValueFor would not prove their raw bits. Only an already integral expression (including a proved
        // bit-cast result or enum backing value) enters this rule; other meanings retain their diagnostics.
        TypeSig fieldType = part.Field.Type!;
        TypeSig view = TypeForBits(store.In[1].Type);
        TypeSig reference = _m.Sigs.ByRef(fieldType);

        // Evaluate the receiver's ingredients and the RHS once, in native order. Only then form
        // the field byref, so its null check cannot move before an RHS call or throwing read.
        HExpr stableOwner = CapturePartialOwner(owner, store.Addr);
        var value = _h.NewLocal(view, "fieldBits");
        Emit(new HAssign(new HLocal(value) { Type = view }, ValueFor(store.In[1], view)), store.Addr);
        var address = _h.NewLocal(reference, "fieldAddress");
        var field = new HField { Object = stableOwner, Field = part.Field.Field,
            DeclaringType = part.Field.DeclaringType, Type = fieldType };
        Emit(new HAssign(new HLocal(address) { Type = reference },
            new HAddressOf(field) { Type = reference }), store.Addr);

        // The proved interval is wholly inside this integral field. Keep the native store width:
        // widening it to a read/modify/write would touch other bytes and lose concurrent updates
        // to them even when neither access is volatile. Byte arithmetic retains the managed root.
        HExpr pointer = PartialScalarAddress(new HLocal(address) { Type = reference }, view, part.Shift);
        Emit(new HAssign(new HDeref(pointer) { Type = view, Unaligned = true },
            new HLocal(value) { Type = view }), store.Addr);
        return true;
    }
}
