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
        // ELF input and the ARM64 decoder read little-endian words. Only a proved ordinary STR unsigned
        // immediate is covered here. Release/exclusive/atomic stores, vectors, and synthesized stores with
        // no native instruction retain their existing diagnostic instead of becoming a wider RMW.
        NativeImage image = _m.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 ||
            store.Addr < _fn.Address || store.Addr >= _fn.End || (_fn.End - store.Addr) < 4 ||
            (store.Addr & 3) != 0 || !image.TrySpan(store.Addr, 4, out _))
            return false;
        uint word = image.U32(store.Addr);
        if ((word & 0x3FC00000u) != 0x39000000u || (1 << (int)(word >> 30)) != size) return false;

        // Older volatile lowering can pair an ordinary store with a barrier. Fail closed for a function
        // containing DMB/DSB/ISB rather than weakening that synchronization to a plain field assignment.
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
            HDeref d => new HDeref(Capture(d.Pointer, d.Pointer.Type!)) { Type = type },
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
        TypeSig wide = part.FieldSize == 8 ? _ulong : _uint;
        HConvKind wideKind = part.FieldSize == 8 ? HConvKind.U8 : HConvKind.U4;
        TypeSig reference = _m.Sigs.ByRef(fieldType);

        // Evaluate the receiver's ingredients once and the RHS once, in that order. Only afterwards
        // may the field address fault or its old bits be read. RHS changes to the same field survive in
        // the untouched bytes, and replacing a reference variable does not retarget this store.
        HExpr stableOwner = CapturePartialOwner(owner, store.Addr);
        HExpr incoming = ValueFor(store.In[1], TypeForBits(store.In[1].Type));
        var value = _h.NewLocal(wide, "fieldBits");
        Emit(new HAssign(new HLocal(value) { Type = wide },
            new HConv(wideKind, incoming) { Type = wide }), store.Addr);
        var address = _h.NewLocal(reference, "fieldAddress");
        var field = new HField { Object = stableOwner, Field = part.Field.Field,
            DeclaringType = part.Field.DeclaringType, Type = fieldType };
        Emit(new HAssign(new HLocal(address) { Type = reference },
            new HAddressOf(field) { Type = reference }), store.Addr);

        ulong mask = (1UL << (part.Size * 8)) - 1;
        ulong fieldMask = part.FieldSize == 8 ? ulong.MaxValue : (1UL << (part.FieldSize * 8)) - 1;
        ulong keep = fieldMask & ~(mask << (part.Shift * 8));
        HExpr Constant(ulong bits) => part.FieldSize == 8
            ? new HConst(unchecked((long)bits), wide) : new HConst(unchecked((int)(uint)bits), wide);
        HExpr Pointer() => new HLocal(address) { Type = reference };
        HExpr old = new HConv(wideKind, new HDeref(Pointer()) { Type = fieldType }) { Type = wide };
        HExpr retained = new HBinary(HBinaryOp.And, old, Constant(keep)) { Type = wide };
        HExpr inserted = new HBinary(HBinaryOp.And, new HLocal(value) { Type = wide }, Constant(mask)) { Type = wide };
        if (part.Shift != 0)
            inserted = new HBinary(HBinaryOp.Shl, inserted, new HConst(part.Shift * 8, _int)) { Type = wide };
        HExpr merged = new HBinary(HBinaryOp.Or, retained, inserted) { Type = wide };
        HConvKind fieldKind = ((PrimitiveSig)part.Scalar).Element switch
        {
            Il2CppTypeEnum.I2 => HConvKind.I2, Il2CppTypeEnum.I4 => HConvKind.I4,
            Il2CppTypeEnum.I8 => HConvKind.I8, Il2CppTypeEnum.U8 => HConvKind.U8,
            Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => HConvKind.U2, _ => HConvKind.U4
        };
        Emit(new HAssign(new HDeref(Pointer()) { Type = fieldType },
            new HConv(fieldKind, merged) { Type = fieldType }), store.Addr);
        return true;
    }
}
