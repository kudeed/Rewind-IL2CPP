using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record FixedStorageCopyAddress(HExpr Pointer, int? FrameStart, int Bytes);

    // Copy storage, not elements. A FixedList's original data field is a fully
    // covered FixedBytes value irrespective of padding inside a numerical T.
    // Keep the stricter existing element/indexer and tail-owner rules unchanged.
    private bool FixedListCopyData(TypeSig type, out FieldSlot data)
    {
        data = default;
        if (type is not GenericInstSig { Arguments.Length: 1 } list || Open(type) ||
            list.Definition is not { IsValueType: true } definition ||
            definition.Assembly.Name != "Unity.Collections" || definition.Namespace != "Unity.Collections" ||
            !ReferenceEquals(_m.FindType(definition.ReflectionName), definition) ||
            definition.ReflectionName is not ("Unity.Collections.FixedList32Bytes`1" or
                "Unity.Collections.FixedList64Bytes`1" or "Unity.Collections.FixedList128Bytes`1" or
                "Unity.Collections.FixedList512Bytes`1" or "Unity.Collections.FixedList4096Bytes`1") ||
            !FixedStorageCopyElement(list.Arguments[0], [])) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size <= 0 || layout.Fields.Length != 1) return false;
        data = layout.Fields[0];
        return ReferenceEquals(data.Field.DeclaringType, definition) && !data.Field.IsStatic &&
            (data.Field.Attrs & FieldDef.InitOnly) == 0 && data.Field.Name == "data" &&
            data.Offset == 0 && data.Size == layout.Size &&
            _p.Layouts.SizeOf(data.Type) is { Known: true, Size: > 0 } backing && backing.Size == layout.Size &&
            FixedByteStorage(data.Type);
    }

    // This proves only that T cannot contain a managed or native pointer. Its
    // padding is allowed: these operations copy the exact byte backing and never
    // reinterpret T or infer any element value for an uninitialized byte.
    private bool FixedStorageCopyElement(TypeSig type, HashSet<string> active)
    {
        if (Open(type) || active.Count >= 16 || !active.Add(type.Key)) return false;
        try
        {
            if (type is PrimitiveSig primitive) return primitive.Element is
                Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
            if (type is not TypeDefSig { Definition.IsValueType: true }) return false;
            TypeLayout layout = _p.Layouts.Of(type);
            if (!layout.Known || layout.Size <= 0) return false;
            if (type.Definition is { IsEnum: true }) return layout.Size is 1 or 2 or 4 or 8;
            return layout.Fields.Length > 0 && layout.Fields.All(field =>
                !field.Field.IsStatic && field.Offset >= 0 && field.Size > 0 &&
                (long)field.Offset + field.Size <= layout.Size &&
                _p.Layouts.SizeOf(field.Type) is { Known: true } extent && extent.Size == field.Size &&
                FixedStorageCopyElement(field.Type, active));
        }
        finally { active.Remove(type.Key); }
    }

    private FixedStorageCopyAddress? FixedStorageTailAddress(Node address, int bytes)
    {
        if (bytes <= 0) return null;
        AddressParts parts = Decompose(address);
        if (parts.Scale < 0 || parts.Index != null) return null;
        HExpr owner;
        TypeSig type;
        long inside;
        int? frameStart = null;
        if (parts.BaseSem is SStatics statics)
        {
            if (parts.Offset < 0 || parts.Offset > int.MaxValue) return null;
            var fields = _p.Layouts.Statics(statics.Type).Where(field =>
                field.Field.IsStatic && (field.Field.Attrs & FieldDef.InitOnly) == 0 &&
                parts.Offset >= field.Offset && parts.Offset + bytes <= (long)field.Offset + field.Size &&
                FixedListCopyData(field.Type, out _)).ToArray();
            if (fields.Length != 1) return null;
            FieldSlot field = fields[0];
            type = field.Type;
            inside = parts.Offset - field.Offset;
            owner = new HField { Object = null, Field = field.Field, DeclaringType = statics.Type, Type = type };
        }
        else if (parts.BaseSem is SFrame frame)
        {
            long at;
            try { at = checked((long)frame.Offset + parts.Offset); }
            catch (OverflowException) { return null; }
            if (at < int.MinValue || at > int.MaxValue) return null;
            var owners = _frameTypes.Where(pair => FixedListCopyData(pair.Value, out _) &&
                _p.Layouts.SizeOf(pair.Value) is { Known: true, Size: > 0 } extent &&
                at >= pair.Key && at + bytes <= (long)pair.Key + extent.Size).ToArray();
            if (owners.Length != 1) return null;
            var (start, found) = owners[0];
            type = found;
            inside = at - start;
            int extentSize = _p.Layouts.SizeOf(type).Size;
            foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var (other, view) in views)
            {
                var extent = _p.Layouts.SizeOf(view);
                if (!extent.Known || extent.Size <= 0) return null;
                if (other >= (long)start + extentSize || (long)other + extent.Size <= start) continue;
                if (other != start || view.Key != type.Key) return null;
            }
            if (_rawCells.Any(cell => cell.Key < (long)start + extentSize && (long)cell.Key + cell.Value > start) ||
                _stackBuffers.Any(cell => cell.Key < (long)start + extentSize && (long)cell.Key + cell.Value.Size > start) ||
                _fakeBoxes.Any(cell => cell.Key < (long)start + extentSize &&
                    (long)cell.Key + _header + Math.Max(1, _p.Layouts.SizeOf(cell.Value).Size) > start) ||
                !_frameVars.TryGetValue((start, type.Key), out HVar? variable)) return null;
            owner = new HLocal(variable) { Type = type };
            frameStart = (int)at;
        }
        else return null; // No This, heap receiver, arbitrary ref or NativeArray header.

        if (!FixedListCopyData(type, out FieldSlot data) || inside <= 0 ||
            inside + bytes != data.Size) return null;
        var storage = new HField { Object = owner, DeclaringType = type, Field = data.Field, Type = data.Type };
        TypeSig pointer = _m.Sigs.Pointer(_byte);
        HExpr first = new HConv(HConvKind.U,
            new HAddressOf(storage) { Type = _m.Sigs.ByRef(data.Type) }) { Type = pointer };
        HExpr exact = new HBinary(HBinaryOp.Add, first, new HConst(inside, _long)) { Type = pointer };
        return new FixedStorageCopyAddress(exact, frameStart, bytes);
    }

    private FixedStorageCopyAddress? ExistingStackCopyAddress(Node address, int bytes)
    {
        if (bytes <= 0 || !IsFrameAddress(address, out int start)) return null;
        var buffers = _stackBuffers.Where(pair => start >= pair.Key &&
            (long)start + bytes <= (long)pair.Key + pair.Value.Size).ToArray();
        if (buffers.Length != 1 || BufferAddress(start) is not { } pointer) return null;
        return new FixedStorageCopyAddress(pointer, start, bytes);
    }

    private bool TryEmitFixedStorageByteCopy(Node destination, Node source, int bytes, ulong address)
    {
        if (NoStackBuffers || NoFixedBuffers || bytes <= 0) return false;
        FixedStorageCopyAddress? to = FixedStorageTailAddress(destination, bytes);
        FixedStorageCopyAddress? from;
        if (to != null) from = ExistingStackCopyAddress(source, bytes);
        else
        {
            from = FixedStorageTailAddress(source, bytes);
            to = from == null ? null : ExistingStackCopyAddress(destination, bytes);
        }
        if (to == null || from == null) return false;
        if (to.FrameStart is int target && from.FrameStart is int input &&
            (long)target < (long)input + bytes && (long)input < (long)target + bytes) return false;
        static bool VoidPointer(TypeSig type) => type is PointerSig { ElementType.IsVoid: true };
        var methods = _m.FindType("Unity.Collections.LowLevel.Unsafe.UnsafeUtility")?.Methods.Where(method =>
            method.Name == "MemCpy" && method.IsStatic && !method.IsVirtual && (method.Flags & 7) == 6 &&
            method.GenericParameters.Length == 0 && method.ReturnType.IsVoid && method.Parameters.Length == 3 &&
            VoidPointer(method.Parameters[0].Type) && VoidPointer(method.Parameters[1].Type) &&
            method.Parameters[2].Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 }).ToArray();
        if (methods is not { Length: 1 }) return false;
        Emit(new HEval(new HCall { Method = methods[0], Type = _void, Arguments =
            [to.Pointer, from.Pointer, new HConst((long)bytes, _long)] }), address);
        return true;
    }
}
