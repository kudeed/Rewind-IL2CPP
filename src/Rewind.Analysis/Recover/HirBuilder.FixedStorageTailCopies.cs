using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly record struct FixedStorageTailPart(FieldSlot Field, int Inside, int Bytes, int SourceOffset);

    // This is a storage certificate, not an element/indexer rule. A structured
    // numeric T is allowed only because all backing bytes remain byte storage.
    // The existing primitive-only FixedListFrameElement contract is unchanged.
    private bool FixedListByteStorage(TypeSig type)
    {
        if (type is not GenericInstSig { Arguments.Length: 1 } instance || Open(type) ||
            type.Definition is not { IsValueType: true } definition ||
            definition.Assembly.Name != "Unity.Collections" || definition.Namespace != "Unity.Collections" ||
            !ReferenceEquals(_m.FindType(definition.ReflectionName), definition) ||
            definition.Name is not ("FixedList32Bytes\u00601" or "FixedList64Bytes\u00601" or
                "FixedList128Bytes\u00601" or "FixedList512Bytes\u00601" or "FixedList4096Bytes\u00601") ||
            !ExactNumericalValue(instance.Arguments[0], [])) return false;
        TypeLayout layout = _p.Layouts.Of(type);
        if (!layout.Known || layout.Size <= 0 || layout.Fields.Length != 1) return false;
        FieldSlot field = layout.Fields[0];
        return ReferenceEquals(field.Field.DeclaringType, definition) && field.Field.Name == "data" &&
            !field.Field.IsStatic && (field.Field.Attrs & FieldDef.InitOnly) == 0 &&
            field.Offset == 0 && field.Size == layout.Size && FixedByteStorage(field.Type);
    }

    private FixedStorageTailPart[]? FixedStorageTailParts(TypeSig owner, int offset, int size)
    {
        if (owner is not TypeDefSig { Definition.IsValueType: true } || Open(owner) || offset <= 0 || size <= 0)
            return null;
        TypeLayout layout = _p.Layouts.Of(owner);
        if (!layout.Known || (long)offset + size != layout.Size) return null;
        FieldSlot[] fields = layout.Fields.Where(field => field.Offset < (long)offset + size &&
            (long)field.Offset + field.Size > offset).OrderBy(field => field.Offset).ToArray();
        if (fields.Length is < 2 or > 64) return null;
        var result = new List<FixedStorageTailPart>();
        long next = offset;
        for (int i = 0; i < fields.Length; i++)
        {
            FieldSlot field = fields[i];
            if (field.Field.IsStatic || (field.Field.Attrs & FieldDef.InitOnly) != 0 ||
                (field.Field.Attrs & FieldDef.AccessMask) != 6 || field.Size <= 0 ||
                _p.Layouts.SizeOf(field.Type) is not { Known: true } extent || extent.Size != field.Size) return null;
            int inside = i == 0 ? offset - field.Offset : 0;
            if (i == 0)
            {
                if (inside <= 0 || inside >= field.Size || !FixedListByteStorage(field.Type)) return null;
            }
            else if (field.Offset != next || !ExactNumericalValue(field.Type, [])) return null;
            int count = field.Size - inside;
            if ((long)field.Offset + inside != next || (long)field.Offset + field.Size > layout.Size) return null;
            result.Add(new FixedStorageTailPart(field, inside, count, checked((int)(next - offset))));
            next += count;
        }
        return next == layout.Size ? result.ToArray() : null;
    }

    // Only an already represented local value can expose these certified field
    // addresses. Never raw-address This, a managed heap receiver, a NativeArray
    // header, or a containing owner whose target-runtime layout may differ.
    private bool TryEmitFixedStorageTailCopy(Node destination, Node source, int size, ulong address)
    {
        if (NoStackBuffers || NoFixedBuffers || !IsFrameAddress(source, out int from) ||
            !_mixedCopyScratchBuffers.Contains((from, size)) || BufferAddress(from) is not { } buffer ||
            !IsFrameAddress(destination, out int to) ||
            (long)to < (long)from + size && (long)from < (long)to + size ||
            FrameObjectAt(to) is not int start || !_frameTypes.TryGetValue(start, out TypeSig? type) ||
            !_frameVars.TryGetValue((start, type.Key), out HVar? variable) ||
            FixedStorageTailParts(type, to - start, size) is not { } parts) return false;
        var layout = _p.Layouts.SizeOf(type);
        foreach (var views in new[] { _frameTypes, RefinedFrameTypes })
            foreach (var (at, view) in views)
            {
                var extent = _p.Layouts.SizeOf(view);
                if (!extent.Known || extent.Size <= 0) return false;
                if ((long)at >= (long)start + layout.Size || (long)at + extent.Size <= start) continue;
                if (at != start || view.Key != type.Key) return false;
            }
        if (_rawCells.Any(cell => cell.Key < (long)start + layout.Size && (long)cell.Key + cell.Value > start) ||
            _stackBuffers.Any(cell => cell.Key < (long)start + layout.Size && (long)cell.Key + cell.Value.Size > start) ||
            _fakeBoxes.Any(cell => cell.Key < (long)start + layout.Size &&
                (long)cell.Key + _header + Math.Max(1, _p.Layouts.SizeOf(cell.Value).Size) > start))
            return false;
        static bool VoidPointer(TypeSig candidate) => candidate is PointerSig { ElementType.IsVoid: true };
        MethodDef? method = _m.FindType("Unity.Collections.LowLevel.Unsafe.UnsafeUtility")?.Methods.SingleOrDefault(candidate =>
            candidate.Name == "MemCpy" && candidate.IsStatic && candidate.GenericParameters.Length == 0 &&
            candidate.ReturnType.IsVoid && candidate.Parameters.Length == 3 &&
            VoidPointer(candidate.Parameters[0].Type) && VoidPointer(candidate.Parameters[1].Type) &&
            candidate.Parameters[2].Type is PrimitiveSig { Element: Il2CppTypeEnum.I8 });
        if (method == null) return false;
        TypeSig bytes = _m.Sigs.Pointer(_byte);
        HExpr Add(HExpr pointer, int displacement) => displacement == 0 ? pointer :
            new HBinary(HBinaryOp.Add, pointer, new HConst(displacement, _long)) { Type = bytes };
        var owner = new HLocal(variable) { Type = type };
        // Byte copies also preserve float/NaN payloads and tolerate the scratch
        // tail's unaligned510/522 displacements. Do not use typed ldobj/ldind.
        foreach (FixedStorageTailPart part in parts)
        {
            var field = new HField { Object = owner, DeclaringType = type, Field = part.Field.Field, Type = part.Field.Type };
            HExpr target = new HConv(HConvKind.U,
                new HAddressOf(field) { Type = _m.Sigs.ByRef(part.Field.Type) }) { Type = bytes };
            HExpr input = new HConv(HConvKind.U, buffer) { Type = bytes };
            Emit(new HEval(new HCall { Method = method, Type = _void, Arguments =
                [Add(target, part.Inside), Add(input, part.SourceOffset), new HConst((long)part.Bytes, _long)] }), address);
        }
        return true;
    }
}
