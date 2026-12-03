using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Read only the actual scalar bytes of an original eight-byte by-value argument:
/// Int32 at byte zero, or bit zero of Boolean byte four. The trailing three bytes
/// remain padding; this proof never constructs a complete integer representation.
/// </summary>
internal sealed class ScalarArgumentFieldBits
{
    private readonly HArg _argument;
    private readonly TypeSig _type, _int, _uint, _byte, _bool, _long, _ulong;
    private readonly FieldDef _low, _flag;
    private readonly Func<bool> _current;
    internal Node Source { get; }

    private ScalarArgumentFieldBits(HArg argument, TypeSig type, FieldDef low, FieldDef flag,
        Node source, SigFactory sigs, Func<bool> current)
    {
        _argument = argument; _type = type; _low = low; _flag = flag; Source = source; _current = current;
        _int = sigs.Primitive(Il2CppTypeEnum.I4); _uint = sigs.Primitive(Il2CppTypeEnum.U4);
        _byte = sigs.Primitive(Il2CppTypeEnum.U1); _bool = sigs.Primitive(Il2CppTypeEnum.Boolean);
        _long = sigs.Primitive(Il2CppTypeEnum.I8); _ulong = sigs.Primitive(Il2CppTypeEnum.U8);
    }

    internal bool Current() => _current();

    internal HExpr? LowNumber(TypeSig target)
    {
        if ((!ReferenceEquals(target, _int) && !ReferenceEquals(target, _uint)) || !Current()) return null;
        HExpr field = Field(_low, _int);
        return ReferenceEquals(target, _int) ? field : new HConv(HConvKind.U4, field) { Type = _uint };
    }

    internal HExpr? Mask(ulong mask, TypeSig target)
    {
        if ((!ReferenceEquals(target, _long) && !ReferenceEquals(target, _ulong)) ||
            mask is not (0x100000000UL or 0xFFFFFFFFUL) || !Current()) return null;
        HExpr bits;
        if (mask == 0x100000000UL)
        {
            // Preserve the original bit test, including noncanonical Boolean storage.
            // No HSelect, truth comparison, or Boolean normalization replaces this byte's low bit.
            HExpr rawByte = new HConv(HConvKind.U1, Field(_flag, _bool)) { Type = _byte };
            HExpr wide = new HConv(HConvKind.U8, rawByte) { Type = _ulong };
            // Integer HIR literals carry their 64-bit bits as Int64, even for canonical UInt64 types.
            HExpr bit = new HBinary(HBinaryOp.And, wide, new HConst(1L, _ulong)) { Type = _ulong };
            bits = new HBinary(HBinaryOp.Shl, bit, new HConst(32, _int)) { Type = _ulong };
        }
        else
        {
            HExpr word = new HConv(HConvKind.U4, Field(_low, _int)) { Type = _uint };
            bits = new HConv(HConvKind.U8, word) { Type = _ulong };
        }
        return ReferenceEquals(target, _ulong) ? bits : new HConv(HConvKind.I8, bits) { Type = _long };
    }

    private HExpr Field(FieldDef field, TypeSig type) =>
        new HField { Object = _argument, Field = field, DeclaringType = _type, Type = type };

    internal static ScalarArgumentFieldBits? Capture(Il2CppModel model, LiftedMethod lifted,
        HArg argument, Func<TypeSig, TypeLayout> layouts)
    {
        NativeImage image = model.Image;
        MethodDef method = lifted.Method;
        MethodAbi abi = lifted.Abi;
        Function function = lifted.Function;
        int index = argument.Index;
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            !ReferenceEquals(function.Regs, RegisterModel.Arm64) || function.TryRegions.Count != 0 ||
            function.Blocks.Count is < 1 or > 128 || method.Index < 0 || method.Index >= model.Methods.Length ||
            !ReferenceEquals(model.Methods[method.Index], method) || method.Address == 0 || function.Address != method.Address ||
            method.DeclaringType.IsValueType || method.GenericParameters.Length != 0 ||
            method.DeclaringType.GenericParameters.Length != 0 || lifted.ClassArguments.Length != 0 || lifted.MethodArguments.Length != 0 ||
            index != 0 || method.Parameters.Length != 1 || !FixedReturn(model.Sigs, method.ReturnType) ||
            !abi.Known || abi.UsesFullySharedRuntime ||
            abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            argument.Type is not TypeDefSig type || type.Definition is not { } owner ||
            !ReferenceEquals(method.Parameters[index].Type, type) || method.Parameters[index].Position != index ||
            !ReferenceEquals(type, owner.Sig) || !ReferenceEquals(model.Sigs.TypeDef(owner), type) ||
            owner.Index < 0 || owner.Index >= model.Types.Length || !ReferenceEquals(model.Types[owner.Index], owner) ||
            !owner.IsValueType || owner.IsEnum || owner.IsByRefLike || owner.IsInterface ||
            owner.GenericParameters.Length != 0 || (owner.Flags & TypeDef.LayoutMask) != TypeDef.SequentialLayout ||
            owner.PackingSize != 0 || owner.Sizes.InstanceSize != 24 || owner.Sizes.NativeSize != 8 ||
            !PublicOwner(model, owner, 0) || owner.Fields.Length != 2) return null;

        // A previous aggregate argument could change this argument's register even if its own
        // eight-byte layout stayed identical. This rule supports exactly one managed parameter;
        // additionally recompute the complete ABI from current raw metadata, bypassing both caches.
        MethodAbi currentAbi = new Aapcs64Abi(model, new LayoutCalculator(model)).For(method, [], []);
        if (!SameAbi(abi, currentAbi)) return null;
        AbiParam[] parameters = abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == index).ToArray();
        if (parameters is not [{ Pass: PassKind.Integer, Size: 8, Count: 1, IsDouble: false, Position: >= 0 and < 8 } parameter] ||
            !ReferenceEquals(parameter.Type, type) || parameter.Position >= function.Regs.IntArgs.Length ||
            !function.Params.TryGetValue(function.Regs.IntArgs[parameter.Position], out Node? source) ||
            source is not { Dead: false, Op: Op.Param, Type: VT.I64, In.Length: 0, Aux: null, Block: null } ||
            source.Imm != function.Regs.IntArgs[parameter.Position]) return null;

        TypeSig i4 = model.Sigs.Primitive(Il2CppTypeEnum.I4), boolean = model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        FieldDef[] fields = owner.Fields;
        FieldDef[] lows = fields.Where(f => f.Offset == 16 && ReferenceEquals(f.Type, i4)).ToArray();
        FieldDef[] flags = fields.Where(f => f.Offset == 20 && ReferenceEquals(f.Type, boolean)).ToArray();
        if (lows.Length != 1 || flags.Length != 1) return null;
        FieldDef low = lows[0], flag = flags[0];
        if (ReferenceEquals(low, flag) || fields.Distinct().Count() != 2 ||
            fields.Any(f => !ReferenceEquals(f.DeclaringType, owner) || f.IsStatic || f.IsLiteral ||
                (f.Attrs & FieldDef.AccessMask) != 6 || f.Index < 0 || f.Index >= model.Fields.Length ||
                !ReferenceEquals(model.Fields[f.Index], f))) return null;
        TypeLayout layout = layouts(type);
        if (!layout.Known || layout.Size != 8 || layout.DataSize != 5 || layout.Align != 4 || layout.Fields.Length != 2 ||
            layout.Fields.Count(s => ReferenceEquals(s.Field, low) && ReferenceEquals(s.Type, i4) && s.Offset == 0 && s.Size == 4) != 1 ||
            layout.Fields.Count(s => ReferenceEquals(s.Field, flag) && ReferenceEquals(s.Type, boolean) && s.Offset == 4 && s.Size == 1) != 1) return null;
        // Raw offsets and primitive identities above are checked before accepting the cached layout.
        // A previous layout computation cannot hide a pre-capture field or size mutation.
        if (BooleanInvokerSignatureEpoch.Capture(model, [type, method.DeclaringType.Sig, method.ReturnType]) is not { } signatures ||
            TypedInterfaceIntegerSnapshot.Epoch.Capture(function) is not { } graph ||
            NativeBytes(model, function) is not { } nativeCurrent) return null;

        var modelMethods = model.Methods; var modelTypes = model.Types; var modelFields = model.Fields;
        var callerOwner = method.DeclaringType; var callerMethods = callerOwner.Methods; var callerMethodValues = callerMethods.ToArray();
        if (!callerMethods.Contains(method)) return null;
        var methodParameters = method.Parameters; var methodParameterValues = methodParameters.ToArray();
        var parameterTypes = methodParameters.Select(p => p.Type).ToArray();
        var parameterPositions = methodParameters.Select(p => p.Position).ToArray();
        var methodGenerics = method.GenericParameters; var methodReturn = method.ReturnType;
        var methodFlags = method.Flags; var methodImplFlags = method.ImplFlags; int methodIndex = method.Index;
        uint methodToken = method.Token; ulong methodAddress = method.Address; string methodName = method.Name;
        TypeSig[] classArguments = lifted.ClassArguments, methodArguments = lifted.MethodArguments;
        var abiParameters = abi.Params; var abiValues = abiParameters.ToArray();
        var abiReturn = abi.Return; var abiReturnType = abi.ReturnType; int abiReturnSize = abi.ReturnSize;
        int abiReturnCount = abi.ReturnCount; bool abiReturnDouble = abi.ReturnIsDouble;
        var fieldValues = fields.ToArray(); var fieldTypes = fields.Select(f => f.Type).ToArray();
        var fieldOffsets = fields.Select(f => f.Offset).ToArray(); var fieldAttrs = fields.Select(f => f.Attrs).ToArray();
        var fieldIndices = fields.Select(f => f.Index).ToArray(); var fieldTokens = fields.Select(f => f.Token).ToArray();
        var fieldNames = fields.Select(f => f.Name).ToArray();
        var rawSizes = owner.Sizes; int packing = owner.PackingSize; bool packingDefault = owner.PackingSizeIsDefault, classDefault = owner.ClassSizeIsDefault;
        var slots = layout.Fields; var slotValues = slots.ToArray();
        bool Current() => ReferenceEquals(model.Image, image) && image.Arch == CpuArch.Arm64 && image.PointerSize == 8 &&
            ReferenceEquals(model.Methods, modelMethods) && ReferenceEquals(model.Types, modelTypes) && ReferenceEquals(model.Fields, modelFields) &&
            ReferenceEquals(modelMethods[methodIndex], method) && method.Index == methodIndex && method.Token == methodToken &&
            method.Address == methodAddress && method.Name == methodName && method.Flags == methodFlags && method.ImplFlags == methodImplFlags &&
            ReferenceEquals(method.DeclaringType, callerOwner) && !callerOwner.IsValueType &&
            ReferenceEquals(callerOwner.Methods, callerMethods) &&
            callerMethods.SequenceEqual(callerMethodValues) && ReferenceEquals(method.GenericParameters, methodGenerics) &&
            methodGenerics.Length == 0 && ReferenceEquals(method.ReturnType, methodReturn) &&
            ReferenceEquals(method.Parameters, methodParameters) && methodParameters.Length == 1 &&
            methodParameters.SequenceEqual(methodParameterValues) &&
            methodParameters.Select(p => p.Type).SequenceEqual(parameterTypes) && methodParameters.Select(p => p.Position).SequenceEqual(parameterPositions) &&
            ReferenceEquals(lifted.Method, method) && ReferenceEquals(lifted.Function, function) && ReferenceEquals(lifted.Abi, abi) &&
            ReferenceEquals(lifted.ClassArguments, classArguments) && classArguments.Length == 0 &&
            ReferenceEquals(lifted.MethodArguments, methodArguments) && methodArguments.Length == 0 &&
            abi.Known && !abi.UsesFullySharedRuntime && !abi.UsesFullySharedReturnBuffer && abi.ReturnBuffer == null && SameAbi(abi, currentAbi) &&
            ReferenceEquals(abi.Params, abiParameters) && abiParameters.Count == abiValues.Length &&
            abiParameters.Zip(abiValues).All(p => ReferenceEquals(p.First, p.Second)) &&
            abi.Return == abiReturn && ReferenceEquals(abi.ReturnType, abiReturnType) && abi.ReturnSize == abiReturnSize &&
            abi.ReturnCount == abiReturnCount && abi.ReturnIsDouble == abiReturnDouble &&
            argument.Index == index && ReferenceEquals(argument.Type, type) && index < methodParameters.Length &&
            ReferenceEquals(methodParameters[index].Type, type) && methodParameters[index].Position == index &&
            abiParameters.Count(p => ReferenceEquals(p, parameter)) == 1 &&
            low.Offset == 16 && flag.Offset == 20 && ReferenceEquals(low.Type, i4) && ReferenceEquals(flag.Type, boolean) &&
            fields.All(f => !f.IsStatic && !f.IsLiteral && (f.Attrs & FieldDef.AccessMask) == 6) &&
            owner.Sizes.InstanceSize == 24 && owner.Sizes.NativeSize == 8 && owner.PackingSize == 0 &&
            (owner.Flags & TypeDef.LayoutMask) == TypeDef.SequentialLayout &&
            owner.IsValueType && !owner.IsEnum && !owner.IsByRefLike && !owner.IsInterface && owner.GenericParameters.Length == 0 &&
            PublicOwner(model, owner, 0) && ReferenceEquals(owner.Fields, fields) && fields.SequenceEqual(fieldValues) && owner.Sizes == rawSizes &&
            owner.PackingSize == packing && owner.PackingSizeIsDefault == packingDefault && owner.ClassSizeIsDefault == classDefault &&
            fields.Select(f => f.Type).SequenceEqual(fieldTypes) && fields.Select(f => f.Offset).SequenceEqual(fieldOffsets) &&
            fields.Select(f => f.Attrs).SequenceEqual(fieldAttrs) && fields.Select(f => f.Index).SequenceEqual(fieldIndices) &&
            fields.Select(f => f.Token).SequenceEqual(fieldTokens) && fields.Select(f => f.Name).SequenceEqual(fieldNames) &&
            fields.All(f => ReferenceEquals(f.DeclaringType, owner) && f.Index >= 0 && f.Index < modelFields.Length && ReferenceEquals(modelFields[f.Index], f)) &&
            ReferenceEquals(layout.Fields, slots) && slots.SequenceEqual(slotValues) &&
            layout.Known && layout.Size == 8 && layout.DataSize == 5 && layout.Align == 4 &&
            signatures.Unchanged() && graph.Unchanged(function) && nativeCurrent();
        if (!Current()) return null;
        return new ScalarArgumentFieldBits(argument, type, low, flag, source, model.Sigs, Current);
    }

    private static bool FixedReturn(SigFactory sigs, TypeSig type) =>
        type is PrimitiveSig { Element: Il2CppTypeEnum.Void or Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I4 or
            Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } primitive &&
        ReferenceEquals(type, sigs.Primitive(primitive.Element));

    private static bool SameAbi(MethodAbi actual, MethodAbi expected) =>
        actual.Known == expected.Known && actual.Return == expected.Return &&
        ReferenceEquals(actual.ReturnType, expected.ReturnType) && actual.ReturnSize == expected.ReturnSize &&
        actual.ReturnCount == expected.ReturnCount && actual.ReturnIsDouble == expected.ReturnIsDouble &&
        actual.UsesFullySharedRuntime == expected.UsesFullySharedRuntime &&
        actual.UsesFullySharedReturnBuffer == expected.UsesFullySharedReturnBuffer &&
        actual.Params.Count == expected.Params.Count && actual.Params.Zip(expected.Params).All(pair =>
            pair.First.Role == pair.Second.Role && pair.First.ArgumentIndex == pair.Second.ArgumentIndex &&
            ReferenceEquals(pair.First.Type, pair.Second.Type) && pair.First.Pass == pair.Second.Pass &&
            pair.First.Position == pair.Second.Position && pair.First.IsDouble == pair.Second.IsDouble &&
            pair.First.Size == pair.Second.Size && pair.First.Count == pair.Second.Count);

    private static bool PublicOwner(Il2CppModel model, TypeDef owner, int depth) => depth < 16 &&
        owner.Index >= 0 && owner.Index < model.Types.Length && ReferenceEquals(model.Types[owner.Index], owner) &&
        (owner.Flags & TypeDef.VisibilityMask) == (owner.DeclaringType == null ? 1u : 2u) &&
        (owner.DeclaringType == null || PublicOwner(model, owner.DeclaringType, depth + 1));

    private static Func<bool>? NativeBytes(Il2CppModel model, Function function)
    {
        NativeImage image = model.Image; ulong start = function.Address, end = function.End;
        if (end <= start || end - start > 65536 || image.SectionAt(start) is not { IsExecutable: true } section ||
            end > section.End || !image.TrySpan(start, (int)(end - start), out var bytes)) return null;
        byte[] saved = bytes.ToArray();
        return () => ReferenceEquals(model.Image, image) && function.Address == start && function.End == end &&
            ReferenceEquals(image.SectionAt(start), section) && section.IsExecutable && end <= section.End &&
            image.TrySpan(start, saved.Length, out var current) && current.SequenceEqual(saved);
    }
}
