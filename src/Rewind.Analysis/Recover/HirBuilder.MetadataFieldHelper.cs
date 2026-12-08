using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitMetadataFieldHelper(Node call, HelperInfo helper, bool tail)
    {
        bool store = helper.Kind == HelperKind.WriteInstanceFieldData;
        int count = store ? 3 : 2;
        if (!helper.MetadataFieldCallerProof || _ptr != 8 ||
            _m.Image.Format != Rewind.Binary.ImageFormat.Elf || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            helper.Arm64Clobbers != (store ? Arm64MetadataFieldHelperShape.StoreClobbers : Arm64MetadataFieldHelperShape.AddressClobbers) ||
            helper.Kind is not (HelperKind.GetInstanceFieldDataPointer or HelperKind.WriteInstanceFieldData) ||
            helper.IntArgs != count || helper.NoReturn || helper.ReturnsValue == store ||
            (store ? helper.MetadataFieldStoreWidth is not (4 or 8) : helper.MetadataFieldStoreWidth != 0) ||
            call.Op is not (Op.Call or Op.TailCall) ||
            call.Aux is not CallInfo { Indirect: false, NoReturn: false, Intrinsic: null } info ||
            call.In.Length != count || info.Slots.Count != count ||
            info.Slots.Where((s, i) => s.Kind != ArgSlotKind.IntReg || s.Index != i).Any() ||
            call.In[0].Type != VT.I64 || call.In[1].Type != VT.I64 ||
            !DispatchReturnLanes(call, store ? ReturnKind.Void : ReturnKind.Integer) ||
            _uses.TryGetValue(call, out List<Node>? direct) && direct.Any(n => !n.Dead && n.Op != Op.Proj) ||
            tail && (!store || _abi.Return != ReturnKind.Void || !_method.ReturnType.IsVoid))
            return false;

        // Inspect only the metadata argument. No speculative Value() of klass/field
        // records may turn a rejected proof into a new managed-data diagnostic.
        if (MetadataFieldInfo(call.In[1]) is not { } metadata ||
            !MetadataField(metadata, call.In[0], out HField field, out bool stackLocation))
            return false;
        if (store)
        {
            if ((field.Field.Attrs & FieldDef.InitOnly) != 0 &&
                !(_method.IsConstructor && ReferenceEquals(_method.DeclaringType, field.Field.DeclaringType)))
                return false;
            int width = helper.MetadataFieldStoreWidth;
            if (MetadataFieldWidth(field.Type!) != width ||
                call.In[2].Type is not (VT.I32 or VT.I64) ||
                call.In[2].Type.Bytes() < width ||
                MetadataFieldValue(call.In[2], field.Type!, width) is not { } value) return false;
            // All operands are existing stable snapshots or constants. In particular a
            // deferred native producer is never evaluated after a new CLR null check.
            Emit(new HAssign(field, value), call.Addr);
            if (tail) Emit(new HReturn(null), call.Addr);
            return true;
        }

        Node[] results = Projections(call).Values.Where(n => !n.Dead && IsUsed(n)).ToArray();
        // A native address calculation does not dereference a class receiver. With a
        // nullable object, bind only one immediate real read: its ldfld checks at the
        // original load, never at the earlier address helper. Address-derived stores
        // are not accepted here: their separately native write barrier needs its own proof.
        // Stack-owned value storage can safely hand its field address to later uses.
        bool readOnly = (field.Field.Attrs & FieldDef.InitOnly) != 0 &&
            !(_method.IsConstructor && ReferenceEquals(_method.DeclaringType, field.Field.DeclaringType));
        if ((!stackLocation || readOnly) &&
            (results.Length != 1 || !MetadataFieldMemoryConsumer(call, results[0], field.Type!)))
            return false;
        foreach (Node result in results) _sem[result] = new SRef(field, field.Type!);
        return true;
    }

    private SFieldInfo? MetadataFieldInfo(Node node)
    {
        if (_sem.TryGetValue(node, out Sem? known) && known is SFieldInfo direct) return direct;
        if (node.Op == Op.SlotValue && SlotSem(node) is SFieldInfo slot) return slot;
        if (!MetadataConstantOffset(node, out Node table, out long recordOffset) ||
            recordOffset < 0 || recordOffset % Arm64MetadataFieldHelperShape.FieldStride != 0 ||
            recordOffset / Arm64MetadataFieldHelperShape.FieldStride > int.MaxValue ||
            table is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null, Dead: false } ||
            !MetadataConstantOffset(table.In[0], out Node klass, out long tableOffset) ||
            tableOffset != Arm64MetadataFieldHelperShape.FieldsOffset) return null;
        if (MetadataFieldOwnerType(klass) is not { } type) return null;
        if (type.Definition is not { } owner || !MetadataFieldType(type)) return null;
        int index = (int)(recordOffset / Arm64MetadataFieldHelperShape.FieldStride);
        if (index >= owner.Fields.Length) return null;
        FieldDef field = owner.Fields[index];
        // IL2CPP's per-class field table enumerates declared fields, including
        // statics; no filtering or inherited-field offset is applied to its index.
        if (!ReferenceEquals(field.DeclaringType, owner) ||
            owner.Fields.Count(f => ReferenceEquals(f, field)) != 1) return null;
        return new SFieldInfo(field, type);
    }

    private static bool MetadataConstantOffset(Node node, out Node basis, out long offset)
    {
        basis = node; offset = 0;
        for (int depth = 0; depth < 8; depth++)
        {
            if (basis.Dead || basis.Type != VT.I64) return false;
            Node next;
            long step;
            if (basis.Op == Op.Add && basis.In.Length == 2 && basis.In[1].IsConst)
                (next, step) = (basis.In[0], IrBuilder.SImm(basis.In[1]));
            else if (basis.Op == Op.Add && basis.In.Length == 2 && basis.In[0].IsConst)
                (next, step) = (basis.In[1], IrBuilder.SImm(basis.In[0]));
            else break;
            try { offset = checked(offset + step); }
            catch (OverflowException) { return false; }
            basis = next;
            if (depth == 7) return false;
        }
        return !basis.Dead && basis.Type == VT.I64;
    }

    private bool MetadataField(SFieldInfo metadata, Node receiver, out HField field, out bool stackLocation)
    {
        field = null!; stackLocation = false;
        FieldDef definition = metadata.Field;
        TypeSig owner = MetadataSelfType(metadata.DeclaringType ?? definition.DeclaringType.Sig);
        if (definition.IsStatic || definition.IsLiteral ||
            owner.Definition is not { IsInterface: false, IsEnum: false, IsByRefLike: false } declaring ||
            !ReferenceEquals(declaring, definition.DeclaringType) ||
            (declaring.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout ||
            (declaring.Flags & 0x5000) != 0 || !declaring.Fields.Contains(definition) ||
            !MetadataFieldType(owner) || !MetadataFieldNameable(owner) ||
            !AccessorFolding.IsAccessible(definition, _method) ||
            owner is not GenericInstSig && definition.Offset < Arm64MetadataFieldHelperShape.HeaderSize)
            return false;
        TypeSig type = _m.Sigs.Substitute(definition.Type, (owner as GenericInstSig)?.Arguments ?? [], []);
        if (!MetadataFieldType(type) || !MetadataFieldNameable(type)) return false;

        HExpr? target = null;
        Sem meaning = Peek(receiver);
        if (owner.IsValueType)
        {
            // The native -16 arm takes an unboxed address, never a boxed object.
            if (meaning is SRef reference &&
                (SameMetadataFieldType(reference.Type, owner) ||
                 reference.Location is HArg { Index: -1 } && SameMetadataFieldType(MetadataSelfType(reference.Type), owner)) &&
                MetadataFieldStorage(reference.Location, owner, 0))
            {
                target = reference.Location;
                stackLocation = MetadataStackLocation(target);
            }
            else if (meaning is SFrame frame && _frameTypes.TryGetValue(frame.Offset, out TypeSig? known) &&
                     SameMetadataFieldType(known, owner) &&
                     FramePlace(frame.Offset, -1) is PLocation location &&
                     SameMetadataFieldType(location.Type, owner) &&
                     MetadataFieldStorage(location.Location, owner, 0))
            { target = location.Location; stackLocation = MetadataStackLocation(target); }
        }
        else if (meaning is SVal value && MetadataStableValue(value.Expr) &&
                 SameMetadataFieldType(MetadataDeclaredType(value.Expr), owner))
            target = value.Expr;
        else if (meaning is SNewObject fresh && SameMetadataFieldType(fresh.Type, owner))
            target = new HLocal(fresh.Variable) { Type = fresh.Type };
        if (target == null || !ProtectedFieldReceiver.Allows(definition, _method, target)) return false;
        field = new HField { Object = target, Field = definition, DeclaringType = owner, Type = type };
        return true;
    }

    private bool MetadataFieldStorage(HExpr location, TypeSig expected, int depth)
    {
        if (depth > 8 || !SameMetadataFieldType(location is HArg { Index: -1 } && location.Type != null
                ? MetadataSelfType(location.Type) : location.Type, expected)) return false;
        if (location is HLocal local)
            return SameMetadataFieldType(local.Variable.Type, expected);
        if (location is HArg argument)
            return SameMetadataFieldType(MetadataDeclaredType(argument), expected);
        if (location is HDeref { Pointer: HArg or HLocal } dereference &&
            MetadataDeclaredType(dereference.Pointer) is ByRefSig byref)
            return SameMetadataFieldType(byref.ElementType, expected);
        if (location is HField { Object: { } parent, DeclaringType: { } owner } nested &&
            nested.Field.DeclaringType.IsValueType && !nested.Field.IsStatic &&
            ReferenceEquals(owner.Definition, nested.Field.DeclaringType) &&
            MetadataFieldType(owner) &&
            SameMetadataFieldType(_m.Sigs.Substitute(nested.Field.Type,
                (owner as GenericInstSig)?.Arguments ?? [], []), expected))
            return MetadataFieldStorage(parent, owner, depth + 1);
        return false;
    }

    private static bool MetadataStackLocation(HExpr location) => location switch
    {
        HLocal => true,
        HField { Object: { } parent, Field.DeclaringType.IsValueType: true } => MetadataStackLocation(parent),
        _ => false
    };

    private TypeSig? MetadataDeclaredType(HExpr value) => value switch
    {
        HLocal local when SameMetadataFieldType(local.Type, local.Variable.Type) => local.Variable.Type,
        HArg { Index: -1 } argument when !_method.IsStatic &&
            _abi.This?.Type is { } actual && SameMetadataFieldType(argument.Type, actual) => MetadataSelfType(actual),
        HArg { Index: >= 0 } argument when argument.Index < _method.Parameters.Length &&
            _abi.Params.SingleOrDefault(p => p.Role == ParamRole.Argument && p.ArgumentIndex == argument.Index)
                is { Type: { } actual } && SameMetadataFieldType(argument.Type, actual) => actual,
        HConst constant => constant.Type,
        _ => null
    };

    // The ABI deliberately represents an open generic implicit this as its TypeDefSig.
    // In the method's own scope this denotes exactly Owner<!0,...>, not an arbitrary
    // instantiation. Do not generalize this equivalence to parameters or foreign owners.
    private TypeSig MetadataSelfType(TypeSig type)
    {
        if (type is not TypeDefSig { Definition: { GenericParameters.Length: > 0 } owner } ||
            !ReferenceEquals(owner, _method.DeclaringType)) return type;
        TypeSig[] arguments = _l.ClassArguments;
        if (arguments.Length == owner.GenericParameters.Length)
            return _m.Sigs.GenericInst(owner, arguments);
        if (arguments.Length != 0 || owner.GenericParameters.Where((p, i) =>
                p.IsMethodParameter || p.Position != i || OwnParameters?.Contains(p) != true).Any())
            return type;
        return _m.Sigs.GenericInst(owner, owner.GenericParameters.Select(p => (TypeSig)_m.Sigs.GenericParam(p)).ToArray());
    }

    private static bool MetadataStableValue(HExpr value) =>
        value is HArg or HConst || value is HLocal { Variable.AddressTaken: false };

    private HExpr? MetadataFieldValue(Node source, TypeSig expected, int width)
    {
        if (source.IsConst && source.UImm == 0 && MetadataReferenceType(expected))
            return new HConst(null, expected);
        TypeSig scalar = expected.Definition is { IsEnum: true, EnumUnderlyingType: { } e } ? e : expected;
        if (source.IsConst && scalar is PrimitiveSig p && MetadataInteger(p.Element))
            return width == 4 ? new HConst(unchecked((int)source.Imm), expected) : new HConst(source.Imm, expected);
        // A W-register argument can have an explicit extension in the integer-register
        // snapshot; only its proven 32-bit source is consumed by a four-byte store.
        if (width == 4 && source.Op is Op.ZExt or Op.SExt && source.In.Length == 1 && source.In[0].Type == VT.I32)
            source = source.In[0];
        Sem meaning = Peek(source);
        // ObjectNew keeps its allocation identity after a constructor claims it.
        // The value is still the existing local, not a deferred allocation/call.
        // Accept only an already constructed exact reference; do not introduce a
        // conversion, infer a field type, or widen the native store contract.
        if (meaning is SNewObject fresh)
        {
            if (width != 8 || !fresh.Constructed || fresh.Variable.AddressTaken ||
                !_h.Locals.Contains(fresh.Variable) || !MetadataReferenceType(expected) ||
                !SameMetadataFieldType(fresh.Type, expected) ||
                !SameMetadataFieldType(fresh.Variable.Type, expected)) return null;
            return new HLocal(fresh.Variable) { Type = expected };
        }
        if (meaning is not SVal value || !MetadataStableValue(value.Expr) ||
            MetadataDeclaredType(value.Expr) is not { } actual) return null;
        if (SameMetadataFieldType(expected, actual)) return value.Expr;
        if (MetadataReferenceType(expected) || MetadataReferenceType(actual)) return null;
        TypeSig rawExpected = expected.Definition is { IsEnum: true, EnumUnderlyingType: { } enumType } ? enumType : expected;
        TypeSig rawActual = actual.Definition is { IsEnum: true, EnumUnderlyingType: { } actualEnum } ? actualEnum : actual;
        if (rawExpected is not PrimitiveSig wanted || rawActual is not PrimitiveSig had ||
            !MetadataInteger(wanted.Element) || !MetadataInteger(had.Element) ||
            MetadataFieldWidth(rawExpected) != width || MetadataFieldWidth(rawActual) != width) return null;
        return ValueFor(source, expected); // same-width integral bits; no reference cast or boxing
    }

    private bool MetadataFieldMemoryConsumer(Node call, Node result, TypeSig type)
    {
        if (!_uses.TryGetValue(result, out List<Node>? all)) return false;
        Node[] users = all.Where(n => !n.Dead).Distinct().ToArray();
        if (users.Length != 1 || users[0] is not { Op: Op.Load, In.Length: 1, Aux: null } read ||
            !ReferenceEquals(read.In[0], result) || !ReferenceEquals(read.Block, call.Block) ||
            !_position.TryGetValue(call, out int first) || !_position.TryGetValue(read, out int last) ||
            last <= first || MetadataFieldWidth(type) is not (> 0 and var width) || read.Type.Bytes() != width)
            return false;
        for (int i = first + 1; i < last; i++)
        {
            Node between = call.Block!.Nodes[i];
            if (!between.Dead && between.Op is not (Op.Proj or Op.Const)) return false;
        }
        return true;
    }

    private static bool MetadataInteger(Il2CppTypeEnum element) => element is
        Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
        Il2CppTypeEnum.I or Il2CppTypeEnum.U;

    private static int MetadataFieldWidth(TypeSig type)
    {
        if (MetadataReferenceType(type)) return 8;
        if (type.Definition is { IsEnum: true, EnumUnderlyingType: { } underlying }) type = underlying;
        return type is PrimitiveSig p ? p.Element switch
        {
            Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 1,
            Il2CppTypeEnum.Char or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 => 2,
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 => 4,
            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.R8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U => 8,
            _ => 0
        } : 0;
    }

    private static bool MetadataReferenceType(TypeSig type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Object or Il2CppTypeEnum.String,
        TypeDefSig or GenericInstSig => !type.IsValueType,
        SzArraySig or ArraySig => true,
        // An unconstrained generic parameter is not known to occupy a reference lane.
        GenericParamSig p => (p.Parameter.Flags & GenericParam.ReferenceTypeConstraint) != 0,
        _ => false
    };

    private bool MetadataFieldType(TypeSig type, int depth = 0) => depth < 16 && (type switch
    {
        PrimitiveSig p => !p.IsVoid && p.Element != Il2CppTypeEnum.TypedByRef,
        TypeDefSig d => d.Definition.GenericParameters.Length == 0,
        GenericInstSig g => g.Arguments.Length == g.Definition.GenericParameters.Length &&
            g.Arguments.All(a => MetadataFieldType(a, depth + 1)),
        GenericParamSig p => OwnParameters?.Contains(p.Parameter) == true &&
            (_method.GenericParameters.Contains(p.Parameter) ||
             _method.DeclaringType.GenericParameters.Contains(p.Parameter)),
        SzArraySig a => MetadataFieldType(a.ElementType, depth + 1),
        ArraySig a => MetadataFieldType(a.ElementType, depth + 1),
        _ => false
    });

    private bool MetadataFieldNameable(TypeSig type) => type switch
    {
        GenericParamSig => MetadataFieldType(type),
        GenericInstSig g => PointerAggregateScalars.Nameable(g.Definition.Sig, _method.DeclaringType) &&
            g.Arguments.All(MetadataFieldNameable),
        SzArraySig a => MetadataFieldNameable(a.ElementType),
        ArraySig a => MetadataFieldNameable(a.ElementType),
        _ => PointerAggregateScalars.Nameable(type, _method.DeclaringType)
    };

    private static bool SameMetadataFieldType(TypeSig? first, TypeSig? second)
    {
        if (first == null || second == null) return false;
        if (ReferenceEquals(first, second)) return true;
        return (first, second) switch
        {
            (PrimitiveSig a, PrimitiveSig b) => a.Element == b.Element,
            (TypeDefSig a, TypeDefSig b) => ReferenceEquals(a.Definition, b.Definition),
            (GenericParamSig a, GenericParamSig b) => ReferenceEquals(a.Parameter, b.Parameter),
            (GenericInstSig a, GenericInstSig b) => ReferenceEquals(a.Definition, b.Definition) &&
                a.Arguments.Length == b.Arguments.Length &&
                a.Arguments.Zip(b.Arguments).All(p => SameMetadataFieldType(p.First, p.Second)),
            (SzArraySig a, SzArraySig b) => SameMetadataFieldType(a.ElementType, b.ElementType),
            (ByRefSig a, ByRefSig b) => SameMetadataFieldType(a.ElementType, b.ElementType),
            _ => false
        };
    }
}
