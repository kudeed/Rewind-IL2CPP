using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>An original scalar argument read that must stay at its native position in the retained start block.</summary>
internal sealed class TypedInterfaceFrameArgument(Node load, IReadOnlySet<Node> addressNodes, Func<bool> stillBound)
{
    internal Node Load { get; } = load;
    internal IReadOnlySet<Node> AddressNodes { get; } = addressNodes;
    internal bool Unchanged() => stillBound();
}

public sealed partial class HirBuilder
{
    private sealed record InterfaceFrameField(HField Expression, HExpr Object, FieldDef Field,
        TypeSig? DeclaringType, TypeSig Type, TypeSig OwnerType, TypeSig DefinitionType,
        int DefinitionOffset, uint Attributes, uint OwnerFlags, int Offset, int Size, int OwnerSize);

    private sealed record InterfaceFramePath(HLocal Root, HVar Variable, TypeSig Type,
        int Start, int Offset, int Size, InterfaceFrameField[] Fields);

    private List<TypedInterfaceFrameArgument> CaptureTypedInterfaceFrameArguments(Node call,
        RetainedInterfaceSearchProof.Match search, MethodAbi abi)
    {
        var result = new List<TypedInterfaceFrameArgument>();
        foreach (AbiParam parameter in abi.Params.Where(p => p.Role == ParamRole.Argument))
        {
            if (parameter.Type is not PrimitiveSig scalar || scalar.Element is not
                (Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                 Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                 Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U) ||
                RetainedInterfaceSearchProof.Argument(call, parameter.Position) is not { } argument) continue;
            Node value = argument;
            var seen = new HashSet<Node>();
            while (value is { Op: Op.ZExt or Op.SExt or Op.Trunc, Aux: null, In.Length: 1 } &&
                   value.Type.IsInt() && value.In[0].Type.IsInt() && seen.Count < 12 && seen.Add(value))
                value = value.In[0];
            if (result.Any(p => ReferenceEquals(p.Load, value))) continue;
            if (CaptureTypedInterfaceFrameArgument(value, scalar, search) is { } captured) result.Add(captured);
        }
        return result;
    }

    private TypedInterfaceFrameArgument? CaptureTypedInterfaceFrameArgument(Node load, PrimitiveSig scalar,
        RetainedInterfaceSearchProof.Match search)
    {
        if (load is not { Op: Op.Load, Aux: null, Dead: false, In.Length: 1, Block: { } block } ||
            !load.Type.IsInt() || load.Type.Bytes() is not (1 or 2 or 4 or 8) ||
            !ReferenceEquals(block, search.Start) || block.Nodes.IndexOf(load) <= block.Nodes.IndexOf(search.Klass) ||
            scalar.SizeOf(_ptr) != load.Type.Bytes() || !_materialize.Contains(load) ||
            !_sem.TryGetValue(load, out Sem? meaning) || meaning is not SVal { Expr: HLocal snapshot } ||
            !ReferenceEquals(snapshot.Type, scalar) || !ReferenceEquals(snapshot.Variable.Type, scalar) ||
            snapshot.Variable.AddressTaken || _lookedAt.ContainsKey(load) ||
            !_fieldTemps.TryGetValue(snapshot.Variable, out HField? originalRead) ||
            !_hblock.TryGetValue(block, out HBlock? emitted)) return null;
        HAssign[] writes = _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, snapshot.Variable)).ToArray();
        if (writes.Length != 1 || !ReferenceEquals(writes[0].Value, originalRead) ||
            !emitted.Statements.Contains(writes[0]) || writes[0].Address != load.Addr ||
            !ReferenceEquals(writes[0].Value.Type, scalar) || !ReferenceEquals(writes[0].Target.Type, scalar) ||
            InterfaceFrameArgumentPath(writes[0].Value, load.Type.Bytes()) is not { } path ||
            !TryInterfaceFrameAddress(load.In[0], out int offset, out HashSet<Node> addressNodes) ||
            (long)path.Start + path.Offset != offset || offset >= 0 || (long)offset + load.Type.Bytes() > 0)
            return null;
        HAssign write = writes[0]; HExpr source = write.Value;
        Func<bool>? metadataUnchanged = CaptureInterfaceFrameLayoutMetadata(path.Type);
        if (metadataUnchanged == null) return null;
        bool StillBound()
        {
            if (!metadataUnchanged() || !_materialize.Contains(load) || _lookedAt.ContainsKey(load) ||
                !_fieldTemps.TryGetValue(snapshot.Variable, out HField? capturedRead) || !ReferenceEquals(capturedRead, originalRead) ||
                !_sem.TryGetValue(load, out Sem? current) ||
                current is not SVal { Expr: HLocal held } || !ReferenceEquals(held.Variable, snapshot.Variable) ||
                !ReferenceEquals(held.Type, scalar) || !ReferenceEquals(snapshot.Variable.Type, scalar) ||
                snapshot.Variable.AddressTaken || !ReferenceEquals(write.Value, source) ||
                !ReferenceEquals(write.Value.Type, scalar) || !ReferenceEquals(write.Target.Type, scalar) ||
                write.Target is not HLocal target || !ReferenceEquals(target.Variable, snapshot.Variable) ||
                write.Address != load.Addr || !emitted.Statements.Contains(write) ||
                InterfaceFrameArgumentPath(source, load.Type.Bytes()) is not { } fresh ||
                !ReferenceEquals(fresh.Root, path.Root) || !ReferenceEquals(fresh.Variable, path.Variable) ||
                !ReferenceEquals(fresh.Type, path.Type) || fresh.Start != path.Start ||
                fresh.Offset != path.Offset || fresh.Size != path.Size || !fresh.Fields.SequenceEqual(path.Fields)) return false;
            int count = 0; bool escaped = false;
            foreach (HStmt statement in _hblock.Values.SelectMany(b => b.Statements))
            {
                if (statement is HAssign { Target: HLocal local } && ReferenceEquals(local.Variable, snapshot.Variable)) count++;
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HAddressOf { Target: HLocal local } && ReferenceEquals(local.Variable, snapshot.Variable)) escaped = true;
                    // FinallyFolding.Visit visits the creation, not a cached delegate's cache receiver.
                    if (expression is HCachedDelegate cached && (!cached.Cache.Field.IsStatic || cached.Cache.Object != null)) escaped = true;
                });
            }
            return count == 1 && !escaped;
        }
        return new(load, addressNodes, StillBound);
    }

    private InterfaceFramePath? InterfaceFrameArgumentPath(HExpr expression, int size)
    {
        // A scalar field chain rooted in an actual typed private frame local cannot throw or
        // invoke user code. No object/array dereference, getter, volatile modifier or type annotation
        // without a frame binding is accepted. The load itself is kept, not recomputed after lookup.
        var fields = new List<InterfaceFrameField>();
        HExpr current = expression; int offset = 0;
        for (int depth = 0; depth < 12 && current is HField { Object: { } owner } field; depth++)
        {
            if (field.Type == null || owner.Type is not { } ownerType ||
                ownerType is PrimitiveSig || ownerType.Definition is not { IsValueType: true, IsEnum: false } definition ||
                (definition.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout ||
                field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
                field.Field.Index < 0 || field.Field.Index >= _m.Fields.Length ||
                !ReferenceEquals(_m.Fields[field.Field.Index], field.Field) ||
                definition.Fields.Count(f => ReferenceEquals(f, field.Field)) != 1 ||
                field.DeclaringType != null && !ReferenceEquals(field.DeclaringType, ownerType) ||
                !ClosedInterfaceDispatchContract.InflateMember(_m, definition, ownerType,
                    field.Field.Type, false, out TypeSig actual) || !ReferenceEquals(actual, field.Type)) return null;
            TypeLayout layout = _p.Layouts.Of(ownerType);
            FieldSlot[] slots = layout.Fields.Where(f => ReferenceEquals(f.Field, field.Field)).ToArray();
            if (!layout.Known || slots.Length != 1 || !ReferenceEquals(slots[0].Type, actual) ||
                slots[0].Offset < 0 || slots[0].Size <= 0 ||
                (long)slots[0].Offset + slots[0].Size > layout.Size ||
                offset < 0 || (long)offset + size > slots[0].Size) return null;
            foreach (FieldSlot other in layout.Fields)
                if (!ReferenceEquals(other.Field, field.Field) && other.Offset < slots[0].Offset + slots[0].Size &&
                    slots[0].Offset < (long)other.Offset + other.Size) return null;
            fields.Add(new(field, owner, field.Field, field.DeclaringType, field.Type, ownerType,
                field.Field.Type, field.Field.Offset, field.Field.Attrs, definition.Flags,
                slots[0].Offset, slots[0].Size, layout.Size));
            offset += slots[0].Offset;
            current = owner;
        }
        if (fields.Count == 0 || current is not HLocal root || root.Type is not { } type ||
            !ReferenceEquals(type, root.Variable.Type) || type is PrimitiveSig ||
            type.Definition is not { IsValueType: true, IsEnum: false } || !_h.Locals.Contains(root.Variable)) return null;
        var owners = _frameVars.Where(p => ReferenceEquals(p.Value, root.Variable)).ToArray();
        if (owners.Length != 1 || owners[0].Key.Offset >= 0 || owners[0].Key.TypeKey != type.Key ||
            !_frameTypes.TryGetValue(owners[0].Key.Offset, out TypeSig? framed) || !ReferenceEquals(framed, type)) return null;
        TypeLayout rootLayout = _p.Layouts.Of(type);
        if (!rootLayout.Known || rootLayout.Size <= 0 || offset < 0 || (long)offset + size > rootLayout.Size ||
            (long)owners[0].Key.Offset + rootLayout.Size > 0) return null;
        return new(root, root.Variable, type, owners[0].Key.Offset, offset, rootLayout.Size, fields.ToArray());
    }

    private Func<bool>? CaptureInterfaceFrameLayoutMetadata(TypeSig root)
    {
        // LayoutCalculator caches results. Freeze the relevant raw metadata as well, including
        // sibling fields and nested value types, so changing metadata cannot reuse an old layout.
        var checks = new List<Func<bool>>();
        var signatures = new HashSet<TypeSig>(); var definitions = new HashSet<TypeDef>();
        var variables = new HashSet<GenericParam>();
        void Variable(GenericParam p)
        {
            if (!variables.Add(p)) return;
            int index = p.Index, position = p.Position; var flags = p.Flags;
            TypeDef? owner = p.OwnerType; MethodDef? method = p.OwnerMethod; bool methodParameter = p.IsMethodParameter;
            checks.Add(() => p.Index == index && p.Position == position && p.Flags == flags &&
                ReferenceEquals(p.OwnerType, owner) && ReferenceEquals(p.OwnerMethod, method) && p.IsMethodParameter == methodParameter);
        }
        bool Visit(TypeSig signature, int depth)
        {
            if (depth > 24 || signatures.Count >= 128 || checks.Count >= 1024) return false;
            if (!signatures.Add(signature)) return true;
            string key = signature.Key; checks.Add(() => signature.Key == key);
            if (signature is GenericInstSig generic)
            {
                TypeSig[] arguments = generic.Arguments.ToArray();
                checks.Add(() => generic.Arguments.SequenceEqual(arguments));
                foreach (TypeSig argument in arguments) if (!Visit(argument, depth + 1)) return false;
            }
            else if (signature is GenericParamSig genericParameter) Variable(genericParameter.Parameter);
            else if (signature.ElementType is { } element && !Visit(element, depth + 1)) return false;
            if (signature.Definition is not { } definition || !definitions.Add(definition)) return true;
            int definitionIndex = definition.Index;
            if (definitionIndex < 0 || definitionIndex >= _m.Types.Length || !ReferenceEquals(_m.Types[definitionIndex], definition)) return false;
            uint flags = definition.Flags; bool value = definition.IsValueType, enumeration = definition.IsEnum,
                byRef = definition.IsByRefLike, defaultPacking = definition.PackingSizeIsDefault, defaultSize = definition.ClassSizeIsDefault;
            int packing = definition.PackingSize; var sizes = definition.Sizes;
            TypeSig? baseType = definition.BaseType, underlying = definition.EnumUnderlyingType;
            checks.Add(() => definition.Index == definitionIndex && definitionIndex < _m.Types.Length &&
                ReferenceEquals(_m.Types[definitionIndex], definition) && definition.Flags == flags &&
                definition.IsValueType == value && definition.IsEnum == enumeration && definition.IsByRefLike == byRef &&
                definition.PackingSize == packing && definition.PackingSizeIsDefault == defaultPacking &&
                definition.ClassSizeIsDefault == defaultSize && definition.Sizes.Equals(sizes) &&
                ReferenceEquals(definition.BaseType, baseType) && ReferenceEquals(definition.EnumUnderlyingType, underlying));
            if (!value) return true; // A reference occupies one pointer regardless of its object fields.
            GenericParam[] parameters = definition.GenericParameters.ToArray();
            FieldDef[] fields = definition.Fields.ToArray();
            checks.Add(() => definition.GenericParameters.SequenceEqual(parameters) && definition.Fields.SequenceEqual(fields));
            foreach (GenericParam ownedParameter in parameters) Variable(ownedParameter);
            foreach (FieldDef field in fields)
            {
                if (checks.Count >= 1024) return false;
                int index = field.Index, offset = field.Offset; var attributes = field.Attrs;
                TypeSig type = field.Type; TypeDef owner = field.DeclaringType;
                if (index < 0 || index >= _m.Fields.Length || !ReferenceEquals(_m.Fields[index], field)) return false;
                checks.Add(() => field.Index == index && index < _m.Fields.Length && ReferenceEquals(_m.Fields[index], field) &&
                    field.Offset == offset && field.Attrs == attributes && ReferenceEquals(field.Type, type) &&
                    ReferenceEquals(field.DeclaringType, owner));
                if (!Visit(type, depth + 1)) return false;
            }
            return true;
        }
        return Visit(root, 0) ? () => checks.All(check => check()) : null;
    }

    private bool TryInterfaceFrameAddress(Node address, out int offset, out HashSet<Node> nodes)
    {
        offset = 0; nodes = [];
        if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return false;
        var captured = nodes; var active = new HashSet<Node>();
        long? Visit(Node node, int depth)
        {
            if (depth > 12 || node.Dead || node.Type != VT.I64 || node.Aux != null || !active.Add(node)) return null;
            captured.Add(node);
            try
            {
                if (ReferenceEquals(node, sp)) return 0;
                if (node.In.Length != 2 || node.Op is not (Op.Add or Op.Sub)) return null;
                for (int side = 0; side < (node.Op == Op.Sub ? 1 : 2); side++)
                    if (node.In[1 - side] is { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null } constant &&
                        Visit(node.In[side], depth + 1) is long before)
                    {
                        captured.Add(constant);
                        try { return node.Op == Op.Sub ? checked(before - constant.Imm) : checked(before + constant.Imm); }
                        catch (OverflowException) { return null; }
                    }
                return null;
            }
            finally { active.Remove(node); }
        }
        if (Visit(address, 0) is not long found || found is < int.MinValue or > int.MaxValue) return false;
        offset = (int)found; return true;
    }
}
