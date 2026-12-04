using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An original one-byte bool field store in the existing disjoint sibling chain.
/// The complete closed-class layout, exact native storage width and declared bool
/// ABI establish the contract. An integer annotation or arbitrary nonzero byte does not.
/// Nothing is evaluated, normalized, moved or replaced by this proof.
/// </summary>
internal static class ManagedBooleanSiblingStoreProof
{
    internal sealed record Witness(Node Store, HAssign Assignment, HExpr ValueBinding,
        HExpr Root, int Offset, Func<bool> Current);
    private sealed record Native(Node Node, Op Op, VT Type, long Imm, object? Aux,
        Node[] Inputs, Block? Block, ulong Pc, bool Dead);

    internal static Witness? Record(Node store, HAssign assignment, HExpr binding, HExpr root,
        LayoutCalculator layouts, SigFactory sigs, Function function, MethodAbi abi, MethodDef caller)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Block: { } block } ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(store) || store.Addr == 0 ||
            assignment.Address != store.Addr || assignment.Target is not HField { Object: { } receiver } target ||
            root is not (HArg or HLocal) || root is HLocal { Variable.AddressTaken: true } || root.Type is not TypeDefSig { Definition: {
                IsValueType: false, IsInterface: false, IsByRefLike: false, GenericParameters.Length: 0 } } owner ||
            !ManagedRetainedReferenceStoreBarrierProof.SameExpression(receiver, root) ||
            target.Type is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean } boolean ||
            !ReferenceEquals(sigs.Primitive(Il2CppTypeEnum.Boolean), boolean) ||
            !ReferenceEquals(target.Field.Type, boolean) || !ReferenceEquals(assignment.Value.Type, boolean) ||
            target.Field.IsStatic || target.Field.IsLiteral || target.Field.IsThreadStatic ||
            !ReferenceEquals(target.DeclaringType ?? target.Field.DeclaringType.Sig, owner) ||
            !ReferenceEquals(target.Field.DeclaringType, owner.Definition) ||
            owner.Definition.Fields.Count(f => ReferenceEquals(f, target.Field)) != 1 ||
            !ParametricReferenceFieldLayout.CompleteLayout(owner, layouts, sigs) ||
            layouts.SizeOf(boolean) is not { Known: true, Size: 1 }) return null;
        FieldSlot[] matches = layouts.Of(owner).Fields.Where(f => ReferenceEquals(f.Field, target.Field)).ToArray();
        if (matches is not [{ Size: 1, Offset: >= 16 } slot] ||
            !ReferenceEquals(slot.Type, boolean) || slot.Offset != target.Field.Offset ||
            !Source(store.In[1], assignment.Value, binding, boolean, function, abi, caller, out Node[] source)) return null;

        // Freeze all fields that establish non-overlap, including base fields and inline values.
        var checks = new List<Func<bool>>(); var definitions = new HashSet<TypeDef>();
        var metadataRoots = new List<TypeSig> { owner, boolean }; TypeSig? type = owner;
        while (type != null)
        {
            if (definitions.Count >= 16 || type.Definition is not { GenericParameters.Length: 0 } definition ||
                !definitions.Add(definition)) return null;
            TypeSig? parent = definition.BaseType; TypeSig declaredSig = definition.Sig;
            FieldDef[] fields = definition.Fields.ToArray();
            if (fields.Length > 256) return null;
            checks.Add(() => ReferenceEquals(definition.BaseType, parent) &&
                ReferenceEquals(definition.Sig, declaredSig) && definition.Fields.SequenceEqual(fields));
            metadataRoots.Add(type);
            foreach (FieldDef field in fields)
            {
                TypeSig fieldType = field.Type; int offset = field.Offset; var attrs = field.Attrs;
                TypeDef declaring = field.DeclaringType;
                checks.Add(() => ReferenceEquals(field.Type, fieldType) && field.Offset == offset &&
                    field.Attrs == attrs && ReferenceEquals(field.DeclaringType, declaring));
                metadataRoots.Add(fieldType);
            }
            type = parent;
        }
        if (ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, metadataRoots.Distinct().ToArray()) is not { } metadata)
            return null;
        Func<bool> method = ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(caller);
        MethodAbi savedAbi = new() { Params = [.. abi.Params], Known = abi.Known, Return = abi.Return,
            ReturnType = abi.ReturnType, ReturnSize = abi.ReturnSize, ReturnCount = abi.ReturnCount,
            ReturnIsDouble = abi.ReturnIsDouble, UsesFullySharedRuntime = abi.UsesFullySharedRuntime,
            UsesFullySharedReturnBuffer = abi.UsesFullySharedReturnBuffer };
        Node address = store.In[0], value = store.In[1]; ulong pc = store.Addr; int scope = block.Scope;
        HExpr managed = assignment.Value; TypeSig? bindingType = binding.Type;
        FieldDef capturedField = target.Field; TypeSig? declaringType = target.DeclaringType;
        int argumentIndex = (managed as HArg)?.Index ?? int.MinValue;
        int bindingIndex = (binding as HArg)?.Index ?? int.MinValue;
        object? constant = (managed as HConst)?.Value, boundConstant = (binding as HConst)?.Value;
        Node[] nodes = source.Prepend(store).ToArray(); Native[] shapes = nodes.Select(Capture).ToArray();
        bool Current() => ReferenceEquals(function.Regs, RegisterModel.Arm64) &&
            root is not HLocal { Variable.AddressTaken: true } && shapes.All(Unchanged) && ReferenceEquals(store.In[0], address) &&
            ReferenceEquals(store.In[1], value) && store.Addr == pc && block.Scope == scope &&
            function.Blocks.Contains(block) && block.Nodes.Count(n => ReferenceEquals(n, store)) == 1 &&
            ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, managed) &&
            assignment.Address == pc && ReferenceEquals(target.Object, receiver) &&
            ReferenceEquals(target.Field, capturedField) && ReferenceEquals(target.DeclaringType, declaringType) &&
            ManagedRetainedReferenceStoreBarrierProof.SameExpression(receiver, root) &&
            ReferenceEquals(root.Type, owner) && ReferenceEquals(target.Type, boolean) &&
            ReferenceEquals(managed.Type, boolean) && ReferenceEquals(binding.Type, bindingType) &&
            ((managed as HArg)?.Index ?? int.MinValue) == argumentIndex &&
            ((binding as HArg)?.Index ?? int.MinValue) == bindingIndex &&
            Equals((managed as HConst)?.Value, constant) && Equals((binding as HConst)?.Value, boundConstant) &&
            checks.All(c => c()) && metadata() && method() &&
            WholeAggregateCallArgumentProof.SameAbi(abi, savedAbi) &&
            ParametricReferenceFieldLayout.CompleteLayout(owner, layouts, sigs) &&
            Source(value, managed, binding, boolean, function, abi, caller, out Node[] now) && now.SequenceEqual(source);
        return Current() ? new(store, assignment, binding, root, slot.Offset, Current) : null;
    }

    private static bool Source(Node value, HExpr managed, HExpr binding, TypeSig boolean,
        Function function, MethodAbi abi, MethodDef caller, out Node[] nodes)
    {
        nodes = [];
        if (value.Dead || value.Type != VT.I8 || value.Aux != null) return false;
        if (managed is HConst { Value: bool literal } && binding is HConst bound)
        {
            long expected = literal ? 1 : 0;
            bool same = bound.Value switch { bool b => b == literal, byte b => b == expected,
                sbyte b => b == expected, short b => b == expected, ushort b => b == expected,
                int b => b == expected, uint b => b == expected, long b => b == expected,
                ulong b => b == (ulong)expected, _ => false };
            if (!same || value is not { Op: Op.Const, In.Length: 0 } || value.Imm != expected) return false;
            nodes = [value]; return true;
        }
        if (managed is not HArg { Index: >= 0 } argument || binding is not HArg input || input.Index != argument.Index ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            argument.Index >= caller.Parameters.Length || caller.Parameters[argument.Index] is not { } declared ||
            declared.Position != argument.Index || !ReferenceEquals(declared.Type, boolean)) return false;
        AbiParam[] choices = abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == argument.Index).ToArray();
        if (choices is not [{ Pass: PassKind.Integer, Count: 1, Size: 1, IsDouble: false,
                Position: >= 0 and < 8 } parameter] || !ReferenceEquals(parameter.Type, boolean)) return false;
        var path = new List<Node>();
        // IL2CPP can retain an explicit one-bit normalization on the original
        // byte store. Admit only that exact operation on this declared bool ABI
        // input; neither an arbitrary integer nor a different mask qualifies.
        // The native And/Trunc and the original managed assignment stay in place.
        if (value.Op == Op.And && value.In.Length == 2)
        {
            Node? mask = null, operand = null;
            foreach (int position in new[] { 0, 1 })
                if (value.In[position] is { Op: Op.Const, Type: VT.I8, Dead: false,
                        Aux: null, In.Length: 0, Imm: 1 } candidate)
                { mask = candidate; operand = value.In[1 - position]; break; }
            if (mask == null || operand == null) return false;
            path.Add(value); path.Add(mask); value = operand;
        }
        if (value is not { Op: Op.Trunc, Type: VT.I8, Dead: false, Aux: null, In.Length: 1 }) return false;
        path.Add(value); Node source = value.In[0];
        if (source is { Op: Op.Trunc, Type: VT.I32, Dead: false, Aux: null, In.Length: 1 })
        { path.Add(source); source = source.In[0]; }
        int register = function.Regs.IntArgs[function.Regs.IntRegisterOf(parameter.Position)];
        if (source is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } || source.Imm != register ||
            !function.Params.TryGetValue(register, out Node? actual) || !ReferenceEquals(actual, source)) return false;
        path.Add(source); nodes = path.ToArray(); return true;
    }

    private static Native Capture(Node n) => new(n, n.Op, n.Type, n.Imm, n.Aux, [.. n.In], n.Block, n.Addr, n.Dead);
    private static bool Unchanged(Native p) => p.Node.Op == p.Op && p.Node.Type == p.Type && p.Node.Imm == p.Imm &&
        ReferenceEquals(p.Node.Aux, p.Aux) && p.Node.In.SequenceEqual(p.Inputs) &&
        ReferenceEquals(p.Node.Block, p.Block) && p.Node.Addr == p.Pc && p.Node.Dead == p.Dead;
}
