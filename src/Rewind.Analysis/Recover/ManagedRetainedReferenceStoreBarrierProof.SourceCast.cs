using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// A separate source-only witness. General Shape, target receivers and frame-local
// source acceptance do not gain permission to treat arbitrary casts as stable.
internal static partial class ManagedRetainedReferenceStoreBarrierProof
{
    internal sealed record CastNative(Node Node, Op Op, VT Type, long Immediate, object? Aux,
        Node[] Inputs, Block? Block, ulong Pc);
    internal sealed record CastSourceRead(HField Field, FieldDef Definition, TypeSig Type, TypeSig? Annotation,
        HTypeExpr Cast, TypeSig CastType, TypeSig CastAnnotation, HLocal Operand, HVar Variable,
        TypeSig OperandType, TypeSig VariableType,
        Node Store, Node Load, Node NativeBase, long Offset, CastNative[] Native,
        Func<Node, HExpr?> Semantic, Func<bool> MetadataUnchanged, Func<bool> BaseUnchanged);

    private static CastSourceRead? CaptureCastSource(Node store, HExpr source, LayoutCalculator layouts,
        SigFactory sigs, Func<Node, HExpr?>? semantic)
    {
        if (semantic == null || store.In.Length != 2 ||
            source is not HField { Object: HTypeExpr { Op: HTypeOp.CastClass,
                Operand: HLocal operand } cast, Type: { } type } field ||
            !ReferenceType(type) || !OrdinaryClass(cast.Target) || !Same(cast.Type, cast.Target) ||
            operand.Type is not { } operandType || !OrdinaryClass(operandType) ||
            operand.Variable.AddressTaken || !Same(operand.Variable.Type, operandType) ||
            !Field(field, layouts, sigs, out FieldSlot slot) || slot.Size != 8 ||
            store.In[1] is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null,
                Addr: > 0, In.Length: 1, Block: { } block } load || !ReferenceEquals(store.Block, block))
            return null;
        var nodes = new HashSet<Node> { load };
        if (!CastReadAddress(load.In[0], nodes, out Node nativeBase, out long offset) || offset != slot.Offset ||
            semantic(nativeBase) is not { } binding || !SameExpression(operand, binding)) return null;
        Func<bool>? metadata = CaptureCastMetadata([cast.Target, operandType]);
        Func<bool>? baseUnchanged = CaptureCastNativeBase(nativeBase, load, nodes);
        if (metadata == null || baseUnchanged == null) return null;
        var witness = new CastSourceRead(field, field.Field, type, field.DeclaringType, cast, cast.Target, cast.Type!,
            operand, operand.Variable, operandType, operand.Variable.Type, store, load, nativeBase, offset,
            nodes.Select(n => new CastNative(n, n.Op, n.Type, n.Imm, n.Aux, n.In.ToArray(), n.Block, n.Addr)).ToArray(),
            semantic, metadata, baseUnchanged);
        return ValidCastSource(witness, store, source, layouts, sigs) ? witness : null;
    }

    private static bool ValidCastSource(CastSourceRead p, Node store, HExpr source,
        LayoutCalculator layouts, SigFactory sigs)
    {
        if (!p.MetadataUnchanged() || !p.BaseUnchanged() || !ReferenceEquals(store, p.Store) || !ReferenceEquals(source, p.Field) ||
            !ReferenceEquals(p.Field.Field, p.Definition) || !ReferenceEquals(p.Field.Type, p.Type) ||
            !ReferenceEquals(p.Field.DeclaringType, p.Annotation) || !ReferenceEquals(p.Field.Object, p.Cast) ||
            p.Cast.Op != HTypeOp.CastClass || !ReferenceEquals(p.Cast.Target, p.CastType) ||
            !ReferenceEquals(p.Cast.Type, p.CastAnnotation) || !Same(p.Cast.Type, p.CastType) ||
            !ReferenceEquals(p.Cast.Operand, p.Operand) ||
            !OrdinaryClass(p.CastType) || !OrdinaryClass(p.OperandType) ||
            !ReferenceEquals(p.Operand.Variable, p.Variable) || p.Variable.AddressTaken ||
            !ReferenceEquals(p.Operand.Type, p.OperandType) || !ReferenceEquals(p.Variable.Type, p.VariableType) ||
            !Same(p.Variable.Type, p.OperandType) ||
            p.Semantic(p.NativeBase) is not { } binding || !SameExpression(p.Operand, binding) ||
            !Field(p.Field, layouts, sigs, out FieldSlot field) || field.Size != 8 || field.Offset != p.Offset ||
            store.In.Length != 2 || !ReferenceEquals(store.In[1], p.Load) ||
            p.Load.Block is not { } block || !ReferenceEquals(store.Block, block) ||
            !p.Native.All(n => !n.Node.Dead && n.Node.Op == n.Op && n.Node.Type == n.Type &&
                n.Node.Imm == n.Immediate && ReferenceEquals(n.Node.Aux, n.Aux) &&
                ReferenceEquals(n.Node.Block, n.Block) && n.Node.Addr == n.Pc && n.Node.In.SequenceEqual(n.Inputs)))
            return false;
        int loaded = block.Nodes.IndexOf(p.Load), stored = block.Nodes.IndexOf(store);
        if (loaded < 0 || stored <= loaded) return false;
        for (int i = loaded + 1; i < stored; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool OrdinaryClass(TypeSig type) => type is TypeDefSig
    {
        Definition: { IsValueType: false, IsEnum: false, IsInterface: false, GenericParameters.Length: 0 }
    };

    private static bool CastReadAddress(Node node, HashSet<Node> nodes, out Node root, out long offset)
    {
        root = node; offset = 0;
        for (int depth = 0; depth < 12; depth++)
        {
            if (root.Dead || root.Type != VT.I64 || root.Aux != null) return false;
            nodes.Add(root);
            if (root.Op is not (Op.Add or Op.Sub))
                return root.Op is Op.Param or Op.Proj;
            if (root.In.Length != 2 ||
                root.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } constant) return false;
            nodes.Add(constant);
            try { offset = root.Op == Op.Add ? checked(offset + constant.Imm) : checked(offset - constant.Imm); }
            catch (OverflowException) { return false; }
            root = root.In[0];
        }
        return false;
    }

    private static Func<bool>? CaptureCastNativeBase(Node root, Node load, HashSet<Node> nodes)
    {
        if (root.Op == Op.Param) return root.In.Length == 0 ? () => root.In.Length == 0 : null;
        if (root is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } ||
            root.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0 } producer ||
            producer.Aux is not CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } info ||
            !ReferenceEquals(producer.Block, load.Block) || !ReferenceEquals(root.Block, load.Block)) return null;
        nodes.Add(producer);
        ulong target = info.Target; var slots = info.Slots.ToArray();
        return () =>
        {
            if (producer.Aux != info || info.Target != target || info.Indirect ||
                info.Intrinsic != null || info.NoReturn || !info.Slots.SequenceEqual(slots) ||
                producer.Block is not { } block || !ReferenceEquals(block, load.Block)) return false;
            int called = block.Nodes.IndexOf(producer);
            return called >= 0 && block.Nodes.IndexOf(load) > called;
        };
    }

    private static Func<bool>? CaptureCastMetadata(TypeSig[] roots)
    {
        var checks = new List<Func<bool>>();
        var definitions = new HashSet<TypeDef>(); var bodies = new HashSet<TypeDef>();
        var signatures = new HashSet<(TypeSig, TypeDef)>();
        bool Header(TypeDef d)
        {
            if (definitions.Count >= 128 || checks.Count >= 1024) return false;
            if (!definitions.Add(d)) return true;
            uint flags = d.Flags; var sizes = d.Sizes; int packing = d.PackingSize;
            bool value = d.IsValueType, enumeration = d.IsEnum, byref = d.IsByRefLike,
                defaultPack = d.PackingSizeIsDefault, defaultSize = d.ClassSizeIsDefault;
            TypeSig? parent = d.BaseType, underlying = d.EnumUnderlyingType;
            GenericParam[] parameters = d.GenericParameters.ToArray();
            checks.Add(() => d.Flags == flags && d.Sizes.Equals(sizes) && d.PackingSize == packing &&
                d.IsValueType == value && d.IsEnum == enumeration && d.IsByRefLike == byref &&
                d.PackingSizeIsDefault == defaultPack && d.ClassSizeIsDefault == defaultSize &&
                ReferenceEquals(d.BaseType, parent) && ReferenceEquals(d.EnumUnderlyingType, underlying) &&
                d.GenericParameters.SequenceEqual(parameters));
            foreach (GenericParam parameter in parameters)
            {
                int index = parameter.Index, position = parameter.Position; var attrs = parameter.Flags;
                TypeDef? owner = parameter.OwnerType; MethodDef? method = parameter.OwnerMethod;
                bool isMethod = parameter.IsMethodParameter;
                checks.Add(() => parameter.Index == index && parameter.Position == position && parameter.Flags == attrs &&
                    ReferenceEquals(parameter.OwnerType, owner) && ReferenceEquals(parameter.OwnerMethod, method) &&
                    parameter.IsMethodParameter == isMethod);
            }
            return true;
        }
        bool Signature(TypeSig type, TypeDef owner, int depth)
        {
            if (depth >= 16 || signatures.Count >= 128 || checks.Count >= 1024) return false;
            if (!signatures.Add((type, owner))) return true;
            if (type is GenericParamSig variable)
            {
                GenericParam parameter = variable.Parameter;
                if (parameter.IsMethodParameter || parameter.OwnerMethod != null ||
                    !ReferenceEquals(parameter.OwnerType, owner) || parameter.Position < 0 ||
                    parameter.Position >= owner.GenericParameters.Length ||
                    !ReferenceEquals(owner.GenericParameters[parameter.Position], parameter)) return false;
                int position = parameter.Position, index = parameter.Index; var flags = parameter.Flags;
                checks.Add(() => parameter.Position == position && parameter.Index == index && parameter.Flags == flags &&
                    !parameter.IsMethodParameter && parameter.OwnerMethod == null && ReferenceEquals(parameter.OwnerType, owner) &&
                    position < owner.GenericParameters.Length && ReferenceEquals(owner.GenericParameters[position], parameter));
                return true;
            }
            if (type is GenericInstSig generic)
            {
                TypeSig[] args = generic.Arguments.ToArray(); checks.Add(() => generic.Arguments.SequenceEqual(args));
                foreach (TypeSig argument in args) if (!Signature(argument, owner, depth + 1)) return false;
            }
            else if (type.ElementType is { } element)
            {
                checks.Add(() => ReferenceEquals(type.ElementType, element));
                if (!Signature(element, owner, depth + 1)) return false;
            }
            if (type.Definition is not { } definition || !Header(definition)) return type.Definition == null;
            return !definition.IsValueType || Body(definition, depth + 1);
        }
        bool Body(TypeDef definition, int depth)
        {
            if (depth >= 16 || checks.Count >= 1024 || !Header(definition)) return false;
            if (!bodies.Add(definition)) return true;
            FieldDef[] fields = definition.Fields.ToArray();
            checks.Add(() => definition.Fields.SequenceEqual(fields));
            foreach (FieldDef field in fields)
            {
                if (checks.Count >= 1024 || !ReferenceEquals(field.DeclaringType, definition)) return false;
                TypeSig type = field.Type; int offset = field.Offset; var attrs = field.Attrs;
                checks.Add(() => ReferenceEquals(field.Type, type) && field.Offset == offset && field.Attrs == attrs &&
                    ReferenceEquals(field.DeclaringType, definition));
                if (!Signature(type, definition, depth + 1)) return false;
            }
            return true;
        }
        foreach (TypeSig root in roots)
        {
            TypeSig? current = root; var chain = new HashSet<TypeDef>();
            for (int depth = 0; current != null; depth++)
            {
                // The loader may represent the terminal System.Object ancestor as a
                // definition-bound primitive. Cast target/operand still require TypeDefSig.
                bool objectAncestor = depth > 0 && current is PrimitiveSig
                {
                    Element: Il2CppTypeEnum.Object,
                    Definition: { BaseType: null, IsValueType: false, IsEnum: false,
                        IsInterface: false, GenericParameters.Length: 0 }
                };
                if (depth >= 16 || !(OrdinaryClass(current) || objectAncestor) ||
                    !chain.Add(current.Definition!) || !Body(current.Definition!, 0)) return null;
                current = current.Definition!.BaseType;
            }
        }
        return () => checks.All(check => check());
    }
}
