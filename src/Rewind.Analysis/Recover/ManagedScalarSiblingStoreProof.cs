using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// One retained non-reference field write between a reference write and its mark.
/// A closed owner and every inline field are checked independently of generic layout
/// assumptions. The source is an exact integer/enum argument or one single-precision
/// ABI lane of an argument/HFA. No floating-point conversion or field evaluation is moved.
/// </summary>
internal static class ManagedScalarSiblingStoreProof
{
    internal sealed record Link(HField Expression, HExpr Receiver, TypeSig Owner, FieldDef Field,
        TypeSig Type, TypeSig? Annotation, int Offset, int Size);
    internal sealed record Native(Node Node, Op Operation, VT Type, long Immediate,
        object? Auxiliary, Node[] Inputs, Block? Block, ulong Address);
    internal sealed record Source(HArg Root, TypeSig Type, int Index, ParamDef Declared,
        AbiParam Parameter, Link[] Path, int Offset, Node[] Nodes);
    internal sealed record Witness(Node Store, HAssign Assignment, HExpr ValueBinding, HExpr Root,
        HField Target, HExpr Value, int Offset, int Width, Link[] TargetPath, Source Argument,
        Native[] NativeShapes, LayoutCalculator Layouts, SigFactory Sigs, Function Function,
        MethodAbi Abi, MethodDef Method);

    internal static Witness? Record(Node store, HAssign assignment, HExpr valueBinding, HExpr root,
        LayoutCalculator layouts, SigFactory sigs, Function function, MethodAbi abi, MethodDef method)
    {
        if (store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } ||
            assignment.Target is not HField target || root is not (HArg or HLocal) ||
            root.Type is not TypeDefSig { Definition: { IsValueType: false, GenericParameters.Length: 0 } } ||
            !Path(target, root, layouts, sigs, out Link[]? path, out int offset) ||
            Size(target.Type) is not (4 or 8) || !Same(target.Type, assignment.Value.Type) ||
            !ManagedRetainedReferenceStoreBarrierProof.SameExpression(assignment.Value, valueBinding) ||
            !Argument(store.In[1], assignment.Value, layouts, sigs, function, abi, method, out Source? source))
            return null;
        return new(store, assignment, valueBinding, root, target, assignment.Value, offset, Size(target.Type),
            path!, source!, source!.Nodes.Select(Capture).ToArray(), layouts, sigs, function, abi, method);
    }

    internal static bool Valid(Witness p)
    {
        if (!ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Value) ||
            p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } ||
            !Same(p.Target.Type, p.Value.Type) || Size(p.Target.Type) != p.Width ||
            !ManagedRetainedReferenceStoreBarrierProof.SameExpression(p.Value, p.ValueBinding) ||
            !Path(p.Target, p.Root, p.Layouts, p.Sigs, out Link[]? path, out int offset) ||
            offset != p.Offset || !p.TargetPath.SequenceEqual(path!) ||
            !Argument(p.Store.In[1], p.Value, p.Layouts, p.Sigs, p.Function, p.Abi, p.Method, out Source? source) ||
            (p.Argument with { Path = null!, Nodes = null! }) != (source! with { Path = null!, Nodes = null! }) ||
            !p.Argument.Path.SequenceEqual(source!.Path) || !p.Argument.Nodes.SequenceEqual(source!.Nodes)) return false;
        return p.NativeShapes.All(Unchanged);
    }

    private static bool Argument(Node value, HExpr expression, LayoutCalculator layouts, SigFactory sigs,
        Function function, MethodAbi abi, MethodDef method, out Source? source)
    {
        source = null;
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || !abi.Known ||
            abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer) return false;
        HExpr root = expression;
        for (int depth = 0; depth < 12 && root is HField { Object: { } receiver }; depth++) root = receiver;
        if (root is not HArg { Index: >= 0, Type: { } type } argument ||
            argument.Index >= method.Parameters.Length || method.Parameters[argument.Index] is not { } declared ||
            declared.Position != argument.Index || !Same(declared.Type, type)) return false;
        AbiParam[] choices = abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == argument.Index).ToArray();
        if (choices.Length != 1 || !Same(choices[0].Type, type)) return false;
        AbiParam parameter = choices[0];
        RegisterModel regs = function.Regs;
        if (regs.IsStackPosition(parameter.Position)) return false;
        Link[] path = [];
        int offset = 0, width = Size(expression.Type);
        if (width is not (4 or 8)) return false;
        if (!ReferenceEquals(root, expression) &&
            !Path(expression, root, layouts, sigs, out path, out offset)) return false;
        int register;
        Node[] nodes;
        if (expression.Type is PrimitiveSig { Element: Il2CppTypeEnum.R4 })
        {
            int v = regs.FloatRegisterOf(parameter.Position);
            if (v < 0 || v >= 8 || parameter.IsDouble) return false;
            if (path.Length == 0)
            {
                if (parameter is not { Pass: PassKind.Float, Count: 1, Size: 4 }) return false;
            }
            else
            {
                if (parameter.Pass != PassKind.FloatAggregate || parameter.Count is < 1 or > 4 ||
                    parameter.Size != parameter.Count * 4 || v + parameter.Count > 8 ||
                    type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false, GenericParameters.Length: 0 } } ||
                    !ParametricReferenceFieldLayout.CompleteLayout(type, layouts, sigs) ||
                    layouts.Of(type).Size != parameter.Size) return false;
                var leaves = new List<int>();
                if (!FloatLeaves(type, 0, layouts, leaves, 0) || leaves.Count != parameter.Count ||
                    !leaves.Order().SequenceEqual(Enumerable.Range(0, parameter.Count).Select(i => i * 4)) ||
                    offset % 4 != 0 || !leaves.Contains(offset)) return false;
            }
            register = regs.FloatLane(v + offset / 4, 0);
            if (!Parameter(value, register, VT.I32, function)) return false;
            nodes = [value];
        }
        else
        {
            // HFA integer reinterpretation, packed struct slices and arithmetic are not a scalar argument.
            int r = regs.IntRegisterOf(parameter.Position);
            if (path.Length != 0 || parameter.Pass != PassKind.Integer || parameter.Count != 1 ||
                parameter.IsDouble || parameter.Size != width || r < 0 || r >= regs.IntArgs.Length) return false;
            register = regs.IntArgs[r];
            if (width == 8)
            {
                if (!Parameter(value, register, VT.I64, function)) return false;
                nodes = [value];
            }
            else
            {
                if (value is not { Op: Op.Trunc, Type: VT.I32, Dead: false, Aux: null, In.Length: 1 } ||
                    !Parameter(value.In[0], register, VT.I64, function)) return false;
                nodes = [value, value.In[0]];
            }
        }
        source = new(argument, type, argument.Index, declared, parameter, path, offset, nodes);
        return true;
    }

    private static bool Parameter(Node node, int register, VT width, Function function) =>
        node is { Op: Op.Param, Dead: false, Aux: null, In.Length: 0 } && node.Type == width && node.Imm == register &&
        function.Params.TryGetValue(register, out Node? incoming) && ReferenceEquals(node, incoming);

    private static bool Path(HExpr expression, HExpr root, LayoutCalculator layouts, SigFactory sigs,
        out Link[] path, out int offset)
    {
        path = []; offset = 0;
        if (root.Type is not TypeDefSig { Definition.GenericParameters.Length: 0 } rootType ||
            !ParametricReferenceFieldLayout.CompleteLayout(rootType, layouts, sigs)) return false;
        var fields = new List<HField>();
        HExpr current = expression;
        for (int depth = 0; depth < 12 && current is HField { Object: { } receiver } field; depth++)
        { fields.Add(field); current = receiver; }
        if (fields.Count == 0 || !ReferenceEquals(current, root)) return false;
        fields.Reverse();
        var links = new List<Link>();
        current = root;
        foreach (HField field in fields)
        {
            if (!ReferenceEquals(field.Object, current) || current.Type is not TypeDefSig { Definition.GenericParameters.Length: 0 } owner ||
                !Same(field.DeclaringType ?? field.Field.DeclaringType.Sig, owner) || field.Field.IsStatic ||
                !Same(field.Type, field.Field.Type)) return false;
            TypeSig? declaring = ReferenceEquals(owner.Definition, field.Field.DeclaringType) ? owner :
                links.Count == 0 && !owner.IsValueType ? ParametricReferenceFieldLayout.FieldOwner(owner, field.Field) : null;
            if (declaring == null || !declaring.Definition!.Fields.Contains(field.Field)) return false;
            FieldSlot[] slots = layouts.Of(declaring).Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
            if (slots.Length != 1 || !Same(slots[0].Type, field.Type)) return false;
            FieldSlot slot = slots[0];
            if (slot.Offset < 0 || slot.Size <= 0 || slot.Offset != field.Field.Offset - (owner.IsValueType ? 16 : 0)) return false;
            offset += slot.Offset;
            if (offset > 65536) return false;
            links.Add(new(field, current, owner, field.Field, slot.Type, field.DeclaringType, slot.Offset, slot.Size));
            current = field;
            if (!ReferenceEquals(field, fields[^1]) && field.Type is not TypeDefSig {
                Definition: { IsValueType: true, IsEnum: false, GenericParameters.Length: 0 } }) return false;
        }
        int size = Size(expression.Type);
        if (size is not (4 or 8) || links[^1].Size != size || offset % size != 0) return false;
        path = links.ToArray();
        return true;
    }

    private static bool FloatLeaves(TypeSig type, int offset, LayoutCalculator layouts, List<int> leaves, int depth)
    {
        if (type is PrimitiveSig { Element: Il2CppTypeEnum.R4 }) { leaves.Add(offset); return leaves.Count <= 4; }
        if (depth >= 12 || type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false, GenericParameters.Length: 0 } })
            return false;
        TypeLayout layout = layouts.Of(type);
        return layout.Known && layout.Fields.Length > 0 && layout.Fields.All(s =>
            FloatLeaves(s.Type, offset + s.Offset, layouts, leaves, depth + 1));
    }

    private static int Size(TypeSig? type) => type is PrimitiveSig { Element: Il2CppTypeEnum.R4 } ? 4 :
        ParametricReferenceFieldLayout.ScalarSize(type);
    private static Native Capture(Node node) => new(node, node.Op, node.Type, node.Imm, node.Aux,
        node.In.ToArray(), node.Block, node.Addr);
    private static bool Unchanged(Native p) => !p.Node.Dead && p.Node.Op == p.Operation && p.Node.Type == p.Type &&
        p.Node.Imm == p.Immediate && ReferenceEquals(p.Node.Aux, p.Auxiliary) &&
        ReferenceEquals(p.Node.Block, p.Block) && p.Node.Addr == p.Address && p.Node.In.SequenceEqual(p.Inputs);
    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
}
