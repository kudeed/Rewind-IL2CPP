using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // The result remains one complete managed value. This proof never extracts,
    // synthesizes or drops any result field, padding byte or return projection.
    private static bool PairReturnLanes(Function function, Node call)
    {
        Node[] live = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        Node[] users = live.Where(n => n.In.Any(i => ReferenceEquals(i, call))).ToArray();
        var captured = new HashSet<Node>();
        List<Node> nodes = call.Block!.Nodes; int at = nodes.IndexOf(call);
        for (int i = at + 1; i < nodes.Count && nodes[i].Op == Op.Proj && nodes[i].In.Length == 1 &&
            ReferenceEquals(nodes[i].In[0], call); i++) captured.Add(nodes[i]);
        var lanes = new HashSet<long>();
        foreach (Node user in users)
        {
            if (user.Op != Op.Proj || user.In.Length != 1 || !captured.Contains(user) || user.Addr != call.Addr)
                return false;
            if (!live.Any(n => n.In.Any(i => ReferenceEquals(i, user)))) continue;
            if (user.Type != VT.I64 || user.Imm is not (CallResult.IntReturn or CallResult.IntReturn2) ||
                !lanes.Add(user.Imm)) return false;
        }
        return lanes.SetEquals([CallResult.IntReturn, CallResult.IntReturn2]);
    }

    private static bool CaptureAggregateReturn(ProgramAnalysis program, HMethod body, MethodDef method, MethodAbi abi,
        HStmt statement, HCall invocation, List<Func<bool>> checks, bool pairReturn)
    {
        TypeSig returned = method.ReturnType;
        if (!(pairReturn ? ExactPairSignature(program.Model, method, abi) : ExactHfaSignature(program.Model, method, abi)) ||
            statement is not HAssign assignment ||
            !ReferenceEquals(assignment.Value, invocation) || assignment.Target is not HLocal target ||
            !ReferenceEquals(target.Type, returned) || !ReferenceEquals(target.Variable.Type, returned) ||
            !target.Variable.AddressTaken || body.Locals.Count(v => ReferenceEquals(v, target.Variable)) != 1)
            return false;
        HVar variable = target.Variable; HVar[] locals = body.Locals.ToArray();
        checks.Add(() => ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, invocation) &&
            ReferenceEquals(target.Variable, variable) && ReferenceEquals(target.Type, returned) &&
            ReferenceEquals(variable.Type, returned) && variable.AddressTaken && body.Locals.SequenceEqual(locals));

        Il2CppModel model = program.Model; LayoutCalculator used = program.Layouts;
        bool reusePadding = used.ReuseBaseTailPadding;
        var fresh = new LayoutCalculator(model) { ReuseBaseTailPadding = reusePadding };
        checks.Add(() => model.Image.PointerSize == 8 && used.ReuseBaseTailPadding == reusePadding);
        var signatures = new HashSet<(TypeSig Type, TypeDef? Owner)>();
        var activeSignatures = new HashSet<(TypeSig Type, TypeDef? Owner)>();
        var definitions = new HashSet<TypeDef>();
        var layouts = new HashSet<TypeSig>(); var activeLayouts = new HashSet<TypeSig>();
        int budget = 512;

        bool Definition(TypeDef definition, int depth)
        {
            if (depth > 24 || --budget < 0 || !BoundType(model, definition)) return false;
            if (!definitions.Add(definition)) return true;
            int index = definition.Index, packing = definition.PackingSize;
            uint flags = definition.Flags; bool value = definition.IsValueType, isEnum = definition.IsEnum;
            bool byRef = definition.IsByRefLike, packDefault = definition.PackingSizeIsDefault,
                classDefault = definition.ClassSizeIsDefault;
            RawTypeSizes sizes = definition.Sizes; TypeSig signature = definition.Sig;
            TypeSig? parent = definition.BaseType, underlying = definition.EnumUnderlyingType;
            GenericParam[] parameters = definition.GenericParameters; GenericParam[] declared = [.. parameters];
            if (parameters.Length > 16 || parameters.Select(p => p.Index).Distinct().Count() != parameters.Length)
                return false;
            checks.Add(() => BoundType(model, definition) && definition.Index == index && definition.Flags == flags &&
                definition.IsValueType == value && definition.IsEnum == isEnum && definition.IsByRefLike == byRef &&
                definition.PackingSize == packing && definition.PackingSizeIsDefault == packDefault &&
                definition.ClassSizeIsDefault == classDefault && definition.Sizes == sizes &&
                ReferenceEquals(definition.Sig, signature) && ReferenceEquals(definition.BaseType, parent) &&
                ReferenceEquals(definition.EnumUnderlyingType, underlying) &&
                ReferenceEquals(definition.GenericParameters, parameters) && parameters.SequenceEqual(declared));
            for (int i = 0; i < parameters.Length; i++)
            {
                GenericParam parameter = parameters[i]; int position = parameter.Position, parameterIndex = parameter.Index;
                ushort attributes = parameter.Flags; TypeSig[] constraints = parameter.Constraints; TypeSig[] constraintsCopy = [.. constraints];
                if (position != i || parameterIndex < 0 || parameter.IsMethodParameter || parameter.OwnerMethod != null ||
                    !ReferenceEquals(parameter.OwnerType, definition)) return false;
                checks.Add(() => parameter.Position == position && parameter.Index == parameterIndex &&
                    parameter.Flags == attributes && !parameter.IsMethodParameter && parameter.OwnerMethod == null &&
                    ReferenceEquals(parameter.OwnerType, definition) && position < definition.GenericParameters.Length &&
                    ReferenceEquals(definition.GenericParameters[position], parameter) &&
                    ReferenceEquals(parameter.Constraints, constraints) && constraints.SequenceEqual(constraintsCopy));
            }
            if (!value) return true; // A closed reference contributes one pointer, not its instance data.
            FieldDef[] fields = definition.Fields; FieldDef[] fieldValues = [.. fields];
            if (fields.Length > 64 || fields.Distinct().Count() != fields.Length) return false;
            checks.Add(() => ReferenceEquals(definition.Fields, fields) && fields.SequenceEqual(fieldValues));
            foreach (FieldDef field in fields)
            {
                if (!ReferenceEquals(field.DeclaringType, definition)) return false;
                int fieldIndex = field.Index, offset = field.Offset; ushort attributes = field.Attrs;
                TypeSig type = field.Type;
                checks.Add(() => ReferenceEquals(field.DeclaringType, definition) && field.Index == fieldIndex &&
                    field.Offset == offset && field.Attrs == attributes && ReferenceEquals(field.Type, type));
                if (!Signature(type, definition, depth + 1)) return false;
            }
            return underlying == null || Signature(underlying, null, depth + 1);
        }

        bool Signature(TypeSig type, TypeDef? lexicalOwner, int depth)
        {
            if (depth > 24 || --budget < 0 || !activeSignatures.Add((type, lexicalOwner))) return false;
            try
            {
                if (signatures.Contains((type, lexicalOwner))) return true;
                string key = type.Key;
                checks.Add(() => type.Key == key);
                bool accepted;
                switch (type)
                {
                    case PrimitiveSig primitive:
                        accepted = primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or
                            Il2CppTypeEnum.Object or Il2CppTypeEnum.String;
                        accepted &= ReferenceEquals(model.Sigs.Primitive(primitive.Element), primitive);
                        break;
                    case TypeDefSig named:
                        accepted = !named.Definition.IsGenericDefinition && Definition(named.Definition, depth + 1) &&
                            ReferenceEquals(named.Definition.Sig, named) && ReferenceEquals(model.Sigs.TypeDef(named.Definition), named);
                        break;
                    case GenericInstSig generic:
                    {
                        TypeDef definition = generic.Definition; TypeSig[] arguments = generic.Arguments; TypeSig[] values = [.. arguments];
                        checks.Add(() => ReferenceEquals(generic.Arguments, arguments) && arguments.SequenceEqual(values));
                        accepted = arguments.Length > 0 && arguments.Length == definition.GenericParameters.Length &&
                            Definition(definition, depth + 1) && arguments.All(a => Signature(a, lexicalOwner, depth + 1)) &&
                            ReferenceEquals(model.Sigs.GenericInst(definition, arguments), generic);
                        break;
                    }
                    case GenericParamSig variable:
                    {
                        GenericParam parameter = variable.Parameter;
                        accepted = lexicalOwner != null && !parameter.IsMethodParameter && parameter.OwnerMethod == null &&
                            ReferenceEquals(parameter.OwnerType, lexicalOwner) && parameter.Position >= 0 &&
                            parameter.Position < lexicalOwner.GenericParameters.Length &&
                            ReferenceEquals(lexicalOwner.GenericParameters[parameter.Position], parameter) &&
                            ReferenceEquals(model.Sigs.GenericParam(parameter), variable);
                        break;
                    }
                    case SzArraySig array:
                        accepted = Signature(array.ElementType, lexicalOwner, depth + 1) &&
                            ReferenceEquals(model.Sigs.SzArray(array.ElementType), array);
                        break;
                    case ArraySig array:
                        accepted = array.Rank is > 0 and <= 32 && Signature(array.ElementType, lexicalOwner, depth + 1) &&
                            ReferenceEquals(model.Sigs.Array(array.ElementType, array.Rank), array);
                        break;
                    default: return false;
                }
                if (accepted) signatures.Add((type, lexicalOwner));
                return accepted;
            }
            finally { activeSignatures.Remove((type, lexicalOwner)); }
        }

        bool Layout(TypeSig type, int depth)
        {
            if (depth > 16 || --budget < 0 || !Signature(type, null, 0)) return false;
            var oldSize = used.SizeOf(type); var newSize = fresh.SizeOf(type);
            if (!oldSize.Known || !newSize.Known || oldSize != newSize || newSize.Size is < 1 or > 16 ||
                newSize.Align is < 1 or > 8 || (newSize.Align & (newSize.Align - 1)) != 0) return false;
            if (type is PrimitiveSig || !type.IsValueType) return true;
            TypeDef definition = type.Definition!;
            if (definition.IsEnum)
                return definition.EnumUnderlyingType is PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                    Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                    Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } underlying && Layout(underlying, depth + 1);
            if (layouts.Contains(type)) return true;
            if (!activeLayouts.Add(type)) return false;
            try
            {
                TypeLayout current = used.Of(type), recomputed = fresh.Of(type);
                if (!current.Known || !recomputed.Known || current.Size != recomputed.Size || current.Align != recomputed.Align ||
                    current.DataSize != recomputed.DataSize || !current.Fields.SequenceEqual(recomputed.Fields)) return false;
                FieldDef[] declared = definition.Fields.Where(f => !f.IsStatic).ToArray();
                FieldSlot[] fields = current.Fields; FieldSlot[] values = [.. fields];
                if (fields.Length == 0 || fields.Length != declared.Length || fields.Select(f => f.Field).Distinct().Count() != fields.Length)
                    return false;
                int size = current.Size, align = current.Align, dataSize = current.DataSize;
                checks.Add(() => current.Known && current.Size == size && current.Align == align && current.DataSize == dataSize &&
                    ReferenceEquals(current.Fields, fields) && fields.SequenceEqual(values));
                TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
                var bytes = new bool[size];
                foreach (FieldSlot field in fields)
                {
                    if (!declared.Contains(field.Field) || field.Offset < 0 || field.Size <= 0 || field.Offset > size - field.Size ||
                        !ReferenceEquals(model.Sigs.Substitute(field.Field.Type, arguments, []), field.Type) ||
                        type is TypeDefSig && field.Offset != field.Field.Offset - 16 || !Layout(field.Type, depth + 1) ||
                        fresh.SizeOf(field.Type).Size != field.Size) return false;
                    for (int i = field.Offset; i < field.Offset + field.Size; i++)
                    {
                        if (bytes[i]) return false;
                        bytes[i] = true;
                    }
                }
                layouts.Add(type);
                return true;
            }
            finally { activeLayouts.Remove(type); }
        }

        // Validate the raw graph before any fresh calculator touches the shared
        // signature interner. Changed GenericInst.Arguments cannot hide behind Key.
        if (!Signature(returned, null, 0) || !Layout(returned, 0) || checks.Count > 2048) return false;
        MethodAbi independentlyClassified = new Aapcs64Abi(model, fresh).For(method, [], []);
        return WholeAggregateCallArgumentProof.SameAbi(abi, independentlyClassified) &&
            (pairReturn
                ? independentlyClassified.Return == ReturnKind.StructInRegisterPair && independentlyClassified.ReturnSize == 16
                : independentlyClassified.Return == ReturnKind.FloatAggregate && !independentlyClassified.ReturnIsDouble &&
                    independentlyClassified.ReturnCount is >= 1 and <= 4 &&
                    independentlyClassified.ReturnSize == independentlyClassified.ReturnCount * 4) &&
            checks.All(check => check());
    }
}
