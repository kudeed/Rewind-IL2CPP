using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// One complete, already captured managed return value carried by its two original
/// GPR projections. It may be passed as the identical complete argument; its union
/// fields are never selected, read, reinterpreted, or rewritten by this proof.
/// </summary>
internal static class WholeAggregateCallArgumentProof
{
    internal sealed record Evidence(Node Producer, Node Low, Node High, HCall Invocation,
        HVar Variable, HAssign Assignment, HBlock EmittedIn, TypeSig Type, MethodAbi Abi,
        ulong NativeTarget, ulong NativeAddress, MethodDef Method, TypeDef DeclaringType,
        TypeSig[] ParameterTypes);

    // This increment covers the original closed explicit 16-byte carrier. All
    // bytes must belong to known fields, but overlapping fields stay opaque.
    // There is no permission to synthesize padding or choose a numeric union arm.
    internal static bool Carrier(TypeSig type, LayoutCalculator layouts)
    {
        if (type is not TypeDefSig { Definition: { IsValueType: true, IsEnum: false,
                IsGenericDefinition: false } definition } ||
            type.ContainsGenericParameter || !ReferenceEquals(type, definition.Sig) ||
            (definition.Flags & TypeDef.LayoutMask) != TypeDef.ExplicitLayout ||
            definition.IsByRefLike || definition.Sizes.InstanceSize != 32 || definition.Sizes.NativeSize != 16)
            return false;
        TypeLayout layout = layouts.Of(type);
        FieldDef[] declared = definition.Fields.Where(field => !field.IsStatic).ToArray();
        if (!layout.Known || layout.Size != 16 || layout.DataSize != 16 || layout.Align != 8 ||
            declared.Length is < 2 or > 32 || layout.Fields.Length != declared.Length ||
            layout.Fields.Select(field => field.Field).Distinct().Count() != declared.Length)
            return false;
        var bytes = new bool[16];
        bool overlaps = false;
        foreach (FieldSlot field in layout.Fields)
        {
            if (field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
                !declared.Contains(field.Field) || !ReferenceEquals(field.Type, field.Field.Type) ||
                field.Offset != field.Field.Offset - 16 || field.Offset < 0 || field.Size <= 0 ||
                field.Offset > 16 - field.Size || !Scalar(field.Type) ||
                layouts.SizeOf(field.Type) is not { Known: true } size || size.Size != field.Size)
                return false;
            for (int i = field.Offset; i < field.Offset + field.Size; i++)
            {
                overlaps |= bytes[i];
                bytes[i] = true;
            }
        }
        return overlaps && bytes.All(covered => covered);
    }

    private static bool Scalar(TypeSig type) => type switch
    {
        PrimitiveSig { Element: Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or Il2CppTypeEnum.Object or Il2CppTypeEnum.String } => true,
        TypeDefSig { Definition: { IsEnum: true, IsGenericDefinition: false,
            EnumUnderlyingType: PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 } } definition } =>
            ReferenceEquals(type, definition.Sig) && !type.ContainsGenericParameter,
        _ => false,
    };

    internal static bool DirectMethod(Node call, MethodDef method)
    {
        return call is { Op: Op.Call or Op.TailCall, Type: VT.None, Dead: false, Addr: > 0,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false, Target: > 0 } info } &&
            info.Target == method.Address && info.Slots.Count == call.In.Length &&
            info.Slots.Distinct().Count() == info.Slots.Count &&
            !method.IsGenericDefinition && !method.DeclaringType.IsGenericDefinition &&
            !method.IsVirtual && !method.IsAbstract && !method.IsConstructor &&
            (method.Flags & MethodDef.PInvokeImpl) == 0;
    }

    // CallingConvention.For caches MethodAbi. Rebuilding with a new convention
    // instance checks the current metadata signature before either capture or use.
    internal static bool SameAbi(MethodAbi cached, MethodAbi current)
    {
        if (cached.Known != current.Known || cached.Return != current.Return ||
            !ReferenceEquals(cached.ReturnType, current.ReturnType) ||
            cached.ReturnSize != current.ReturnSize || cached.ReturnCount != current.ReturnCount ||
            cached.ReturnIsDouble != current.ReturnIsDouble ||
            cached.UsesFullySharedRuntime != current.UsesFullySharedRuntime ||
            cached.UsesFullySharedReturnBuffer != current.UsesFullySharedReturnBuffer ||
            cached.Params.Count != current.Params.Count) return false;
        for (int i = 0; i < cached.Params.Count; i++)
        {
            AbiParam a = cached.Params[i], b = current.Params[i];
            if (a.Role != b.Role || a.ArgumentIndex != b.ArgumentIndex ||
                !ReferenceEquals(a.Type, b.Type) || a.Pass != b.Pass || a.Position != b.Position ||
                a.IsDouble != b.IsDouble || a.Size != b.Size || a.Count != b.Count) return false;
        }
        return true;
    }

    internal static bool ReturnContract(TypeSig type, MethodDef method, MethodAbi abi) =>
        abi.Known && !abi.UsesFullySharedRuntime && !abi.UsesFullySharedReturnBuffer &&
        abi.ReturnBuffer == null && abi.Return == ReturnKind.StructInRegisterPair &&
        abi.ReturnSize == 16 && ReferenceEquals(abi.ReturnType, type) &&
        ReferenceEquals(method.ReturnType, type);

    internal static bool ArgumentContract(Node call, MethodDef method, MethodAbi abi,
        AbiParam argument, int position, IReadOnlyList<Node?> registers, Evidence source)
    {
        if (!DirectMethod(call, method) || !abi.Known || abi.UsesFullySharedRuntime ||
            abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            argument is not { Role: ParamRole.Argument, Pass: PassKind.IntegerPair,
                Size: 16, Count: 2, IsDouble: false, Position: >= 0 and <= 6 } ||
            argument.Position != position || !abi.Params.Any(p => ReferenceEquals(p, argument)) ||
            argument.ArgumentIndex < 0 || argument.ArgumentIndex >= method.Parameters.Length ||
            !ReferenceEquals(argument.Type, source.Type) ||
            !ReferenceEquals(method.Parameters[argument.ArgumentIndex].Type, source.Type) ||
            abi.Params.Count(p => p.Role == ParamRole.Argument &&
                p.ArgumentIndex == argument.ArgumentIndex) != 1 ||
            registers.Count != 2 || !ReferenceEquals(registers[0], source.Low) ||
            !ReferenceEquals(registers[1], source.High))
            return false;
        foreach (AbiParam other in abi.Params)
        {
            if (ReferenceEquals(other, argument) || other.Pass is PassKind.Float or PassKind.FloatAggregate ||
                other.Position < 0 || other.Position >= 8) continue;
            int width = other.Pass == PassKind.IntegerPair ? 2 : 1;
            if (other.Position <= position + 1 && other.Position + width > position) return false;
        }
        var info = (CallInfo)call.Aux!;
        int low = info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, position));
        int high = info.Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg, position + 1));
        return low >= 0 && high >= 0 && ReferenceEquals(call.In[low], source.Low) &&
            ReferenceEquals(call.In[high], source.High);
    }

    internal static Evidence? Capture(Function function, Cfg cfg, Node producer,
        HCall invocation, TypeSig type, MethodAbi abi, HVar variable, HAssign assignment,
        HBlock emitted, IReadOnlyDictionary<int, Node> projections, LayoutCalculator layouts)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || producer.Op != Op.Call ||
            !Carrier(type, layouts) || !DirectMethod(producer, invocation.Method) ||
            !ReturnContract(type, invocation.Method, abi) || !Invocation(invocation, type) ||
            producer.Block is not { Scope: -1 } block || !function.Blocks.Contains(block) ||
            !cfg.IsReachable(block) || emitted.Scope != -1 ||
            !ReferenceEquals(variable.Type, type) || !variable.AddressTaken ||
            assignment.Target is not HLocal target || !ReferenceEquals(target.Variable, variable) ||
            !ReferenceEquals(target.Type, type) || !ReferenceEquals(assignment.Value, invocation) ||
            assignment.Address != producer.Addr || emitted.Statements.Count == 0 ||
            !ReferenceEquals(emitted.Statements[^1], assignment) ||
            !projections.TryGetValue(CallResult.IntReturn, out Node? low) ||
            !projections.TryGetValue(CallResult.IntReturn2, out Node? high) ||
            !Projection(low, producer, CallResult.IntReturn) ||
            !Projection(high, producer, CallResult.IntReturn2) || ReferenceEquals(low, high))
            return null;
        return new(producer, low, high, invocation, variable, assignment, emitted, type, abi,
            ((CallInfo)producer.Aux!).Target, producer.Addr, invocation.Method,
            invocation.Method.DeclaringType, invocation.Method.Parameters.Select(p => p.Type).ToArray());
    }

    private static bool Invocation(HCall invocation, TypeSig type) =>
        ReferenceEquals(invocation.Type, type) && !invocation.Virtual &&
        invocation.Constrained == null && invocation.ReceiverIndependentTarget == null &&
        invocation.MethodArguments.Length == 0 && invocation.Alternatives.Count == 0 &&
        invocation.Arguments.Length == invocation.Method.Parameters.Length &&
        invocation.Method.IsStatic == (invocation.This == null) &&
        (invocation.DeclaringType == null ||
            ReferenceEquals(invocation.DeclaringType, invocation.Method.DeclaringType.Sig));

    private static bool Projection(Node value, Node producer, int lane) =>
        value is { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } &&
        value.Imm == lane && ReferenceEquals(value.In[0], producer) &&
        ReferenceEquals(value.Block, producer.Block) && producer.Block is { } block &&
        block.Nodes.IndexOf(producer) is >= 0 and var at && block.Nodes.IndexOf(value) > at;

    internal static bool Retained(Evidence source, Function function, Cfg cfg,
        HMethod body, Node consumer, HBlock current, LayoutCalculator layouts)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            !Carrier(source.Type, layouts) || source.Producer.Op != Op.Call ||
            !ReferenceEquals(source.Invocation.Method, source.Method) ||
            !ReferenceEquals(source.Method.DeclaringType, source.DeclaringType) ||
            source.Method.Parameters.Length != source.ParameterTypes.Length ||
            source.Method.Parameters.Where((p, i) => !ReferenceEquals(p.Type, source.ParameterTypes[i])).Any() ||
            !DirectMethod(source.Producer, source.Invocation.Method) ||
            ((CallInfo)source.Producer.Aux!).Target != source.NativeTarget ||
            source.Producer.Addr != source.NativeAddress ||
            !ReturnContract(source.Type, source.Invocation.Method, source.Abi) ||
            !Invocation(source.Invocation, source.Type) ||
            !Projection(source.Low, source.Producer, CallResult.IntReturn) ||
            !Projection(source.High, source.Producer, CallResult.IntReturn2) ||
            !ReferenceEquals(source.Variable.Type, source.Type) ||
            !source.Variable.AddressTaken || !body.Locals.Contains(source.Variable) ||
            !body.Blocks.Contains(source.EmittedIn) || !body.Blocks.Contains(current) ||
            source.Assignment.Target is not HLocal target ||
            !ReferenceEquals(target.Variable, source.Variable) || !ReferenceEquals(target.Type, source.Type) ||
            !ReferenceEquals(source.Assignment.Value, source.Invocation) ||
            source.Assignment.Address != source.NativeAddress ||
            !source.EmittedIn.Statements.Contains(source.Assignment) ||
            source.Producer.Block is not { Scope: -1 } from || consumer.Block is not { Scope: -1 } to ||
            source.EmittedIn.Scope != -1 || current.Scope != -1 ||
            !function.Blocks.Contains(from) || !function.Blocks.Contains(to) ||
            !cfg.IsReachable(from) || !cfg.IsReachable(to) ||
            to.Nodes.IndexOf(consumer) < 0 ||
            (ReferenceEquals(from, to) ? from.Nodes.IndexOf(source.Producer) >= to.Nodes.IndexOf(consumer)
                : !cfg.Dominates(from, to)))
            return false;

        // FinishRegisterStruct made this fresh local after phi declarations. No
        // MIR address denotes it. Check the emitted prefix for every write or
        // escape as well; ordinary by-value uses remain harmless copies.
        int definitions = 0, producerCalls = 0;
        bool invalid = false;
        foreach (HBlock block in body.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign assign && Contains(assign.Target, source.Variable))
            {
                if (!ReferenceEquals(assign, source.Assignment)) return false;
                definitions++;
            }
            FinallyFolding.Visit(statement, expression =>
            {
                if (ReferenceEquals(expression, source.Invocation)) producerCalls++;
                else if (expression is HCall other && statement.Address == source.NativeAddress &&
                    ReferenceEquals(other.Method, source.Invocation.Method)) invalid = true;
                if (expression is HLocal local && ReferenceEquals(local.Variable, source.Variable) &&
                    !ReferenceEquals(local.Type, source.Type)) invalid = true;
                if (expression is HAddressOf address && Contains(address.Target, source.Variable))
                    invalid = true;
                // A struct receiver can be mutated without a syntactic HAddressOf.
                if (expression is HCall call && Contains(call.This, source.Variable))
                    invalid = true;
                if (expression is HCall invocation &&
                    EscapesThroughArgument(invocation.Method, invocation.Arguments, source.Variable)) invalid = true;
                // BodyEmitter also implicitly addresses a bare local passed to a
                // constructor's ref parameter; HNewObject is not merely a value read.
                if (expression is HNewObject created &&
                    EscapesThroughArgument(created.Constructor, created.Arguments, source.Variable)) invalid = true;
            });
        }
        return definitions == 1 && producerCalls == 1 && !invalid;
    }

    private static bool EscapesThroughArgument(MethodDef method, HExpr[] arguments, HVar variable)
    {
        for (int i = 0; i < arguments.Length; i++)
            if (i < method.Parameters.Length && method.Parameters[i].Type is ByRefSig or PointerSig &&
                Contains(arguments[i], variable)) return true;
        return false;
    }

    private static bool Contains(HExpr? expression, HVar variable)
    {
        bool found = false;
        FinallyFolding.Visit(expression, item =>
        {
            if (item is HLocal local && ReferenceEquals(local.Variable, variable)) found = true;
        });
        return found;
    }
}
