using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A direct, already emitted closed call may retain a native MethodInfo input which
/// its exact body never reads. Remove that hidden edge, retaining the call and
/// every ABI argument. An independently proved receiver may be rebound to the
/// exact caller-this expression already emitted by the builder. An earlier
/// call's x1 is not a managed return merely because this metadata input kept
/// its physical projection live.
/// </summary>
internal sealed partial class UnusedMethodInfoInput
{
    private readonly Function _function;
    private readonly Node _call;
    private readonly CallInfo _info;
    private readonly Node[] _inputs;
    private readonly ArgSlot[] _slots;
    private readonly int _input;
    private readonly Node? _restoredReceiver;
    private readonly Func<bool> _bound;
    private readonly TypedInterfaceIntegerSnapshot.Epoch _epoch;

    private UnusedMethodInfoInput(Function function, Node call, CallInfo info, int input,
        Func<bool> bound, TypedInterfaceIntegerSnapshot.Epoch epoch, Node? restoredReceiver)
    {
        _function = function; _call = call; _info = info; _input = input;
        _inputs = [.. call.In]; _slots = [.. info.Slots]; _bound = bound; _epoch = epoch;
        _restoredReceiver = restoredReceiver;
    }

    internal static UnusedMethodInfoInput? Capture(ProgramAnalysis program, Function function,
        HMethod body, Node call, MethodDef method, MethodAbi abi, HStmt statement, HCall invocation,
        Func<bool> stillSelected, TypedInterfaceIntegerSnapshot.Epoch epoch, Action<string>? diagnostic = null,
        DeclaredInterfacePrimaryInput? primary = null, UnusedMethodInfoBranchInvocation? branch = null)
    {
        bool Gate(bool accepted, string reason)
        {
            if (!accepted) diagnostic?.Invoke(reason);
            return accepted;
        }
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.PointerSize != 8 ||
            call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: { } block } ||
            call.Aux is not CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false,
                SpeculativeStackInputs: null } info || !function.Blocks.Contains(block) ||
            !block.Nodes.Contains(call))
        {
            diagnostic?.Invoke("mir-shape-rejected");
            return null;
        }
        bool pairReturn = abi.Return == ReturnKind.StructInRegisterPair;
        bool hfaReturn = abi.Return == ReturnKind.FloatAggregate;
        bool aggregateReturn = pairReturn || hfaReturn;
        bool Signature() => pairReturn ? ExactPairSignature(program.Model, method, abi) :
            hfaReturn ? ExactHfaSignature(program.Model, method, abi) : ExactSignature(program.Model, method, abi);
        bool Returns() => pairReturn ? PairReturnLanes(function, call) :
            hfaReturn ? HfaReturnLanes(function, call, abi) : ReturnLanes(function, call, abi);
        if (!Gate(stillSelected(), "selection-rejected") ||
            !Gate(Signature(), "signature-rejected") ||
            !Gate(ExactInputs(call, abi, out int input), "input-slots-rejected") ||
            !Gate(CaptureInputSources(program, function, call, method, input,
                out Func<bool> sourceBound), "captured-phi-rejected") ||
            !Gate(Returns(), "return-lanes-rejected")) return null;

        var checks = new List<Func<bool>>();
        Node? restoredReceiver = null;
        if (invocation.ReceiverIndependentTarget != null &&
            !Gate(CaptureRestoredReceiver(program, function, body, call, method, abi, invocation,
                checks, out restoredReceiver), "restored-receiver-rejected")) return null;
        if (aggregateReturn && !Gate(CaptureAggregateReturn(program, body, method, abi, statement, invocation, checks, pairReturn),
                pairReturn ? "pair-return-layout-rejected" : "hfa-return-layout-rejected")) return null;
        if (!Gate(aggregateReturn ? CaptureMetadataCore(program.Model, method, abi, checks, false) :
                CaptureMetadata(program.Model, method, abi, checks), "metadata-rejected") ||
            !Gate(CaptureInvocation(program.Model, body, call, method, statement, invocation, checks, primary, branch,
                restoredReceiver != null),
                "emitted-invocation-rejected")) return null;
        ulong address = call.Addr, target = info.Target;
        if (!Gate(target == method.Address && program.Helpers.At(target) == null &&
                UniqueDefinition(program.Model, target, method), "unique-direct-target-rejected") ||
            !Gate(Arm64ReceiverProof.ExactDirectTransfer(program.Model.Image, address, target, false),
                "exact-native-bl-rejected")) return null;
        byte register = checked((byte)abi.Params.Single(p => p.Role == ParamRole.MethodInfo).Position);
        uint returned = pairReturn ? 3u : abi.Return == ReturnKind.Integer ? 1u : 0u;
        var throws = new Dictionary<ulong, (HelperInfo Info, Func<bool> Code)>();
        bool KnownThrow(ulong at)
        {
            if (program.Helpers.At(at) is not { IntArgs: 0, FloatArgs: 0, NoReturn: true,
                    ReturnsValue: false, Kind: HelperKind.ThrowNullReference or HelperKind.ThrowIndexOutOfRange } helper ||
                CaptureCode(program, at) is not { } code) return false;
            throws[at] = (helper, code);
            return true;
        }
        if (CaptureNativeArgumentCode(program, target, register, returned, KnownThrow,
                at => throws.ContainsKey(at), diagnostic, requireRootKill: pairReturn) is not { } native) return null;
        // Receiver restoration and hidden metadata removal have independent
        // consumer obligations. In particular, logical void is not an x0 kill.
        Func<bool>? receiverNative = null;
        if (restoredReceiver != null && (receiverNative = CaptureNativeArgumentCode(program, target, 0, 0,
                KnownThrow, at => throws.ContainsKey(at), diagnostic, requireRootKill: true)) == null) return null;
        uint instruction = program.Model.Image.U32(address);
        Node[] inputArray = call.In;
        List<ArgSlot> slotList = info.Slots;
        Node[] values = [.. inputArray]; ArgSlot[] slots = [.. slotList];
        bool Bound()
        {
            if (!stillSelected() || !sourceBound() || !checks.All(check => check()) || !native() ||
                receiverNative != null && !receiverNative() ||
                !ReferenceEquals(call.Block, block) || call.Addr != address ||
                !ReferenceEquals(call.Aux, info) || !ReferenceEquals(call.In, inputArray) ||
                !call.In.SequenceEqual(values) || !ReferenceEquals(info.Slots, slotList) ||
                !info.Slots.SequenceEqual(slots) || info.Target != target || info.Indirect ||
                info.Intrinsic != null || info.NoReturn || info.SpeculativeStackInputs != null ||
                program.Helpers.At(target) != null || !UniqueDefinition(program.Model, target, method) ||
                !Arm64ReceiverProof.ExactDirectTransfer(program.Model.Image, address, target, false) ||
                program.Model.Image.U32(address) != instruction ||
                !Signature() || !ExactInputs(call, abi, out int current) || current != input ||
                !Returns() || !throws.All(t =>
                    ReferenceEquals(program.Helpers.At(t.Key), t.Value.Info) && t.Value.Code())) return false;
            // The native closure already rechecked every traversed function and
            // actual overwrite path; known throws retain their independent contracts.
            return true;
        }
        return Gate(Bound(), "bound-recheck-rejected") ? new(function, call, info, input, Bound, epoch, restoredReceiver) : null;
    }

    internal static int Trim(Function function, IEnumerable<UnusedMethodInfoInput> candidates)
    {
        UnusedMethodInfoInput[] proofs = candidates.ToArray();
        var epochs = proofs.Select(p => p._epoch).Distinct().Where(e => e.Unchanged(function)).ToHashSet();
        int removed = 0;
        foreach (UnusedMethodInfoInput proof in proofs)
        {
            if (!ReferenceEquals(function, proof._function) || !epochs.Contains(proof._epoch) ||
                !proof._bound()) continue;
            Node[] retainedInputs = proof._inputs.Where((_, i) => i != proof._input).ToArray();
            var nextInfo = new CallInfo
            {
                Target = proof._info.Target, Indirect = false, NoReturn = false,
                Slots = proof._slots.Where((_, i) => i != proof._input).ToList(),
            };
            if (proof._restoredReceiver != null)
            {
                // CallInfoProjection admits only retained values or equal Phis.
                // A changed receiver is deliberately restricted to a function
                // without exception scalar captures; do not mislabel it equal.
                if (!NoReceiverExceptionState(function)) continue;
                retainedInputs[0] = proof._restoredReceiver;
                proof._call.In = retainedInputs;
                proof._call.Aux = nextInfo;
            }
            else
            {
                var exceptionProjection = ExceptionScalarState.CallInfoProjection.Prepare(
                    function, proof._call, retainedInputs, nextInfo.Slots);
                if (exceptionProjection == null || !exceptionProjection.TryApply(nextInfo)) continue;
            }
            removed++;
        }
        return removed;
    }

    private static bool UniqueDefinition(Il2CppModel model, ulong target, MethodDef method) =>
        target == method.Address && model.MethodsByAddress.TryGetValue(target, out var methods) &&
        methods.Count == 1 && ReferenceEquals(methods[0], method) &&
        (!model.InstsByAddress.TryGetValue(target, out var instances) || instances.Count == 0);

    private static Func<bool>? CaptureCode(ProgramAnalysis program, ulong start)
    {
        NativeImage image = program.Model.Image;
        if (program.RangeOf(start) is not { } range || range.Start != start || range.Chained ||
            range.End <= start || range.End - start > 65536 ||
            image.FunctionTable.Count(r => r.Start == start) != 1 ||
            !image.FunctionTable.Contains(range) || !program.Context.IsFunctionStart(start) ||
            image.SectionAt(start) is not { IsExecutable: true } section || range.End > section.End ||
            !image.TrySpan(start, checked((int)(range.End - start)), out var bytes)) return null;
        byte[] snapshot = bytes.ToArray();
        return () => ReferenceEquals(program.Model.Image, image) && program.RangeOf(start) == range &&
            image.FunctionTable.Count(r => r.Start == start) == 1 && image.FunctionTable.Contains(range) &&
            program.Context.IsFunctionStart(start) && ReferenceEquals(image.SectionAt(start), section) &&
            section.IsExecutable && range.End <= section.End && image.TrySpan(start, snapshot.Length, out var current) &&
            current.SequenceEqual(snapshot);
    }

    private static bool ExactInputs(Node call, MethodAbi abi, out int metadataInput)
    {
        metadataInput = -1;
        if (call.Aux is not CallInfo info || call.In.Length != abi.Params.Count || info.Slots.Count != call.In.Length) return false;
        for (int i = 0; i < abi.Params.Count; i++)
        {
            AbiParam parameter = abi.Params[i];
            // A scalar Single occupies one 32-bit SIMD lane. Its physical
            // register number is independent of the GP metadata register.
            bool single = parameter.Pass == PassKind.Float;
            var slot = single
                ? new ArgSlot(ArgSlotKind.FloatReg, (parameter.Position - RegisterModel.Arm64.FirstFloatPosition) * 4)
                : new ArgSlot(ArgSlotKind.IntReg, parameter.Position);
            if (info.Slots[i] != slot || call.In[i].Dead ||
                call.In[i].Type != (single ? VT.I32 : VT.I64)) return false;
            if (parameter.Role == ParamRole.MethodInfo)
            {
                if (metadataInput != -1) return false;
                metadataInput = i;
            }
        }
        return metadataInput >= 0;
    }

    private static bool ExactSignature(Il2CppModel model, MethodDef method, MethodAbi abi) =>
        ExactSignatureCore(model, method, abi, pairReturn: false);

    private static bool ExactPairSignature(Il2CppModel model, MethodDef method, MethodAbi abi) =>
        ExactSignatureCore(model, method, abi, pairReturn: true);

    private static bool ExactHfaSignature(Il2CppModel model, MethodDef method, MethodAbi abi) =>
        ExactSignatureCore(model, method, abi, pairReturn: false, hfaReturn: true);

    private static bool ExactSignatureCore(Il2CppModel model, MethodDef method, MethodAbi abi, bool pairReturn,
        bool hfaReturn = false)
    {
        if (method.DeclaringType is not { } owner) return false;
        if (method.Index < 0 || method.Index >= model.Methods.Length || !ReferenceEquals(model.Methods[method.Index], method) ||
            !BoundType(model, owner) || owner.IsInterface || owner.IsValueType || owner.IsGenericDefinition ||
            !owner.Methods.Contains(method) || method.IsConstructor || method.IsVirtual || method.IsAbstract ||
            method.IsGenericDefinition || method.AdjustorThunk != 0 || method.Address == 0 || method.ImplFlags != 0 ||
            (method.Flags & MethodDef.PInvokeImpl) != 0 || method.HasSlot ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            (!hfaReturn && abi.ReturnCount != 1) || abi.ReturnIsDouble ||
            !ReferenceEquals(abi.ReturnType, method.ReturnType)) return false;
        // ReturnCount describes HFA members. AAPCS64 GP pairs keep its default 1;
        // both native GP lanes are independently required by PairReturnLanes.
        if (pairReturn)
        {
            if (abi.Return != ReturnKind.StructInRegisterPair || abi.ReturnSize != 16 ||
                method.ReturnType is not (TypeDefSig or GenericInstSig) ||
                method.ReturnType.Definition is not { IsValueType: true, IsEnum: false, IsByRefLike: false }) return false;
        }
        else if (hfaReturn)
        {
            // This extension admits only complete R4 aggregates. The shared
            // original metadata/layout capture below independently reclassifies
            // every field before any hidden GP metadata edge can be removed.
            if (abi.Return != ReturnKind.FloatAggregate || abi.ReturnCount is < 1 or > 4 ||
                abi.ReturnSize != abi.ReturnCount * 4 ||
                method.ReturnType is not (TypeDefSig or GenericInstSig) ||
                method.ReturnType.Definition is not { IsValueType: true, IsEnum: false, IsByRefLike: false }) return false;
        }
        else if (abi.Return is not (ReturnKind.Void or ReturnKind.Integer) ||
            ScalarSize(model, method.ReturnType, true) is not int returned || returned != abi.ReturnSize ||
            (abi.Return == ReturnKind.Void) != (returned == 0)) return false;
        int firstArgument = method.IsStatic ? 0 : 1;
        if (abi.Params.Count != firstArgument + method.Parameters.Length + 1 || abi.Params.Count > 8) return false;
        int gp = 0, fp = 0;
        for (int i = 0; i < abi.Params.Count; i++)
        {
            AbiParam p = abi.Params[i];
            bool single = p.Role == ParamRole.Argument && p.Type != null && SingleArgument(model, p.Type);
            int position = single ? RegisterModel.Arm64.FirstFloatPosition + fp++ : gp++;
            if (gp > 8 || fp > 8 || p.Position != position ||
                p.Pass != (single ? PassKind.Float : PassKind.Integer) || p.Count != 1 || p.IsDouble) return false;
            if (i == abi.Params.Count - 1)
            {
                if (p.Role != ParamRole.MethodInfo || p.ArgumentIndex != -1 || p.Type != null || p.Size != 8) return false;
            }
            else if (i < firstArgument)
            {
                if (p.Role != ParamRole.This || p.ArgumentIndex != -1 || p.Size != 8 || !ReferenceEquals(p.Type, owner.Sig)) return false;
            }
            else
            {
                ParamDef parameter = method.Parameters[i - firstArgument];
                if (parameter.Position != i - firstArgument || p.Role != ParamRole.Argument ||
                    p.ArgumentIndex != parameter.Position || !ReferenceEquals(p.Type, parameter.Type) ||
                    ArgumentSize(model, parameter.Type) is not int size || size != p.Size) return false;
            }
        }
        return true;
    }

    private static bool BoundType(Il2CppModel model, TypeDef type) => type.Index >= 0 &&
        type.Index < model.Types.Length && ReferenceEquals(model.Types[type.Index], type) && !type.IsByRefLike;

    private static int? ScalarSize(Il2CppModel model, TypeSig type, bool allowVoid)
    {
        if (type is PrimitiveSig p && ReferenceEquals(model.Sigs.Primitive(p.Element), p))
            return p.Element switch
            {
                Il2CppTypeEnum.Void when allowVoid => 0,
                Il2CppTypeEnum.Boolean or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 => 1,
                Il2CppTypeEnum.Char or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 => 2,
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 => 4,
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U or
                    Il2CppTypeEnum.Object or Il2CppTypeEnum.String => 8,
                _ => null,
            };
        return type is TypeDefSig d && BoundType(model, d.Definition) && !d.Definition.IsGenericDefinition &&
            !d.Definition.IsValueType && ReferenceEquals(d.Definition.Sig, d) ? 8 : null;
    }

    private static bool CaptureMetadata(Il2CppModel model, MethodDef method, MethodAbi abi, List<Func<bool>> checks) =>
        CaptureMetadataCore(model, method, abi, checks, captureReturned: true);

    private static bool CaptureMetadataCore(Il2CppModel model, MethodDef method, MethodAbi abi,
        List<Func<bool>> checks, bool captureReturned)
    {
        int index = method.Index; TypeDef owner = method.DeclaringType;
        string name = method.Name; ushort flags = method.Flags, impl = method.ImplFlags, slot = method.Slot;
        uint token = method.Token, returnToken = method.ReturnParameterToken;
        ulong address = method.Address, adjustor = method.AdjustorThunk;
        ParamDef[] parameterArray = method.Parameters; ParamDef[] parameters = [.. parameterArray];
        GenericParam[] generics = method.GenericParameters;
        var abiParams = abi.Params; AbiParam[] abiValues = [.. abiParams];
        TypeSig returned = method.ReturnType; ReturnKind kind = abi.Return;
        int size = abi.ReturnSize, count = abi.ReturnCount; bool isDouble = abi.ReturnIsDouble;
        checks.Add(() => method.Index == index && index < model.Methods.Length && ReferenceEquals(model.Methods[index], method) &&
            ReferenceEquals(method.DeclaringType, owner) && method.Name == name && method.Flags == flags &&
            method.ImplFlags == impl && method.Slot == slot && method.Token == token && method.ReturnParameterToken == returnToken &&
            method.Address == address && method.AdjustorThunk == adjustor && ReferenceEquals(method.ReturnType, returned) &&
            ReferenceEquals(method.Parameters, parameterArray) && method.Parameters.SequenceEqual(parameters) &&
            ReferenceEquals(method.GenericParameters, generics) && generics.Length == 0 &&
            ReferenceEquals(abi.Params, abiParams) && abi.Params.SequenceEqual(abiValues) &&
            ReferenceEquals(abi.ReturnType, returned) && abi.Return == kind && abi.ReturnSize == size &&
            abi.ReturnCount == count && abi.ReturnIsDouble == isDouble);
        foreach (ParamDef p in parameters)
        {
            int position = p.Position, parameterIndex = p.Index; TypeSig type = p.Type;
            ushort attrs = p.Attrs; uint parameterToken = p.Token;
            checks.Add(() => p.Position == position && p.Index == parameterIndex && p.Attrs == attrs &&
                p.Token == parameterToken && ReferenceEquals(p.Type, type));
        }
        return CaptureType(owner.Sig) && (!captureReturned || CaptureType(returned)) &&
            parameters.All(p => CaptureType(p.Type, argument: true));
        bool CaptureType(TypeSig type, bool argument = false)
        {
            int? Size() => argument ? ArgumentSize(model, type) : ScalarSize(model, type, true);
            if (Size() == null) return false;
            string key = type.Key;
            checks.Add(() => type.Key == key && Size() != null);
            if (type is not TypeDefSig t) return true;
            TypeDef definition = t.Definition; int typeIndex = definition.Index; uint typeFlags = definition.Flags;
            TypeSig? parent = definition.BaseType; GenericParam[] ownerParameters = definition.GenericParameters;
            MethodDef[] methods = definition.Methods; MethodDef[] methodValues = [.. methods];
            bool value = definition.IsValueType; TypeSig signature = definition.Sig;
            checks.Add(() => definition.Index == typeIndex && BoundType(model, definition) && definition.Flags == typeFlags &&
                definition.IsValueType == value && ReferenceEquals(definition.Sig, signature) &&
                ReferenceEquals(definition.BaseType, parent) && ReferenceEquals(definition.GenericParameters, ownerParameters) &&
                ownerParameters.Length == 0 && ReferenceEquals(definition.Methods, methods) && definition.Methods.SequenceEqual(methodValues));
            return true;
        }
    }

    private static bool CaptureInvocation(Il2CppModel model, HMethod body, Node call, MethodDef method,
        HStmt statement, HCall invocation, List<Func<bool>> checks, DeclaredInterfacePrimaryInput? primary,
        UnusedMethodInfoBranchInvocation? branch, bool restoredReceiver)
    {
        HCall? At(HStmt s) => s switch { HEval e => e.Expression as HCall, HAssign a => a.Value as HCall, _ => null };
        bool Position() => branch == null
            ? statement.Address == call.Addr && ReferenceEquals(At(statement), invocation)
            : branch.Current(body, call, statement, invocation);
        HBlock[] blocks = body.Blocks.ToArray();
        if (!Position() ||
            blocks.SelectMany(b => b.Statements).Count(s => ReferenceEquals(s, statement)) != 1 ||
            !ReferenceEquals(invocation.Method, method) || invocation.Virtual || invocation.Constrained != null ||
            (restoredReceiver ? !ReferenceEquals(invocation.ReceiverIndependentTarget, method) :
                invocation.ReceiverIndependentTarget != null) || invocation.Alternatives.Count != 0 ||
            invocation.MethodArguments.Length != 0 || !ReferenceEquals(invocation.Type, method.ReturnType) ||
            invocation.DeclaringType != null && !ReferenceEquals(invocation.DeclaringType, method.DeclaringType.Sig) ||
            (invocation.This == null) != method.IsStatic || invocation.Arguments.Length != method.Parameters.Length) return false;
        var statements = blocks.Select(b => (Block: b, b.Id, b.Scope, Statements: b.Statements.ToArray())).ToArray();
        HExpr? receiver = invocation.This; HExpr[] arguments = invocation.Arguments; HExpr[] values = [.. arguments];
        TypeSig? owner = invocation.DeclaringType; TypeSig[] methodArguments = invocation.MethodArguments;
        List<MethodDef> alternatives = invocation.Alternatives;
        checks.Add(() => body.Blocks.SequenceEqual(blocks) && statements.All(b => b.Block.Id == b.Id &&
            b.Block.Scope == b.Scope && b.Block.Statements.SequenceEqual(b.Statements)) &&
            Position() &&
            ReferenceEquals(invocation.Method, method) && !invocation.Virtual && invocation.Constrained == null &&
            (restoredReceiver ? ReferenceEquals(invocation.ReceiverIndependentTarget, method) :
                invocation.ReceiverIndependentTarget == null) && ReferenceEquals(invocation.Type, method.ReturnType) &&
            ReferenceEquals(invocation.DeclaringType, owner) && ReferenceEquals(invocation.MethodArguments, methodArguments) &&
            methodArguments.Length == 0 && ReferenceEquals(invocation.Alternatives, alternatives) && alternatives.Count == 0 &&
            ReferenceEquals(invocation.This, receiver) && ReferenceEquals(invocation.Arguments, arguments) && arguments.SequenceEqual(values));
        if (receiver != null && !Expression(receiver, method.DeclaringType.Sig, 0)) return false;
        return arguments.Select((argument, i) => Expression(argument, method.Parameters[i].Type, 0)).All(x => x);
        bool Expression(HExpr expression, TypeSig expected, int depth, bool fieldReceiver = false)
        {
            if (depth == 0 && !fieldReceiver && primary?.Accept(expression, expected, checks) == true)
                return true;
            TypeSig? type = expression.Type ?? (expression as HLocal)?.Variable.Type;
            bool fieldOwner = fieldReceiver && expected is TypeDefSig d && BoundType(model, d.Definition) &&
                !d.Definition.IsInterface && !d.Definition.IsGenericDefinition && ReferenceEquals(d.Definition.Sig, expected);
            if (depth > 8 || type == null || type.Key != expected.Key ||
                (fieldReceiver ? !fieldOwner || expression is not (HArg or HLocal) : ArgumentSize(model, type) == null)) return false;
            TypeSig? declared = expression.Type;
            checks.Add(() => ReferenceEquals(expression.Type, declared));
            switch (expression)
            {
                case HLocal local when body.Locals.Contains(local.Variable):
                    HVar variable = local.Variable; TypeSig variableType = variable.Type; bool taken = variable.AddressTaken;
                    checks.Add(() => ReferenceEquals(local.Variable, variable) && body.Locals.Contains(variable) &&
                        ReferenceEquals(variable.Type, variableType) && variable.AddressTaken == taken);
                    return true;
                case HArg argument:
                    int index = argument.Index;
                    if (index < -1 || index == -1 && body.Method.IsStatic || index >= body.Method.Parameters.Length) return false;
                    TypeSig actual = index == -1 ? body.Method.DeclaringType.Sig : body.Method.Parameters[index].Type;
                    if (actual.Key != type.Key) return false;
                    MethodDef caller = body.Method;
                    checks.Add(() => ReferenceEquals(body.Method, caller) && argument.Index == index &&
                        (index == -1 ? !caller.IsStatic && ReferenceEquals(caller.DeclaringType.Sig, actual) :
                            index < caller.Parameters.Length && ReferenceEquals(caller.Parameters[index].Type, actual)));
                    return true;
                case HConst constant:
                    object? value = constant.Value;
                    if (SingleArgument(model, type))
                    {
                        if (value is not float number) return false;
                        int bits = BitConverter.SingleToInt32Bits(number);
                        checks.Add(() => constant.Value is float current && BitConverter.SingleToInt32Bits(current) == bits);
                        return true;
                    }
                    checks.Add(() => Equals(constant.Value, value));
                    return value == null || value is bool or char or sbyte or byte or short or ushort or int or uint or long or ulong or string;
                case HField field:
                    return CaptureInstanceFieldArgument(model, field, checks,
                        (fieldObject, fieldType) => Expression(fieldObject, fieldType, depth + 1, fieldReceiver: true));
                case HConv conversion when conversion.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                    HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U or HConvKind.R4:
                    HExpr operand = conversion.Operand; HConvKind kind = conversion.Kind;
                    checks.Add(() => ReferenceEquals(conversion.Operand, operand) && conversion.Kind == kind);
                    TypeSig? operandType = operand.Type ?? (operand as HLocal)?.Variable.Type;
                    if (kind == HConvKind.R4 && (!SingleArgument(model, type) ||
                        operandType is not PrimitiveSig { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U })) return false;
                    return operandType != null && Expression(operand, operandType, depth + 1);
                default: return false;
            }
        }
    }

    private static bool PureCapturedPhi(Function function, Node root) => CapturedPhiGraph(function, root, null);

    private static bool CapturedPhiGraph(Function function, Node root, IReadOnlySet<Node>? retained)
    {
        if (root.Type != VT.I64) return false;
        var seen = new HashSet<Node>(); var pending = new Stack<Node>(); pending.Push(root);
        bool secondary = false;
        while (pending.Count != 0)
        {
            Node n = pending.Pop(); if (!seen.Add(n)) continue;
            if (seen.Count > 512 || n.Dead || n.Type is not (VT.I32 or VT.I64) || n.Aux != null) return false;
            if (retained?.Contains(n) == true && n.Type == VT.I64) continue;
            if (n.Op == Op.Param)
            {
                if (n.In.Length != 0 || n.Imm < 0 || n.Imm > int.MaxValue ||
                    !function.Params.TryGetValue((int)n.Imm, out Node? parameter) || !ReferenceEquals(parameter, n)) return false;
                continue;
            }
            if (n.Op is Op.Const or Op.Undef)
            {
                if (n.In.Length != 0 || n.Block != null &&
                    (!function.Blocks.Contains(n.Block) || !n.Block.Nodes.Contains(n))) return false;
                continue;
            }
            if (n.Block is not { } block || !function.Blocks.Contains(block)) return false;
            if (n.Op == Op.Phi)
            {
                if (!block.Phis.Contains(n) || n.In.Length == 0 || n.In.Length != block.Preds.Count ||
                    block.Preds.Distinct().Count() != block.Preds.Count || n.In.Any(v => v.Type != n.Type)) return false;
                foreach (Node value in n.In) pending.Push(value);
                continue;
            }
            // An AAPCS64 W-register write is represented by a pure I32 -> I64
            // zero-extension, sometimes after a narrow Phi. Accept no arithmetic,
            // loads, FP reinterpretations or signed conversions in this source DAG.
            if (n.Op == Op.ZExt)
            {
                if (n.Type != VT.I64 || n.In.Length != 1 || n.In[0].Type != VT.I32 || !block.Nodes.Contains(n)) return false;
                pending.Push(n.In[0]);
                continue;
            }
            if (n.Type != VT.I64 || n.Op != Op.Proj || n.In.Length != 1 || n.Imm is not (CallResult.IntReturn or CallResult.IntReturn2) ||
                !block.Nodes.Contains(n) || n.In[0] is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0,
                    Aux: CallInfo { NoReturn: false } } producer || !ReferenceEquals(producer.Block, block) ||
                producer.Addr != n.Addr || block.Nodes.IndexOf(producer) < 0 ||
                block.Nodes.IndexOf(producer) >= block.Nodes.IndexOf(n) ||
                block.Nodes.Skip(block.Nodes.IndexOf(producer) + 1).TakeWhile(x => !ReferenceEquals(x, n))
                    .Any(x => x.Op != Op.Proj || x.In.Length != 1 || !ReferenceEquals(x.In[0], producer))) return false;
            // Calls are native effect roots of ordinary DCE. Only their pure
            // projection/Phi uses may disappear; the producer itself stays put.
            secondary |= n.Imm == CallResult.IntReturn2;
        }
        return secondary;
    }

    private static bool ReturnLanes(Function function, Node call, MethodAbi abi)
    {
        Node[] live = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        var users = live.Where(n => n.In.Any(i => ReferenceEquals(i, call))).ToArray();
        var captured = new HashSet<Node>();
        List<Node> nodes = call.Block!.Nodes; int at = nodes.IndexOf(call);
        for (int i = at + 1; i < nodes.Count && nodes[i].Op == Op.Proj && nodes[i].In.Length == 1 &&
            ReferenceEquals(nodes[i].In[0], call); i++) captured.Add(nodes[i]);
        var lanes = new HashSet<long>();
        foreach (Node user in users)
        {
            if (user.Op != Op.Proj || user.In.Length != 1 || !captured.Contains(user)) return false;
            if (!live.Any(n => n.In.Any(i => ReferenceEquals(i, user)))) continue;
            if (abi.Return != ReturnKind.Integer || user.Imm != CallResult.IntReturn || user.Type != VT.I64 ||
                !lanes.Add(user.Imm)) return false;
        }
        return true;
    }
}
