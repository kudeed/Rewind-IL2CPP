using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Put a readonly value wrapper's original public reads back at the exact inlined
/// site. Proofs are bounded to the unique public bool getter and void reader,
/// the site's status getter, and optionally its exact private final forwarder.
/// The underlying interface call, token, null behavior, result and exceptions
/// remain owned by the original public method.
/// </summary>
internal sealed partial class ManagedValueReadBoundary(MethodPipeline pipeline, ProgramAnalysis program)
{
    private sealed class BodyProof
    {
        internal required MethodDef Method, Dispatch;
        internal required HMethod Body;
        internal required Func<bool> Fresh;
        internal ManagedValueReadInitialization? Initialization;
    }
    private sealed class Contract
    {
        internal required TypeDef Wrapper, Value;
        internal required FieldDef Field, Source, Token;
        internal required BodyProof Completed, Result;
        internal required Func<bool> Fresh;
    }

    private readonly Dictionary<TypeDef, Contract?> _contracts = [];
    private readonly Dictionary<(MethodDef, FieldDef), BodyProof?> _status = [];
    private readonly Dictionary<(MethodDef, MethodDef), Func<bool>?> _forwarders = [];
    private readonly HashSet<(MethodDef, string)> _reported = [];
    private void Refused(MethodDef method, string stage, HMethod? core = null)
    {
        if (Environment.GetEnvironmentVariable("REWIND_TRACE_MANAGED_VALUE_READ_BOUNDARY") == null ||
            _reported.Count >= 16 || !_reported.Add((method, stage))) return;
        Console.Error.WriteLine("[public-value-read] " + method.DeclaringType.Assembly.Name + ":0x" +
            method.Token.ToString("X8") + " refused " + stage);
        if (core != null)
        {
            string shown = HirPrinter.Canonical(core);
            Console.Error.WriteLine(shown.Length <= 4096 ? shown : shown[..4096] + " [bounded]");
        }
    }


    private static bool Bound(Il2CppModel model, MethodDef method) =>
        method.Index >= 0 && method.Index < model.Methods.Length &&
        ReferenceEquals(model.Methods[method.Index], method) &&
        method.DeclaringType.Index >= 0 && method.DeclaringType.Index < model.Types.Length &&
        ReferenceEquals(model.Types[method.DeclaringType.Index], method.DeclaringType) &&
        method.DeclaringType.Methods.Count(m => ReferenceEquals(m, method)) == 1;

    private static bool PublicReader(MethodDef method) =>
        !method.IsStatic && !method.IsVirtual && !method.IsAbstract && !method.IsConstructor &&
        !method.IsGenericDefinition && !method.DeclaringType.IsGenericDefinition &&
        method.Parameters.Length == 0 && (method.Flags & MethodDef.AccessMask) == 6 &&
        (method.Flags & MethodDef.PInvokeImpl) == 0 && (method.ImplFlags & 0x1007) == 0 &&
        method.Address != 0;

    private Func<bool>? MetadataEpoch(IEnumerable<MethodDef> methods, IEnumerable<TypeDef> owners)
    {
        MethodDef[] targets = methods.Distinct().ToArray();
        TypeDef[] types = owners.Concat(targets.Select(m => m.DeclaringType))
            .Concat(targets.Select(m => m.ReturnType.Definition).OfType<TypeDef>())
            .Concat(targets.SelectMany(m => m.Parameters.Select(p => p.Type.Definition)).OfType<TypeDef>())
            .Distinct().ToArray();
        if (targets.Any(m => !Bound(program.Model, m))) return null;
        var roots = types.Select(t => t.Sig).Concat(targets.Select(m => m.ReturnType))
            .Concat(targets.SelectMany(m => m.Parameters.Select(p => p.Type)))
            .Concat(types.SelectMany(t => t.Fields.Select(f => f.Type)));
        if (BooleanInvokerSignatureEpoch.Capture(program.Model, roots) is not { } signatures) return null;
        var checks = new List<Func<bool>> { signatures.Unchanged };
        foreach (MethodDef method in targets)
        {
            int index = method.Index; uint token = method.Token;
            ulong address = method.Address, adjustor = method.AdjustorThunk;
            ushort flags = method.Flags, impl = method.ImplFlags, slot = method.Slot;
            string name = method.Name; TypeDef owner = method.DeclaringType; TypeSig returned = method.ReturnType;
            ParamDef[] parameterArray = method.Parameters, parameters = [.. parameterArray];
            GenericParam[] genericArray = method.GenericParameters;
            checks.Add(() => Bound(program.Model, method) && method.Index == index && method.Token == token &&
                method.Address == address && method.AdjustorThunk == adjustor && method.Flags == flags &&
                method.ImplFlags == impl && method.Slot == slot && method.Name == name &&
                ReferenceEquals(method.DeclaringType, owner) && ReferenceEquals(method.ReturnType, returned) &&
                ReferenceEquals(method.Parameters, parameterArray) && parameterArray.SequenceEqual(parameters) &&
                ReferenceEquals(method.GenericParameters, genericArray) && genericArray.Length == 0);
            foreach (ParamDef parameter in parameters)
            {
                int position = parameter.Position, pindex = parameter.Index; uint ptoken = parameter.Token;
                ushort attrs = parameter.Attrs; TypeSig type = parameter.Type;
                checks.Add(() => parameter.Position == position && parameter.Index == pindex &&
                    parameter.Token == ptoken && parameter.Attrs == attrs && ReferenceEquals(parameter.Type, type));
            }
        }
        foreach (TypeDef type in types)
        {
            var assembly = type.Assembly; string assemblyName = assembly.Name;
            Version version = assembly.Version; string culture = assembly.Culture;
            ulong publicKeyToken = assembly.PublicKeyToken; uint assemblyFlags = assembly.Flags, assemblyToken = assembly.Token;
            byte[] publicKey = assembly.PublicKey, publicKeyBytes = [.. publicKey];
            int packing = type.PackingSize; bool packingDefault = type.PackingSizeIsDefault, sizeDefault = type.ClassSizeIsDefault;
            var sizes = type.Sizes; bool isEnum = type.IsEnum, isByRefLike = type.IsByRefLike, initializer = type.HasStaticConstructor;
            TypeSig? underlying = type.EnumUnderlyingType;
            TypeSig[] interfaces = type.Interfaces, interfaceValues = [.. interfaces];
            uint[] vtable = type.VTable, vtableValues = [.. vtable];
            var offsets = type.InterfaceOffsets; var offsetValues = offsets.ToArray();
            checks.Add(() => assembly.Version.Equals(version) && assembly.Culture == culture &&
                assembly.PublicKeyToken == publicKeyToken && assembly.Flags == assemblyFlags && assembly.Token == assemblyToken &&
                ReferenceEquals(assembly.PublicKey, publicKey) && publicKey.SequenceEqual(publicKeyBytes) &&
                type.PackingSize == packing && type.PackingSizeIsDefault == packingDefault && type.ClassSizeIsDefault == sizeDefault &&
                type.Sizes.Equals(sizes) && type.IsEnum == isEnum && type.IsByRefLike == isByRefLike &&
                type.HasStaticConstructor == initializer && ReferenceEquals(type.EnumUnderlyingType, underlying) &&
                ReferenceEquals(type.Interfaces, interfaces) && interfaces.SequenceEqual(interfaceValues) &&
                ReferenceEquals(type.VTable, vtable) && vtable.SequenceEqual(vtableValues) &&
                ReferenceEquals(type.InterfaceOffsets, offsets) && offsets.SequenceEqual(offsetValues));

            FieldDef[] fieldArray = type.Fields, fields = [.. fieldArray];
            MethodDef[] methodArray = type.Methods, values = [.. methodArray];
            PropertyDef[] propertyArray = type.Properties, properties = [.. propertyArray];
            var getters = properties.Select(p => (Property: p, Getter: p.Getter, Setter: p.Setter)).ToArray();
            checks.Add(() => ReferenceEquals(type.Assembly, assembly) && assembly.Name == assemblyName &&
                ReferenceEquals(type.Fields, fieldArray) && fieldArray.SequenceEqual(fields) &&
                ReferenceEquals(type.Methods, methodArray) && methodArray.SequenceEqual(values) &&
                ReferenceEquals(type.Properties, propertyArray) && propertyArray.SequenceEqual(properties) &&
                getters.All(p => ReferenceEquals(p.Property.Getter, p.Getter) && ReferenceEquals(p.Property.Setter, p.Setter)));
            foreach (FieldDef field in fields)
            {
                int index = field.Index, offset = field.Offset; uint token = field.Token;
                ushort attrs = field.Attrs; string name = field.Name; TypeSig sig = field.Type; TypeDef owner = field.DeclaringType;
                checks.Add(() => field.Index == index && field.Offset == offset && field.Token == token &&
                    field.Attrs == attrs && field.Name == name && ReferenceEquals(field.Type, sig) &&
                    ReferenceEquals(field.DeclaringType, owner));
            }
        }
        return () => checks.All(check => check());
    }

    internal static bool ReaderAbi(MethodAbi abi, MethodDef method, RegisterModel regs)
    {
        bool returnsVoid = method.ReturnType.IsVoid;
        int width = returnsVoid ? 0 : method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean } ? 1 :
            method.ReturnType is TypeDefSig { Definition: { IsEnum: true, EnumUnderlyingType: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } } ? 4 : -1;
        if (width < 0 || !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || abi.ReturnIsDouble || abi.ReturnCount != 1 ||
            !ReferenceEquals(abi.ReturnType, method.ReturnType) || abi.ReturnSize != width ||
            abi.Return != (returnsVoid ? ReturnKind.Void : ReturnKind.Integer) ||
            method.Parameters.Length > 1 || abi.Params.Count != method.Parameters.Length + 2)
            return false;
        bool At(AbiParam param, ParamRole role, int argument, int register, TypeSig? type, int size) =>
            param.Role == role && param.ArgumentIndex == argument && param.Pass == PassKind.Integer &&
            param.Size == size && param.Count == 1 && !param.IsDouble && !regs.IsStackPosition(param.Position) &&
            regs.IntRegisterOf(param.Position) == register && ReferenceEquals(param.Type, type);
        if (!At(abi.Params[0], ParamRole.This, -1, 0, method.DeclaringType.Sig, 8)) return false;
        if (method.Parameters is [var token] &&
            (token.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I2 } ||
             !At(abi.Params[1], ParamRole.Argument, 0, 1, token.Type, 2))) return false;
        return At(abi.Params[^1], ParamRole.MethodInfo, -1, method.Parameters.Length + 1, null, 8);
    }

    private bool FreshAbi(MethodDef method)
    {
        var layouts = new LayoutCalculator(program.Model);
        CallingConvention fresh = CallingConvention.Of(program.Model, layouts);
        return ReaderAbi(fresh.For(method, [], []), method, fresh.Regs) &&
            ReaderAbi(program.Abi.For(method, [], []), method, program.Abi.Regs);
    }

    private BodyProof? Body(MethodDef method, FieldDef? wrapper, FieldDef source, FieldDef token,
        ManagedValueReadBoundaryProof.Kind kind)
    {
        // Snapshot before using a cached core, and validate again after the full
        // path match. The cache may not turn changed native/metadata into evidence.
        if (!PublicReader(method) || !FreshAbi(method)) { Refused(method, "original-public-declaration-or-ABI"); return null; }
        if (UnusedMethodInfoInput.CaptureReadBoundaryNativeWithInitializations(program, method, out var initializationEdges,
                includeInitializations: true, stage => Refused(method, stage)) is not { } native) return null;
        if (MetadataEpoch([method], [method.DeclaringType, source.DeclaringType, source.Type.Definition!]) is not { } metadata)
        { Refused(method, "original-metadata-epoch"); return null; }
        if (pipeline.CoreBody(method) is not { } core || !ReferenceEquals(core.Method, method))
        { Refused(method, "complete-cached-core-unavailable"); return null; }
        ManagedValueReadInitialization? initialization = null;
        if (initializationEdges is [var edge] && (initialization = CalleeInitialization(core, edge)) == null)
        { Refused(method, "complete-runtime-initialization-contract", core); return null; }
        if (!ManagedValueReadBoundaryProof.MatchWithInitialization(core, wrapper, source, token, kind, out MethodDef dispatch, initialization))
        { Refused(method, "complete-read-path-contract", core); return null; }
        if (!FreshAbi(dispatch) || MetadataEpoch([dispatch], [dispatch.DeclaringType]) is not { } dispatchMetadata)
        { Refused(method, "original-interface-declaration-or-ABI"); return null; }
        bool Fresh() => native() && metadata() && dispatchMetadata() && FreshAbi(method) && FreshAbi(dispatch) &&
            ReferenceEquals(core.Method, method) &&
            ManagedValueReadBoundaryProof.MatchWithInitialization(core, wrapper, source, token, kind, out MethodDef now, initialization) &&
            ReferenceEquals(now, dispatch);
        return Fresh() ? new BodyProof { Method = method, Dispatch = dispatch, Body = core, Fresh = Fresh, Initialization = initialization } : null;
    }

    private Contract? ContractOf(TypeDef wrapper)
    {
        if (_contracts.TryGetValue(wrapper, out Contract? known)) return known?.Fresh() == true ? known : null;
        _contracts[wrapper] = null;
        if (wrapper.Fields.Where(f => !f.IsStatic).ToArray() is not [var field] ||
            field.Type is not TypeDefSig { Definition: var value } || value.IsGenericDefinition ||
            value.Fields.Where(f => !f.IsStatic).ToArray() is not [_, _]) return null;
        var layout = new LayoutCalculator(program.Model);
        if (!Arm64ManagedValueWrapper.LayoutContract(wrapper, value, field, layout.Of(wrapper.Sig), layout.Of(value.Sig)))
            return null;
        FieldDef[] sources = value.Fields.Where(f => !f.IsStatic && f.Type is TypeDefSig { Definition.IsInterface: true }).ToArray();
        FieldDef[] tokens = value.Fields.Where(f => !f.IsStatic && f.Type is PrimitiveSig { Element: Il2CppTypeEnum.I2 }).ToArray();
        if (sources is not [var source] || tokens is not [var token] ||
            source.Type.Definition!.IsGenericDefinition) return null;
        MethodDef[] getters = wrapper.Properties.Select(p => p.Getter).OfType<MethodDef>()
            .Where(m => PublicReader(m) && m.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean }).Distinct().ToArray();
        MethodDef[] readers = wrapper.Methods.Where(m => PublicReader(m) && m.ReturnType.IsVoid).ToArray();
        // Bound discovery before CoreBody: no recursively searching every method.
        if (getters is not [var getter] || readers is not [var reader] ||
            Body(getter, field, source, token, ManagedValueReadBoundaryProof.Kind.IsCompleted) is not { } completed ||
            Body(reader, field, source, token, ManagedValueReadBoundaryProof.Kind.GetResult) is not { } result ||
            MetadataEpoch([getter, reader], [wrapper, value, source.Type.Definition!]) is not { } metadata)
            return null;
        bool Fresh()
        {
            if (!metadata() || !completed.Fresh() || !result.Fresh()) return false;
            var now = new LayoutCalculator(program.Model);
            return Arm64ManagedValueWrapper.LayoutContract(wrapper, value, field, now.Of(wrapper.Sig), now.Of(value.Sig));
        }
        Contract contract = new() { Wrapper = wrapper, Value = value, Field = field, Source = source, Token = token,
            Completed = completed, Result = result, Fresh = Fresh };
        if (!contract.Fresh()) return null;
        _contracts[wrapper] = contract; return contract;
    }

    private BodyProof? StatusBody(Contract contract, MethodDef method)
    {
        var key = (method, contract.Field);
        if (_status.TryGetValue(key, out BodyProof? known)) return known?.Fresh() == true ? known : null;
        _status[key] = null;
        if (!ReferenceEquals(method.DeclaringType, contract.Value) ||
            !contract.Value.Properties.Any(p => ReferenceEquals(p.Getter, method)) ||
            Body(method, null, contract.Source, contract.Token, ManagedValueReadBoundaryProof.Kind.Status) is not { } status ||
            !ReferenceEquals(status.Dispatch, contract.Completed.Dispatch)) return null;
        _status[key] = status; return status;
    }

    private bool WrapperLocal(HExpr? expression, HMethod body, out HLocal local, out Contract contract)
    {
        local = null!; contract = null!;
        if (expression is not HLocal found || found.Variable.Type is not TypeDefSig type ||
            !ManagedValueReadBoundaryProof.Typed(found, type) || !body.Locals.Contains(found.Variable) ||
            type.Definition.IsGenericDefinition || ContractOf(type.Definition) is not { } proof ||
            AccessorFolding.IsAccessible(proof.Field, body.Method) ||
            !PointerAggregateScalars.Nameable(type, body.Method.DeclaringType)) return false;
        local = found; contract = proof; return true;
    }

    private bool Wrapped(HExpr? expression, HMethod body, out HLocal local, out Contract contract)
    {
        local = null!; contract = null!;
        return expression is HField inner && WrapperLocal(inner.Object, body, out local, out contract) &&
            ReferenceEquals(inner.Field, contract.Field) && ManagedValueReadBoundaryProof.Typed(inner, contract.Value.Sig) &&
            (inner.DeclaringType == null || ReferenceEquals(inner.DeclaringType, contract.Wrapper.Sig));
    }

    private bool SourceRead(HExpr expression, HMethod body, out HLocal local, out Contract contract)
    {
        local = null!; contract = null!;
        return expression is HField source && Wrapped(source.Object, body, out local, out contract) &&
            ReferenceEquals(source.Field, contract.Source) && ManagedValueReadBoundaryProof.Typed(source, contract.Source.Type) &&
            (source.DeclaringType == null || ReferenceEquals(source.DeclaringType, contract.Value.Sig));
    }

    private static bool TokenRead(HExpr expression, HLocal local, Contract contract) =>
        TokenFieldRead(expression, local, contract.Field, contract.Token);

    internal static bool TokenFieldRead(HExpr expression, HLocal local, FieldDef wrapper, FieldDef tokenField) =>
        ReferenceEquals(tokenField.DeclaringType.Sig, wrapper.Type) &&
        expression is HField token && ReferenceEquals(token.Field, tokenField) &&
        ManagedValueReadBoundaryProof.Typed(token, tokenField.Type) &&
        (token.DeclaringType == null || ReferenceEquals(token.DeclaringType, tokenField.DeclaringType.Sig)) &&
        token.Object is HField inner && ReferenceEquals(inner.Field, wrapper) &&
        ManagedValueReadBoundaryProof.Typed(inner, wrapper.Type) &&
        (inner.DeclaringType == null || ReferenceEquals(inner.DeclaringType, wrapper.DeclaringType.Sig)) &&
        inner.Object is HLocal actual && ReferenceEquals(actual.Variable, local.Variable) &&
        ManagedValueReadBoundaryProof.Typed(actual, wrapper.DeclaringType.Sig);

    private static HCall PublicCall(MethodDef method, HLocal local) => new()
    {
        Method = method, This = new HLocal(local.Variable) { Type = local.Variable.Type },
        Arguments = [], Type = method.ReturnType
    };

    private sealed record DirectComparison(HCompare Comparison, HCall Call, HLocal Local,
        Contract Contract, BodyProof Status);

    private DirectComparison? DirectComparisonOf(HExpr expression, HMethod method)
    {
        if (expression is not HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } comparison) return null;
        HExpr? tested = ManagedValueReadBoundaryProof.Zero(comparison.Right) ? comparison.Left :
            ManagedValueReadBoundaryProof.Zero(comparison.Left) ? comparison.Right : null;
        if (tested is not HCall { Arguments.Length: 0, MethodArguments.Length: 0, Virtual: false,
                Constrained: null, ReceiverIndependentTarget: null } call || call.Alternatives.Count != 0 ||
            !Wrapped(call.This, method, out HLocal local, out Contract contract) ||
            !ManagedValueReadBoundaryProof.Typed(call, call.Method.ReturnType) ||
            (call.DeclaringType != null && !ReferenceEquals(call.DeclaringType, contract.Value.Sig)) ||
            !InlineFolding.IsAccessible(contract.Completed.Method, method.Method) ||
            StatusBody(contract, call.Method) is not { } status || !contract.Fresh() || !status.Fresh())
            return null;
        return new(comparison, call, local, contract, status);
    }

    private static HExpr CompletedComparison(DirectComparison proof)
    {
        HCall restored = PublicCall(proof.Contract.Completed.Method, proof.Local);
        return proof.Comparison.Op == HCompareOp.Ne ? restored :
            new HUnary(HUnaryOp.LogicalNot, restored) { Type = restored.Type };
    }

    private HExpr? DirectCondition(HExpr expression, HMethod method, ref int changed)
    {
        if (DirectComparisonOf(expression, method) is not { } proof ||
            !ManagedValueReadInitialization.Same(proof.Status.Initialization, proof.Contract.Completed.Initialization))
            return null;
        (method.PutBack ??= []).Add(proof.Contract.Completed.Method);
        changed++;
        return CompletedComparison(proof);
    }

    internal static bool SingleEntrySameScope(HMethod method, HBlock guard, HBlock candidate)
    {
        if (ReferenceEquals(guard, candidate) || candidate.Scope != guard.Scope ||
            !method.Blocks.Contains(candidate) || ReferenceEquals(candidate, method.Blocks[0]) ||
            method.TryRegions.Values.Any(r => ReferenceEquals(r.Entry, candidate) || ReferenceEquals(r.HandlerEntry, candidate)))
            return false;
        if (guard.Scope >= 0)
        {
            var seen = new HashSet<int>();
            for (int scope = guard.Scope; scope >= 0;)
            {
                if (!seen.Add(scope) || !method.TryRegions.TryGetValue(scope >> 1, out HTryRegion? region) ||
                    region.Index != scope >> 1 || !method.Blocks.Contains(region.Entry) ||
                    !method.Blocks.Contains(region.HandlerEntry)) return false;
                scope = region.Outer;
            }
        }
        int incoming = 0;
        foreach (HBlock block in method.Blocks)
        {
            if (block.Statements.Count == 0) continue;
            bool enters = block.Statements[^1] switch
            {
                HJump jump => ReferenceEquals(jump.Target, candidate),
                HBranch branch => ReferenceEquals(branch.WhenTrue, candidate) || ReferenceEquals(branch.WhenFalse, candidate),
                HSwitch select => ReferenceEquals(select.Default, candidate) || select.Targets.Contains(candidate),
                _ => false
            };
            if (!enters) continue;
            if (!ReferenceEquals(block, guard)) return false;
            incoming++;
        }
        return incoming == 1;
    }

    private static bool IsolatedSource(HMethod method, HVar source, HStmt assign, HStmt branch, HStmt use)
    {
        if (source.AddressTaken || !method.Locals.Contains(source)) return false;
        var mentioning = new List<HStmt>();
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements))
        {
            bool found = false;
            if (!InlineProofTraversal.TryVisit(statement,
                    expression => found |= expression is HLocal local && ReferenceEquals(local.Variable, source))) return false;
            if (found) mentioning.Add(statement);
        }
        return mentioning.Count == 3 && mentioning.Contains(assign) && mentioning.Contains(branch) && mentioning.Contains(use);
    }



    // A retained token local may separate the source-null test from GetResult.
    // This proof describes that complete CFG only; original field provenance,
    // the selected dispatch and its complete native/typed callee proof are still
    // required by the caller before any rewrite.
    internal sealed class SplitTokenResultPath
    {
        internal required HVar Token;
        internal required HAssign TokenAssign;
        internal required HBlock CallBlock;
        internal HBlock? JoinBlock;
        internal required HStmt Effect;
        internal required HCall Call;
        internal HBranch? StatusBranch;
        internal HBlock? Completed, Pending;
    }

    internal static SplitTokenResultPath? SplitTokenResult(
        HMethod method, HBlock guard, HBlock used, HBlock empty, HVar source,
        HAssign sourceAssign, HBranch branch, HLocal wrapper, FieldDef field, FieldDef tokenField)
    {
        if (SplitTokenPrefix(method, guard, used, empty, source, sourceAssign, branch,
                wrapper, field, tokenField) is not { } prefix) return null;
        HBlock exit = ((HJump)prefix.CallBlock.Statements[^1]).Target;
        if (!ReferenceEquals(exit, empty))
        {
            if (ReferenceEquals(exit, guard) || ReferenceEquals(exit, used) ||
                !SingleEntrySameScope(method, prefix.CallBlock, exit) ||
                exit.Statements is not [HJump end] || !ReferenceEquals(end.Target, empty))
                return null;
            prefix.JoinBlock = exit;
        }
        return prefix;
    }

    // Prefix only. Its field read is a real operation, never a pure trampoline.
    // A consumer must separately prove the invocation and every outgoing route.
    internal static SplitTokenResultPath? SplitTokenPrefix(
        HMethod method, HBlock guard, HBlock used, HBlock empty, HVar source,
        HAssign sourceAssign, HBranch branch, HLocal wrapper, FieldDef field, FieldDef tokenField, bool status = false)
    {
        if (!method.Blocks.Contains(guard) || !method.Blocks.Contains(empty) ||
            ReferenceEquals(guard, empty) || ReferenceEquals(used, empty) ||
            guard.Statements.Count < 2 || !ReferenceEquals(guard.Statements[^2], sourceAssign) ||
            !ReferenceEquals(guard.Statements[^1], branch) ||
            used.Statements is not [HAssign { Target: HLocal saved } tokenAssign, HJump next] ||
            !SingleEntrySameScope(method, guard, used) ||
            !method.Locals.Contains(saved.Variable) || saved.Variable.AddressTaken ||
            !ReferenceEquals(saved.Variable.Type, tokenField.Type) ||
            !ManagedValueReadBoundaryProof.Typed(saved, tokenField.Type) ||
            !TokenFieldRead(tokenAssign.Value, wrapper, field, tokenField))
            return null;
        HBlock callBlock = next.Target;
        if (ReferenceEquals(callBlock, guard) || ReferenceEquals(callBlock, empty) ||
            !SingleEntrySameScope(method, used, callBlock)) return null;
        HStmt effect; HCall call; HBranch? statusBranch = null; HBlock? completed = null, pending = null;
        if (!status)
        {
            if (callBlock.Statements is not [HEval { Expression: HCall invoked } evaluation, HJump]) return null;
            effect = evaluation; call = invoked;
        }
        else
        {
            if (callBlock.Statements is not [HBranch { Condition: HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } test } conditional])
                return null;
            HExpr? tested = ManagedValueReadBoundaryProof.Zero(test.Right) ? test.Left :
                ManagedValueReadBoundaryProof.Zero(test.Left) ? test.Right : null;
            if (tested is not HCall invoked) return null;
            effect = conditional; call = invoked; statusBranch = conditional;
            completed = test.Op == HCompareOp.Ne ? conditional.WhenTrue : conditional.WhenFalse;
            pending = test.Op == HCompareOp.Ne ? conditional.WhenFalse : conditional.WhenTrue;
            if (ReferenceEquals(completed, pending)) return null;
        }
        if (call.This is not HLocal receiver || !ReferenceEquals(receiver.Variable, source) ||
            !ManagedValueReadBoundaryProof.Typed(receiver, source.Type) ||
            call.Arguments is not [HLocal argument] || !ReferenceEquals(argument.Variable, saved.Variable) ||
            !ManagedValueReadBoundaryProof.Typed(argument, tokenField.Type))
            return null;
        if (!IsolatedSource(method, source, sourceAssign, branch, effect)) return null;
        // Use the same closed traversal as the source check. Unknown children
        // cannot conceal a live token use that deleting this prefix would lose.
        var tokenUses = new List<HStmt>();
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements))
        {
            bool found = false;
            if (!InlineProofTraversal.TryVisit(statement,
                    expression => found |= expression is HLocal local && ReferenceEquals(local.Variable, saved.Variable))) return null;
            if (found) tokenUses.Add(statement);
        }
        if (tokenUses.Count != 2 || !tokenUses.Contains(tokenAssign) || !tokenUses.Contains(effect)) return null;
        return new() { Token = saved.Variable, TokenAssign = tokenAssign, CallBlock = callBlock,
            Effect = effect, Call = call, StatusBranch = statusBranch, Completed = completed, Pending = pending };
    }

    private Func<bool>? FinalForwarder(MethodDef method, Contract contract)
    {
        var key = (method, contract.Result.Dispatch);
        if (_forwarders.TryGetValue(key, out Func<bool>? known)) return known?.Invoke() == true ? known : null;
        _forwarders[key] = null;
        if (!Bound(program.Model, method) || method.IsStatic || !method.IsVirtual || method.IsAbstract ||
            (method.Flags & MethodDef.AccessMask) != 1 || (method.Flags & 0x20) == 0 ||
            (method.Flags & MethodDef.PInvokeImpl) != 0 || (method.ImplFlags & 0x1007) != 0 ||
            method.IsGenericDefinition || method.DeclaringType.IsGenericDefinition ||
            !ReferenceEquals(method.DeclaringType.Sig, contract.Source.Type) || !method.ReturnType.IsVoid ||
            method.Parameters is not [var argument] || !ReferenceEquals(argument.Type, contract.Token.Type) ||
            !FreshAbi(method) ||
            UnusedMethodInfoInput.CaptureReadBoundaryNative(program, method) is not { } native ||
            MetadataEpoch([method, contract.Result.Dispatch], [method.DeclaringType]) is not { } metadata ||
            pipeline.CoreBody(method) is not { } core || !ReferenceEquals(core.Method, method) ||
            !ManagedValueReadBoundaryProof.MatchFinalForwarder(core, contract.Result.Dispatch, contract.Source.Type, contract.Token.Type))
            return null;
        bool Fresh() => native() && metadata() && FreshAbi(method) && contract.Result.Fresh() &&
            ReferenceEquals(core.Method, method) &&
            ManagedValueReadBoundaryProof.MatchFinalForwarder(core, contract.Result.Dispatch, contract.Source.Type, contract.Token.Type);
        if (!Fresh()) return null;
        _forwarders[key] = Fresh; return Fresh;
    }

    private bool InterfaceSite(HCall call, HVar source, HLocal local, Contract contract, bool result, HVar? savedToken = null)
    {
        if (call.This is not HLocal receiver || !ReferenceEquals(receiver.Variable, source) ||
            !ManagedValueReadBoundaryProof.Typed(receiver, contract.Source.Type) ||
            call.Arguments is not [var argument] ||
            (savedToken == null ? !TokenRead(argument, local, contract) :
                argument is not HLocal token || !ReferenceEquals(token.Variable, savedToken) ||
                !ManagedValueReadBoundaryProof.Typed(token, contract.Token.Type))) return false;
        MethodDef dispatch = result ? contract.Result.Dispatch : contract.Completed.Dispatch;
        if (ReferenceEquals(call.Method, dispatch))
            return ManagedValueReadBoundaryProof.InterfaceCall(call, contract.Source.Type, contract.Token.Type, result);
        // The current selected final target is proved whole, not inferred from
        // an explicit-interface spelling. The null branch still guards its this.
        return result && call.Virtual && call.MethodArguments.Length == 0 && call.Constrained == null &&
            call.Alternatives.Count == 0 && call.ReceiverIndependentTarget == null &&
            (call.DeclaringType == null || ReferenceEquals(call.DeclaringType, contract.Source.Type)) &&
            ManagedValueReadBoundaryProof.Typed(call, call.Method.ReturnType) &&
            FinalForwarder(call.Method, contract) is { } forwarder && forwarder();
    }

    private int FoldDiamonds(HMethod method)
    {
        int changed = 0;
        foreach (HBlock guard in method.Blocks.ToArray())
        {
            if (!method.Blocks.Contains(guard) ||
                guard.Statements is not [.., HAssign { Target: HLocal source } assign, HBranch branch] ||
                !SourceRead(assign.Value, method, out HLocal local, out Contract contract) ||
                !ReferenceEquals(source.Variable.Type, contract.Source.Type) ||
                !ManagedValueReadBoundaryProof.Typed(source, contract.Source.Type) ||
                !ManagedValueReadBoundaryProof.NullCondition(branch.Condition, source.Variable, out bool whenNull))
                continue;
            HBlock empty = whenNull ? branch.WhenTrue : branch.WhenFalse;
            HBlock used = whenNull ? branch.WhenFalse : branch.WhenTrue;
            if (ReferenceEquals(empty, used) || ReferenceEquals(empty, guard) ||
                !method.Blocks.Contains(empty) || !SingleEntrySameScope(method, guard, used)) continue;

            ManagedValueReadRoutes? resultRoutes = null;
            if (used.Statements is [HEval { Expression: HCall result } effect, HJump exit] &&
                (ReferenceEquals(exit.Target, empty) ||
                 (resultRoutes = ManagedValueReadRoutes.Capture(program.Model, method, guard, used,
                     empty, exit.Target, null, allowCopies: false)) != null) &&
                InterfaceSite(result, source.Variable, local, contract, true) &&
                IsolatedSource(method, source.Variable, assign, branch, effect) &&
                InlineFolding.IsAccessible(contract.Result.Method, method.Method) && contract.Fresh() &&
                (resultRoutes == null || resultRoutes.Current()) &&
                CallerInitialization(method, guard, assign, contract.Result, out var resultInitialization))
            {
                ulong address = RemoveReadPrefix(guard, assign, resultInitialization);
                guard.Statements.Add(new HEval(PublicCall(contract.Result.Method, local)) { Address = address });
                guard.Statements.Add(new HJump(empty) { Address = branch.Address });
                method.Blocks.Remove(used); method.Locals.Remove(source.Variable);
                if (resultRoutes != null)
                    foreach (HBlock redundant in resultRoutes.RedundantBlocks) method.Blocks.Remove(redundant);
                (method.PutBack ??= []).Add(contract.Result.Method);
                method.Notes.Add("restored original public readonly GetResult boundary at 0x" + assign.Address.ToString("X") +
                    ": complete source-null/token/interface diamond, same EH scope, one source use" +
                    (resultRoutes == null ? "" : "; original private jump paths share one continuation"));
                changed++; continue;
            }
            SplitTokenResultPath? split = SplitTokenResult(method, guard, used, empty, source.Variable,
                assign, branch, local, contract.Field, contract.Token);
            ManagedValueReadSplitToken? splitRoutes = null;
            if (split == null && (splitRoutes = ManagedValueReadSplitToken.Capture(program.Model, method,
                    guard, used, empty, source.Variable, assign, branch, local, contract.Field, contract.Token)) != null)
                split = splitRoutes.Prefix;
            if (split != null &&
                InterfaceSite(split.Call, source.Variable, local, contract, true, split.Token) &&
                InlineFolding.IsAccessible(contract.Result.Method, method.Method) && contract.Fresh() &&
                (splitRoutes == null || splitRoutes.Current()) &&
                CallerInitialization(method, guard, assign, contract.Result, out var splitInitialization))
            {
                ulong address = RemoveReadPrefix(guard, assign, splitInitialization);
                guard.Statements.Add(new HEval(PublicCall(contract.Result.Method, local)) { Address = address });
                guard.Statements.Add(new HJump(empty) { Address = branch.Address });
                method.Blocks.Remove(used); method.Blocks.Remove(split.CallBlock);
                if (split.JoinBlock != null) method.Blocks.Remove(split.JoinBlock);
                if (splitRoutes != null)
                    foreach (HBlock redundant in splitRoutes.Routes.RedundantBlocks) method.Blocks.Remove(redundant);
                method.Locals.Remove(source.Variable); method.Locals.Remove(split.Token);
                (method.PutBack ??= []).Add(contract.Result.Method);
                method.Notes.Add("restored original public readonly GetResult boundary at 0x" + assign.Address.ToString("X") +
                    ": complete source-null/isolated-short-token/final-forwarder path, same EH scope, one interface call" +
                    (splitRoutes == null ? "" : "; original token prefix and private jump paths preserve their shared continuation"));
                changed++; continue;
            }

            // The same full public bool contract also covers a source-null path
            // followed by one interface status branch. Keep exactly one call.
            if (ManagedValueReadSplitToken.Capture(program.Model, method, guard, used, empty, source.Variable,
                    assign, branch, local, contract.Field, contract.Token, status: true) is { } splitStatus &&
                splitStatus.Prefix.Pending is { } splitPending &&
                InterfaceSite(splitStatus.Prefix.Call, source.Variable, local, contract, false, splitStatus.Prefix.Token) &&
                InlineFolding.IsAccessible(contract.Completed.Method, method.Method) && contract.Fresh() && splitStatus.Current() &&
                CallerInitialization(method, guard, assign, contract.Completed, out var splitStatusInitialization))
            {
                ulong address = RemoveReadPrefix(guard, assign, splitStatusInitialization);
                guard.Statements.Add(new HBranch(PublicCall(contract.Completed.Method, local), empty, splitPending)
                    { Address = address });
                method.Blocks.Remove(used); method.Blocks.Remove(splitStatus.Prefix.CallBlock);
                foreach (HBlock redundant in splitStatus.Routes.RedundantBlocks) method.Blocks.Remove(redundant);
                method.Locals.Remove(source.Variable); method.Locals.Remove(splitStatus.Prefix.Token);
                (method.PutBack ??= []).Add(contract.Completed.Method);
                method.Notes.Add("restored original public readonly completion boundary at 0x" + assign.Address.ToString("X") +
                    ": complete source-null/isolated-short-token/status path, same EH scope, one interface call; retained original equivalent local-copy path (" +
                    splitStatus.Routes.CopyCount + " copies) and pending continuation");
                changed++; continue;
            }
            if (used.Statements is not [HBranch statusBranch] ||
                statusBranch.Condition is not HCompare { Op: HCompareOp.Eq or HCompareOp.Ne } test)
                continue;
            HExpr? tested = ManagedValueReadBoundaryProof.Zero(test.Right) ? test.Left :
                ManagedValueReadBoundaryProof.Zero(test.Left) ? test.Right : null;
            if (tested is not HCall status || !InterfaceSite(status, source.Variable, local, contract, false) ||
                !IsolatedSource(method, source.Variable, assign, branch, statusBranch)) continue;
            HBlock completed = test.Op == HCompareOp.Ne ? statusBranch.WhenTrue : statusBranch.WhenFalse;
            HBlock pending = test.Op == HCompareOp.Ne ? statusBranch.WhenFalse : statusBranch.WhenTrue;
            ManagedValueReadRoutes? completedRoutes = null;
            if ((!ReferenceEquals(completed, empty) &&
                 (completedRoutes = ManagedValueReadRoutes.Capture(program.Model, method, guard, used,
                     empty, completed, pending, allowCopies: true)) == null) || ReferenceEquals(pending, used) ||
                ReferenceEquals(pending, guard) || !method.Blocks.Contains(pending) ||
                !InlineFolding.IsAccessible(contract.Completed.Method, method.Method) || !contract.Fresh() ||
                completedRoutes != null && !completedRoutes.Current() ||
                !CallerInitialization(method, guard, assign, contract.Completed, out var statusInitialization)) continue;
            ulong statusAddress = RemoveReadPrefix(guard, assign, statusInitialization);
            guard.Statements.Add(new HBranch(PublicCall(contract.Completed.Method, local), empty, pending)
                { Address = statusAddress });
            method.Blocks.Remove(used); method.Locals.Remove(source.Variable);
            if (completedRoutes != null)
                foreach (HBlock redundant in completedRoutes.RedundantBlocks) method.Blocks.Remove(redundant);
            (method.PutBack ??= []).Add(contract.Completed.Method);
            method.Notes.Add("restored original public readonly completion boundary at 0x" + assign.Address.ToString("X") +
                ": complete source-null/status diamond, same EH scope, one interface call" +
                (completedRoutes == null ? "" : "; retained original equivalent local-copy path (" + completedRoutes.CopyCount + " copies)"));
            changed++;
        }
        return changed;
    }

    internal int Run(HMethod method)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_MANAGED_VALUE_READ_BOUNDARY") != null ||
            program.Model.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            program.Model.Image.Format != Rewind.Binary.ImageFormat.Elf ||
            method.Method.IsGenericDefinition || method.Method.DeclaringType.IsGenericDefinition)
            return 0;
        int changed = 0;
        foreach (HBlock block in method.Blocks)
        foreach (HStmt statement in block.Statements.ToArray())
        {
            if (!block.Statements.Contains(statement)) continue;
            if (statement is HBranch branch && CaptureDirectInitialization(method, block, branch) is { } initialized &&
                initialized.TryApply())
            {
                changed++;
                continue;
            }
            EnumeratorLoops.Rewrite(statement, e => DirectCondition(e, method, ref changed));
        }
        if (changed != 0)
            method.Notes.Add("restored original public readonly completion comparisons: " + changed +
                " exact local status==0/status!=0 sites; each original evaluation retained once");
        return changed + FoldDiamonds(method);
    }
}
