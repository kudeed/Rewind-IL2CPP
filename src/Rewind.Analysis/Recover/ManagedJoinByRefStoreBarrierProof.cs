using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>Complete retained stind.ref stores to the same original managed byref argument at a join.</summary>
internal static class ManagedJoinByRefStoreBarrierProof
{
    internal sealed record Witness(ManagedStoreBarrierProof.Witness Store, HArg Pointer, ByRefSig PointerType,
        TypeSig Element, Node Parameter, ParamDef Definition, int Argument, Function Function,
        MethodDef Caller, MethodAbi Abi, HBlock Hir, Block Native, int StatementIndex, Func<bool> Current, Func<bool>? Fallthrough);

    internal static Witness? Record(Node store, HAssign assignment, HExpr binding,
        MethodDef caller, MethodAbi abi, Function function, HBlock hir, Il2CppModel model,
        LayoutCalculator layouts, MethodAbi? sourceAbi, ManagedAllocatedReferenceSourceProof.Witness? allocation,
        Func<bool> bound)
    {
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.Os != TargetOs.Android || model.Image.PointerSize != 8 ||
            !ReferenceEquals(function.Regs, RegisterModel.Arm64) ||
            caller.GenericParameters.Length != 0 || caller.DeclaringType.GenericParameters.Length != 0 ||
            store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Addr: > 0, Block: { } native } ||
            !function.Blocks.Contains(native) || !native.Nodes.Contains(store) ||
            store.In[1] is not { Type: VT.I64, Dead: false, Op: not Op.Undef } ||
            assignment.Target is not HDeref { Pointer: HArg { Type: ByRefSig pointerType } pointer, Type: { } element } ||
            !Reference(element) || !ReferenceEquals(pointerType.ElementType, element) ||
            !Pointer(caller, abi, function, pointer, out Node? parameter, out ParamDef? definition) ||
            !At(store.In[0], parameter!) || assignment.Address != store.Addr ||
            hir.Scope != native.Scope || hir.Statements.Count == 0 || !ReferenceEquals(hir.Statements[^1], assignment) ||
            ManagedStoreBarrierProof.Record(store, assignment) is not { ByRefPointer: { } } typed ||
            !SourceMatches(assignment.Value, binding) ||
            !Reference(ValueType(assignment.Value)) ||
            !(assignment.Value is HConst { Value: null } || ReferenceEquals(ValueType(assignment.Value), element))) return null;
        var checks = new List<Func<bool>> { bound,
            ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(caller) };
        var types = new HashSet<TypeSig> { pointerType, element };
        if (!Expression(assignment.Value, caller, checks, types, 0) ||
            !Expression(binding, caller, checks, types, 0) ||
            !Source(store, assignment.Value, caller, abi, sourceAbi, function, hir, allocation)) return null;
        MethodDef producerMethod = assignment.Value is HCall invocation ? invocation.Method : caller;
        Func<bool>? metadata = ManagedSingleRegisterAggregateStoreBarrierProof.CaptureMetadata(
            layouts, caller, producerMethod, caller.DeclaringType.Sig, element);
        Func<bool>? expressionMetadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, types.ToArray());
        TypeSig[] signatures = types.Concat(caller.Parameters.Select(p => p.Type)).Append(caller.ReturnType)
            .Concat(producerMethod.Parameters.Select(p => p.Type)).Append(producerMethod.ReturnType)
            .Where(t => t is not PrimitiveSig { Element: Il2CppTypeEnum.Void }).Distinct().ToArray();
        Func<bool>? extents = ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, layouts, signatures);
        var fresh = new LayoutCalculator(model) { ReuseBaseTailPadding = layouts.ReuseBaseTailPadding };
        var convention = new Aapcs64Abi(model, fresh);
        MethodAbi freshCaller = convention.For(caller, [], []);
        MethodAbi? freshSource = sourceAbi == null ? null : convention.For(producerMethod, [], []);
        if (metadata == null || expressionMetadata == null || extents == null ||
            !WholeAggregateCallArgumentProof.SameAbi(abi, freshCaller) ||
            sourceAbi != null && (freshSource == null || !WholeAggregateCallArgumentProof.SameAbi(sourceAbi, freshSource)) ||
            !MetadataStaticStoreBarrierProof.CaptureProducerGraph(store, out var graph)) return null;
        checks.Add(ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(producerMethod));
        HExpr value = assignment.Value, target = assignment.Target;
        Node address = store.In[0], source = store.In[1];
        int argument = pointer.Index, index = hir.Statements.Count - 1, scope = native.Scope;
        var parameterIndices = caller.Parameters.Select(p => (Parameter: p, p.Index)).ToArray();
        Func<bool> current = () => checks.All(check => check()) && metadata() && expressionMetadata() && extents() &&
            WholeAggregateCallArgumentProof.SameAbi(abi, freshCaller) &&
            (sourceAbi == null || freshSource != null && WholeAggregateCallArgumentProof.SameAbi(sourceAbi, freshSource)) &&
            parameterIndices.All(p => p.Parameter.Index == p.Index) &&
            graph.All(s => MetadataStaticStoreBarrierProof.ProducerUnchanged(s) &&
                (s.Node.Block == null || function.Blocks.Contains(s.Node.Block) &&
                    (s.Node.Block.Nodes.Contains(s.Node) || s.Node.Block.Phis.Contains(s.Node)))) &&
            ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, value) &&
            target is HDeref d && ReferenceEquals(d.Pointer, pointer) && ReferenceEquals(d.Type, element) &&
            pointer.Index == argument && ReferenceEquals(pointer.Type, pointerType) &&
            ReferenceEquals(store.Block, native) && ReferenceEquals(store.In[0], address) && ReferenceEquals(store.In[1], source) &&
            assignment.Address == store.Addr && native.Scope == scope && hir.Scope == scope &&
            hir.Statements.Count > index && ReferenceEquals(hir.Statements[index], assignment) &&
            Source(store, value, caller, abi, sourceAbi, function, hir, allocation);
        var result = new Witness(typed, pointer, pointerType, element, parameter!, definition!, argument,
            function, caller, abi, hir, native, index, current,
            ManagedJoinReferenceStoreFallthrough.Capture(store, function, model.Image));
        return Valid(result) ? result : null;
    }

    internal static bool CanElide(Node call, Node? address, HBlock current, Function function,
        IReadOnlyDictionary<Block, HBlock> hirBlocks, IReadOnlyDictionary<Node, Witness> stores,
        bool managedVoid, Func<Node, bool> used)
    {
        if (call is not { Dead: false, Type: VT.None, Addr: > 0, Block: { } join,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            call.Op is not (Op.Call or Op.TailCall) || call.Op == Op.TailCall && !managedVoid ||
            address == null || call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !function.Blocks.Contains(join) || ReferenceEquals(function.Entry, join) ||
            function.Blocks.Distinct().Count() != function.Blocks.Count ||
            !hirBlocks.TryGetValue(join, out HBlock? currentBlock) || !ReferenceEquals(currentBlock, current) ||
            current.Statements.Count != 0 || current.Scope != join.Scope || !Scope(function, join.Scope) ||
            join.Phis.Any(n => !n.Dead)) return false;
        int at = join.Nodes.IndexOf(call);
        if (at < 0 || join.Nodes.Take(at).Any(n => !n.Dead && n.IsEffect)) return false;
        foreach (Node node in function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        Block[] incoming = function.Blocks.Where(b => b.Succs.Contains(join)).ToArray();
        if (incoming.Length != 2 || join.Preds.Count != 2 || join.Preds.Distinct().Count() != 2 ||
            !incoming.All(join.Preds.Contains)) return false;
        Witness? first = null;
        foreach (Block block in incoming)
        {
            if (ReferenceEquals(block, join) || block.Scope != join.Scope || block.Succs.Count != 1 ||
                !ReferenceEquals(block.Succs[0], join) || block.Phis.Any(n => !n.Dead) ||
                block.Terminator is not { Op: Op.Jump, Type: VT.None, Aux: null, Dead: false, In.Length: 0, Addr: > 0 } jump ||
                !ReferenceEquals(jump.Block, block)) return false;
            Node[] effects = block.Nodes.Where(n => !n.Dead && n.IsEffect).ToArray();
            if (effects.Length < 2 || !ReferenceEquals(effects[^1], jump) ||
                !stores.TryGetValue(effects[^2], out Witness? proof) || !Valid(proof) ||
                !ReferenceEquals(proof.Function, function) || !ReferenceEquals(proof.Native, block) ||
                !(proof.Store.Store.Addr < jump.Addr ||
                    proof.Store.Store.Addr == jump.Addr && proof.Fallthrough?.Invoke() == true) ||
                !hirBlocks.TryGetValue(block, out HBlock? hir) ||
                !ReferenceEquals(hir, proof.Hir) || hir.Scope != join.Scope ||
                hir.Statements.Count != proof.StatementIndex + 2 || !ReferenceEquals(hir.Statements[^2], proof.Store.Assignment) ||
                hir.Statements[^1] is not HJump target || !ReferenceEquals(target.Target, current) || target.Address != jump.Addr) return false;
            if (first is { } previous && (!ReferenceEquals(proof.Caller, previous.Caller) ||
                !ReferenceEquals(proof.Parameter, previous.Parameter) || !ReferenceEquals(proof.Definition, previous.Definition) ||
                !ReferenceEquals(proof.PointerType, previous.PointerType) || !ReferenceEquals(proof.Element, previous.Element) ||
                proof.Argument != previous.Argument)) return false;
            first ??= proof;
        }
        return first != null && At(address, first.Parameter);
    }

    private static bool Valid(Witness p) => p.Current() && p.Function.Blocks.Contains(p.Native) &&
        p.Native.Nodes.Contains(p.Store.Store) && p.Store.Store is { Op: Op.Store, Type: VT.None, Dead: false, Aux: null } &&
        p.Store.StoredValue is { Type: VT.I64, Dead: false, Op: not Op.Undef } &&
        ReferenceEquals(p.PointerType.ElementType, p.Element) && Reference(p.Element) &&
        Pointer(p.Caller, p.Abi, p.Function, p.Pointer, out Node? parameter, out ParamDef? definition) &&
        ReferenceEquals(parameter, p.Parameter) && ReferenceEquals(definition, p.Definition) &&
        At(p.Store.Address, p.Parameter) &&
        ManagedStoreBarrierProof.Record(p.Store.Store, p.Store.Assignment) is { ByRefPointer: { } pointer } &&
        ReferenceEquals(pointer, p.Pointer);

    private static bool Pointer(MethodDef method, MethodAbi abi, Function function, HArg pointer,
        out Node? parameter, out ParamDef? definition)
    {
        parameter = null; definition = null;
        if (pointer.Index < 0 || pointer.Index >= method.Parameters.Length ||
            pointer.Type is not ByRefSig type || !Reference(type.ElementType) ||
            !ReferenceEquals(method.Parameters[pointer.Index].Type, type) ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer) return false;
        AbiParam[] matches = abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == pointer.Index).ToArray();
        if (matches.Length != 1 || matches[0] is not { Pass: PassKind.Integer, Size: 8, Count: 1, Position: >= 0 and < 8 } part ||
            !ReferenceEquals(part.Type, type) || !function.Params.TryGetValue(part.Position, out Node? native) ||
            native is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } || native.Imm != part.Position) return false;
        definition = method.Parameters[pointer.Index]; parameter = native; return true;
    }

    private static bool Source(Node store, HExpr value, MethodDef caller, MethodAbi callerAbi, MethodAbi? sourceAbi,
        Function function, HBlock hir, ManagedAllocatedReferenceSourceProof.Witness? allocation)
    {
        Node source = store.In[1]; Block block = store.Block!;
        if (allocation != null)
            return sourceAbi == null && ReferenceEquals(allocation.Store, store) &&
                ReferenceEquals(allocation.Assignment.Value, value) && ManagedAllocatedReferenceSourceProof.Valid(allocation, hir);
        if (value is HCall call)
        {
            if (sourceAbi is not { Known: true, Return: ReturnKind.Integer, ReturnSize: 8, ReturnCount: 1,
                    UsesFullySharedRuntime: false, UsesFullySharedReturnBuffer: false, ReturnBuffer: null } ||
                !ReferenceEquals(sourceAbi.ReturnType, call.Type) || call.Virtual || call.Constrained != null ||
                call.ReceiverIndependentTarget != null || call.Alternatives.Count != 0 ||
                call.Method.GenericParameters.Length != 0 || call.Method.DeclaringType.GenericParameters.Length != 0 ||
                call.MethodArguments.Length != 0 || call.Arguments.Length != call.Method.Parameters.Length ||
                !ReferenceEquals(call.Method.ReturnType, call.Type) || call.Method.IsStatic != (call.This == null) ||
                source is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1, Aux: null } ||
                source.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false } producer ||
                !ReferenceEquals(source.Block, block) || !ReferenceEquals(producer.Block, block) ||
                !WholeAggregateCallArgumentProof.DirectMethod(producer, call.Method)) return false;
            return BeforeWithoutEffect(producer, store, block);
        }
        if (sourceAbi != null) return false;
        return value switch
        {
            HConst { Value: null } => source is { Op: Op.Const, Aux: null, In.Length: 0, UImm: 0 },
            HConst { Value: string } => source is { Op: Op.SlotValue, Aux: null, In.Length: 0 },
            HArg arg => arg.Index >= 0 && arg.Index < caller.Parameters.Length &&
                ReferenceEquals(arg.Type, caller.Parameters[arg.Index].Type) &&
                callerAbi.Params.Any(p => p.Role == ParamRole.Argument && p.ArgumentIndex == arg.Index &&
                    p is { Pass: PassKind.Integer, Size: 8, Count: 1, Position: >= 0 and < 8 } &&
                    function.Params.TryGetValue(p.Position, out Node? native) && ReferenceEquals(native, source)),
            HLocal { Variable.AddressTaken: false } => true,
            HLocal => source is { Op: Op.Load, Aux: null, In.Length: 1 } && BeforeWithoutEffect(source, store, block),
            HDeref { Pointer: HArg pointer } dereference =>
                Pointer(caller, callerAbi, function, pointer, out Node? native, out _) &&
                pointer.Type is ByRefSig byref && ReferenceEquals(byref.ElementType, dereference.Type) &&
                source is { Op: Op.Load, Aux: null, In.Length: 1 } &&
                At(source.In[0], native!) && BeforeWithoutEffect(source, store, block),
            _ => false,
        };
    }

    private static bool BeforeWithoutEffect(Node first, Node last, Block block)
    {
        if (!ReferenceEquals(first.Block, block) || !ReferenceEquals(last.Block, block) || first.Addr == 0 || first.Addr >= last.Addr) return false;
        int a = block.Nodes.IndexOf(first), b = block.Nodes.IndexOf(last);
        return a >= 0 && b > a && !block.Nodes.Skip(a + 1).Take(b - a - 1).Any(n => !n.Dead && n.IsEffect);
    }

    private static bool Expression(HExpr expression, MethodDef caller, List<Func<bool>> checks, HashSet<TypeSig> types, int depth)
    {
        if (depth >= 12 || checks.Count >= 128 || ValueType(expression) is not { ContainsGenericParameter: false } type) return false;
        types.Add(type); TypeSig? annotation = expression.Type;
        checks.Add(() => ReferenceEquals(expression.Type, annotation));
        switch (expression)
        {
            case HConst constant:
                object? value = constant.Value; checks.Add(() => Equals(constant.Value, value)); return true;
            case HArg argument:
                int index = argument.Index;
                if (index < -1 || index >= caller.Parameters.Length ||
                    index == -1 && !ReferenceEquals(type, caller.DeclaringType.Sig) ||
                    index >= 0 && !ReferenceEquals(type, caller.Parameters[index].Type)) return false;
                checks.Add(() => argument.Index == index); return true;
            case HLocal local:
                HVar variable = local.Variable; TypeSig declared = variable.Type; bool taken = variable.AddressTaken;
                if (!ReferenceEquals(type, declared)) return false;
                checks.Add(() => ReferenceEquals(local.Variable, variable) && ReferenceEquals(variable.Type, declared) &&
                    variable.AddressTaken == taken); return true;
            case HDeref dereference:
                HExpr pointer = dereference.Pointer;
                if (ValueType(pointer) is not ByRefSig byref || !ReferenceEquals(byref.ElementType, type)) return false;
                checks.Add(() => ReferenceEquals(dereference.Pointer, pointer));
                return Expression(pointer, caller, checks, types, depth + 1);
            case HAddressOf address:
                HExpr target = address.Target;
                checks.Add(() => ReferenceEquals(address.Target, target));
                return Expression(target, caller, checks, types, depth + 1);
            case HTypeExpr typed when typed.Op is HTypeOp.Box or HTypeOp.CastClass or HTypeOp.IsInst:
                HTypeOp operation = typed.Op; TypeSig castType = typed.Target; HExpr? operand = typed.Operand;
                if (operand == null || castType.ContainsGenericParameter) return false;
                types.Add(castType);
                checks.Add(() => typed.Op == operation && ReferenceEquals(typed.Target, castType) && ReferenceEquals(typed.Operand, operand));
                return Expression(operand, caller, checks, types, depth + 1);
            case HCall call when depth == 0 && call.Method != null:
                MethodDef method = call.Method; TypeSig? owner = call.DeclaringType;
                HExpr? receiver = call.This; HExpr[] arguments = call.Arguments.ToArray();
                TypeSig[] generic = call.MethodArguments.ToArray(); bool virtualCall = call.Virtual;
                TypeSig? constrained = call.Constrained; MethodDef? independent = call.ReceiverIndependentTarget;
                MethodDef[] alternatives = call.Alternatives.ToArray();
                checks.Add(() => ReferenceEquals(call.Method, method) && ReferenceEquals(call.DeclaringType, owner) &&
                    ReferenceEquals(call.This, receiver) && call.Arguments.SequenceEqual(arguments) &&
                    call.MethodArguments.SequenceEqual(generic) && call.Virtual == virtualCall &&
                    ReferenceEquals(call.Constrained, constrained) && ReferenceEquals(call.ReceiverIndependentTarget, independent) &&
                    call.Alternatives.SequenceEqual(alternatives));
                if (owner != null) types.Add(owner);
                return (receiver == null || Expression(receiver, caller, checks, types, depth + 1)) &&
                    arguments.All(a => Expression(a, caller, checks, types, depth + 1));
            default: return false;
        }
    }

    private static TypeSig? ValueType(HExpr value) => value.Type ?? (value as HLocal)?.Variable.Type;
    private static bool Reference(TypeSig? type) => type != null && !type.ContainsGenericParameter &&
        ManagedRetainedReferenceStoreBarrierProof.ReferenceType(type);
    private static bool SourceMatches(HExpr value, HExpr binding) =>
        ReferenceEquals(value, binding) || value is HLocal a && binding is HLocal b &&
        ReferenceEquals(a.Variable, b.Variable) && ReferenceEquals(ValueType(a), ValueType(b)) ||
        value is HArg x && binding is HArg y && x.Index == y.Index && ReferenceEquals(x.Type, y.Type) ||
        value is HConst { Value: null } && binding is HConst { Value: null };

    private static bool At(Node address, Node parameter)
    {
        for (int depth = 0; depth < 8; depth++)
        {
            if (ReferenceEquals(address, parameter)) return !address.Dead && address.Type == VT.I64;
            if (address is not { Dead: false, Type: VT.I64, Aux: null, In.Length: 2 } ||
                address.Op is not (Op.Add or Op.Sub) ||
                address.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, UImm: 0 }) return false;
            address = address.In[0];
        }
        return false;
    }
    private static bool Scope(Function function, int scope)
    {
        var seen = new HashSet<int>();
        for (int depth = 0; scope != -1; depth++)
        {
            if (depth >= 16 || scope < 0 || scope / 2 >= function.TryRegions.Count || !seen.Add(scope)) return false;
            TryRegionInfo region = function.TryRegions[scope / 2];
            if (region.Index != scope / 2) return false;
            scope = region.Outer;
        }
        return true;
    }
}
