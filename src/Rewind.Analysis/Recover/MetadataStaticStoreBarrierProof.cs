using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained static reference assignment, followed only by re-reading the same
/// immutable metadata path before a proved mark-only barrier. This observes the
/// normalized method; it never removes an initializer, guard or control-flow edge.
/// </summary>
internal static class MetadataStaticStoreBarrierProof
{
    internal sealed record NativeShape(Op Op, VT Type, long Immediate, object? Auxiliary,
        Node[] Inputs, Block? Block, ulong Address);
    internal sealed record Step(Node Load, NativeShape Shape, int Offset, string Role, string Identity);
    internal sealed record Path(Node Root, NativeShape RootShape, string RootIdentity,
        Step[] Steps, TypeSig Owner, int FieldOffset);
    internal sealed record CallShape(ulong Target, bool Indirect, string? Intrinsic, bool NoReturn, ArgSlot[] Slots);
    internal sealed record ProducerNode(Node Node, NativeShape Shape, CallShape? Call);
    internal sealed record Source(HExpr Expression, TypeSig Type, HVar? Variable, int Argument,
        MethodDef? Method, TypeSig? DeclaringType, TypeSig[] MethodArguments, HExpr? Receiver,
        HExpr[] Arguments, bool Virtual, TypeSig? Constrained, MethodDef? ReceiverIndependentTarget, object? Constant);
    internal sealed record Witness(Node Store, NativeShape StoreShape, Node Address, Node StoredValue,
        NativeShape ValueShape, HAssign Assignment, HField Target, HExpr Value, HExpr ValueBinding,
        FieldDef Field, TypeSig Owner, TypeSig FieldType, Path StoredPath, Source Source,
        MethodAbi? SourceCallAbi, ProducerNode[] ProducerGraph,
        LayoutCalculator Layouts, SigFactory Sigs, Function Function, Cfg Cfg)
    {
        internal ManagedAllocatedReferenceSourceProof.Witness? AllocatedSource { get; init; }
    }

    internal static Witness? Record(Node store, HAssign assignment, HExpr valueBinding, Path path,
        MethodAbi? sourceCallAbi, LayoutCalculator layouts, SigFactory sigs, Function function, Cfg cfg,
        ManagedAllocatedReferenceSourceProof.Witness? allocatedSource = null)
    {
        if (store.In.Length != 2 || assignment.Target is not HField { Object: null, Type: { } type } target ||
            !Same(target.DeclaringType, path.Owner) ||
            !ReferenceConstrainedStaticLayout.TryField(path.Owner, target.Field, type, path.FieldOffset, layouts, sigs) ||
            !CaptureSource(assignment.Value, sigs, out Source? source) ||
            !CaptureProducer(store.In[1], assignment.Value, out ProducerNode[] producer)) return null;
        var proof = new Witness(store, Capture(store), store.In[0], store.In[1], Capture(store.In[1]),
            assignment, target, assignment.Value, valueBinding, target.Field, path.Owner, type, path, source!,
            sourceCallAbi, producer, layouts, sigs, function, cfg) { AllocatedSource = allocatedSource };
        return Validate(proof, out _) ? proof : null;
    }

    internal static bool CanElide(Witness? p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used, Func<Node, Path?> capturePath)
    {
        if (p == null || address == null || !Validate(p, out Block? block) ||
            p.AllocatedSource is { } allocated && !ManagedAllocatedReferenceSourceProof.Valid(allocated, current) ||
            current.Statements.Count == 0 || !ReferenceEquals(current.Statements[^1], p.Assignment) ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid) return false;
        foreach (Node node in p.Function.Blocks.SelectMany(b => b.Nodes))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node))
                return false;
        Path? stored = capturePath(p.Address), marked = capturePath(address);
        if (stored == null || marked == null || !SameRecordedPath(p.StoredPath, stored) ||
            !SameLogicalPath(stored, marked) || !Before(marked, call, p.Function, p.Cfg)) return false;
        int before = block!.Nodes.IndexOf(p.Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        var reloads = marked.Steps.Select(step => step.Load).ToHashSet();
        // These loads are not arbitrary repeated memory reads. The builder has
        // established each metadata role from the exact MethodInfo/TypeInfo root.
        // A surviving initializer, read of a field, store, atomic or edge stops us.
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect && !reloads.Contains(block.Nodes[i])) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block)
    {
        block = null;
        if (p.AllocatedSource is { } allocated &&
                (!ReferenceEquals(allocated.Store, p.Store) || !ReferenceEquals(allocated.Assignment, p.Assignment) ||
                 !ManagedAllocatedReferenceSourceProof.Valid(allocated)) ||
            p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Block: { } native } ||
            !p.Function.Blocks.Contains(native) || !native.Nodes.Contains(p.Store) ||
            !Unchanged(p.Store, p.StoreShape) || !ReferenceEquals(p.Store.In[0], p.Address) ||
            !ReferenceEquals(p.Store.In[1], p.StoredValue) || !Unchanged(p.StoredValue, p.ValueShape) ||
            p.Address.Type != VT.I64 || p.StoredValue.Type != VT.I64 || p.StoredValue.Dead || p.StoredValue.Op == Op.Undef ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Value) ||
            p.Assignment.Address != p.Store.Addr || p.Target.Object != null || !ReferenceEquals(p.Target.Field, p.Field) ||
            !Same(p.Target.Type, p.FieldType) || !Same(p.Target.DeclaringType, p.Owner) ||
            !Same(p.StoredPath.Owner, p.Owner) ||
            !ReferenceConstrainedStaticLayout.TryField(p.Owner, p.Field, p.FieldType, p.StoredPath.FieldOffset, p.Layouts, p.Sigs) ||
            !ManagedRetainedReferenceStoreBarrierProof.SameExpression(p.Value, p.ValueBinding) ||
            !CaptureSource(p.Value, p.Sigs, out Source? source) || !SameSource(p.Source, source!) ||
            !(p.Value is HConst { Value: null } ? p.StoredValue is { Op: Op.Const, In.Length: 0, UImm: 0 } :
                Same(p.Value.Type, p.FieldType)) || !Producer(p, native) ||
            !Before(p.StoredPath, p.Store, p.Function, p.Cfg)) return false;
        block = native;
        return true;
    }

    private static bool Before(Path path, Node consumer, Function function, Cfg cfg)
    {
        if (path.Steps.Length is < 1 or > 12 || consumer.Block is not { } target ||
            !Unchanged(path.Root, path.RootShape) || path.Root.Dead) return false;
        Node? previous = path.Root.Op == Op.Load ? path.Root : null;
        foreach (Step step in path.Steps)
        {
            Node load = step.Load;
            if (load is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1, Block: { } at } ||
                !Unchanged(load, step.Shape) || !function.Blocks.Contains(at) || !at.Nodes.Contains(load) ||
                !Precedes(load, consumer, cfg) || previous != null && !Precedes(previous, load, cfg)) return false;
            previous = load;
        }
        return cfg.IsReachable(target);
    }

    private static bool Precedes(Node first, Node second, Cfg cfg) =>
        first.Block is { } before && second.Block is { } after &&
        (ReferenceEquals(before, after) ? before.Nodes.IndexOf(first) >= 0 && before.Nodes.IndexOf(first) < before.Nodes.IndexOf(second) :
            cfg.IsReachable(before) && cfg.IsReachable(after) && cfg.Dominates(before, after));

    private static bool SameLogicalPath(Path first, Path second)
    {
        bool root = ReferenceEquals(first.Root, second.Root) ||
            first.Root is { Op: Op.SlotValue, Type: VT.I64, In.Length: 0 } &&
            second.Root is { Op: Op.SlotValue, Type: VT.I64, In.Length: 0 } && first.Root.UImm == second.Root.UImm;
        if (!root || first.RootIdentity != second.RootIdentity || !Same(first.Owner, second.Owner) ||
            first.FieldOffset != second.FieldOffset || first.Steps.Length != second.Steps.Length) return false;
        for (int i = 0; i < first.Steps.Length; i++)
            if (first.Steps[i].Offset != second.Steps[i].Offset || first.Steps[i].Role != second.Steps[i].Role ||
                first.Steps[i].Identity != second.Steps[i].Identity) return false;
        return true;
    }

    private static bool SameRecordedPath(Path saved, Path current) => SameLogicalPath(saved, current) &&
        ReferenceEquals(saved.Root, current.Root) && saved.Steps.Zip(current.Steps)
            .All(pair => ReferenceEquals(pair.First.Load, pair.Second.Load) && Unchanged(pair.First.Load, pair.First.Shape));

    private static bool Producer(Witness p, Block block)
    {
        if (p.Value is HCall)
        {
            if (p.StoredValue is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } projection ||
                projection.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false } producer ||
                !ReferenceEquals(projection.Block, block) || !ReferenceEquals(producer.Block, block) ||
                producer.Aux is not CallInfo { Intrinsic: null, NoReturn: false } ||
                p.ProducerGraph.Length == 0 || !ReferenceEquals(p.ProducerGraph[0].Node, producer) ||
                !p.ProducerGraph.All(ProducerUnchanged) ||
                !IntegerReferenceReturn(p.SourceCallAbi, (HCall)p.Value)) return false;
            return block.Nodes.IndexOf(producer) >= 0 && block.Nodes.IndexOf(producer) < block.Nodes.IndexOf(p.Store);
        }
        return p.SourceCallAbi == null && p.ProducerGraph.Length == 0 && (p.Value switch
        {
            HArg or HLocal => true,
            HConst { Value: null } => p.StoredValue is { Op: Op.Const, In.Length: 0, UImm: 0 },
            HConst { Value: string } => p.StoredValue is { Op: Op.SlotValue, In.Length: 0 },
            _ => false,
        });
    }

    private static bool CaptureProducer(Node value, HExpr managed, out ProducerNode[] snapshots)
    {
        snapshots = [];
        if (managed is not HCall) return true;
        if (value is not { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } ||
            value.In[0] is not { Op: Op.Call, Aux: CallInfo }) return false;
        return CaptureProducerGraph(value.In[0], out snapshots);
    }

    internal static bool CaptureProducerGraph(Node producer, out ProducerNode[] snapshots)
    {
        snapshots = [];
        var saved = new List<ProducerNode>(); var seen = new HashSet<Node>();
        bool Visit(Node node)
        {
            if (seen.Contains(node)) return true;
            if (seen.Count >= 128 || node.Dead || node.Aux != null && node.Aux is not CallInfo) return false;
            seen.Add(node);
            CallShape? call = node.Aux is CallInfo info
                ? new(info.Target, info.Indirect, info.Intrinsic, info.NoReturn, info.Slots.ToArray()) : null;
            saved.Add(new(node, Capture(node), call));
            return node.In.All(Visit);
        }
        if (!Visit(producer)) return false;
        snapshots = saved.ToArray();
        return true;
    }

    internal static bool ProducerUnchanged(ProducerNode saved)
    {
        if (saved.Node.Dead || !Unchanged(saved.Node, saved.Shape)) return false;
        if (saved.Call is not { } call) return saved.Node.Aux == null;
        return saved.Node.Aux is CallInfo info && info.Target == call.Target && info.Indirect == call.Indirect &&
            info.Intrinsic == call.Intrinsic && info.NoReturn == call.NoReturn && info.Slots.SequenceEqual(call.Slots);
    }

    private static bool IntegerReferenceReturn(MethodAbi? abi, HCall call)
    {
        if (abi is not { Return: ReturnKind.Integer, ReturnSize: 8, ReturnCount: 1,
            UsesFullySharedRuntime: false, UsesFullySharedReturnBuffer: false } ||
            abi.ReturnBuffer != null || !Same(abi.ReturnType, call.Type)) return false;
        if (abi.Known) return true;
        // Aapcs64Abi deliberately calls every bare T unknown. For a parameterless
        // static factory the only uncertainty is its return: an actual class
        // constraint proves this T is one x0 reference, without changing the ABI
        // classifier or trusting the shared-code ReferenceParameters set.
        return call.Type is GenericParamSig && ReferenceConstrainedStaticLayout.Reference(call.Type) &&
            call.Method is { IsStatic: true, Parameters.Length: 0 } && call.This == null &&
            call.Arguments.Length == 0 && abi.Params.Count == 1 &&
            abi.Params[0] is { Role: ParamRole.MethodInfo, Pass: PassKind.Integer, Position: 0, Size: 8, Count: 1 };
    }

    private static bool CaptureSource(HExpr value, SigFactory sigs, out Source? source)
    {
        source = null;
        if (value.Type is not { } type || !ReferenceConstrainedStaticLayout.Reference(type)) return false;
        switch (value)
        {
            case HArg argument:
                source = new(value, type, null, argument.Index, null, null, [], null, [], false, null, null, null); return true;
            case HLocal local when Same(type, local.Variable.Type):
                source = new(value, type, local.Variable, 0, null, null, [], null, [], false, null, null, null); return true;
            case HConst constant when constant.Value == null || constant.Value is string &&
                type is PrimitiveSig { Element: Rewind.Runtime.Il2CppTypeEnum.String }:
                source = new(value, type, null, 0, null, null, [], null, [], false, null, null, constant.Value); return true;
            case HCall call when call.Method != null && call.Alternatives.Count == 0:
            {
                TypeSig owner = call.DeclaringType ?? call.Method.DeclaringType.Sig;
                if (!ParametricReferenceFieldLayout.OwnerSignature(owner) ||
                    owner.Definition is not { } definition || !ReferenceEquals(definition, call.Method.DeclaringType) ||
                    definition.GenericParameters.Length != 0 && owner is not GenericInstSig ||
                    call.Arguments.Length != call.Method.Parameters.Length ||
                    call.MethodArguments.Length != call.Method.GenericParameters.Length ||
                    call.MethodArguments.Any(a => !ParametricReferenceFieldLayout.Signature(a)) ||
                    !Same(sigs.Substitute(call.Method.ReturnType, owner is GenericInstSig generic ? generic.Arguments : [],
                        call.MethodArguments), type)) return false;
                source = new(value, type, null, 0, call.Method, call.DeclaringType, call.MethodArguments.ToArray(),
                    call.This, call.Arguments.ToArray(), call.Virtual, call.Constrained, call.ReceiverIndependentTarget, null);
                return true;
            }
            default: return false;
        }
    }

    private static bool SameSource(Source first, Source second) =>
        (first with { MethodArguments = null!, Arguments = null! }) ==
            (second with { MethodArguments = null!, Arguments = null! }) &&
        first.MethodArguments.SequenceEqual(second.MethodArguments) && first.Arguments.SequenceEqual(second.Arguments);
    internal static NativeShape Capture(Node node) => new(node.Op, node.Type, node.Imm, node.Aux, node.In.ToArray(), node.Block, node.Addr);
    internal static bool Unchanged(Node node, NativeShape shape) => node.Op == shape.Op && node.Type == shape.Type &&
        node.Imm == shape.Immediate && ReferenceEquals(node.Aux, shape.Auxiliary) &&
        ReferenceEquals(node.Block, shape.Block) && node.Addr == shape.Address && node.In.SequenceEqual(shape.Inputs);
    private static bool Same(TypeSig? first, TypeSig? second) =>
        first != null && second != null && first.Key == second.Key;
}
