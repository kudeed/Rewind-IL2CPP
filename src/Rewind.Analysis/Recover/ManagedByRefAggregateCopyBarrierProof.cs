using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;
using Lane = Rewind.Analysis.Recover.ManagedAggregateCopyBarrierProof.Lane;
using StaticPath = Rewind.Analysis.Recover.MetadataStaticStoreBarrierProof.Path;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A complete, already retained copy of a closed value into an original managed
/// byref performs the reference write itself. Native vector copies are represented
/// as two integer loads/stores. Neither a partial copy nor a pointer annotation
/// establishes this contract. This rule observes the original static source and
/// its existing snapshot; it does not create stores or change ABI classifications.
/// </summary>
internal static class ManagedByRefAggregateCopyBarrierProof
{
    private sealed record Native(Node Node, MetadataStaticStoreBarrierProof.NativeShape Shape);

    internal sealed class Witness
    {
        internal required Function Function;
        internal required HBlock Hir;
        internal required HAssign Assignment;
        internal required HDeref Target;
        internal required HArg Pointer;
        internal required HField Source;
        internal HAssign? Snapshot;
        internal Lane[] FieldLanes = [];
        internal required HExpr Value;
        internal required Node Destination;
        internal required Node[] Stores, Loads;
        internal required MethodDef Caller;
        internal required MethodAbi Abi;
        internal required TypeSig Type;
        internal required int Size;
        internal required int[] ReferenceOffsets;
        internal required LayoutCalculator Layouts;
        internal required SigFactory Sigs;
        internal required Func<bool> Bound, MetadataUnchanged;
        private Native[] _native = [];
        private HStmt[] _statements = [];
        private FieldDef? _field;
        private TypeSig? _declaring, _pointerType;
        private HVar? _variable;
        private HExpr? _snapshotTarget, _snapshotValue;
        private int _argument;
        private AbiParam[] _parameters = [];
        private ParamDef[] _declarations = [];
        private TypeSig[] _parameterTypes = [];
        private uint _callerFlags;
        private TypeSig? _returnType;
        private FieldDef[] _sourceFields = [];
        private Func<bool>[] _sourceFieldChecks = [];

        internal void Freeze(IEnumerable<Node> nodes)
        {
            _native = nodes.Distinct().Select(n => new Native(n, MetadataStaticStoreBarrierProof.Capture(n))).ToArray();
            _statements = Hir.Statements.ToArray();
            _field = Source.Field; _declaring = Source.DeclaringType;
            _argument = Pointer.Index; _pointerType = Pointer.Type;
            _variable = (Value as HLocal)?.Variable;
            _snapshotTarget = Snapshot?.Target; _snapshotValue = Snapshot?.Value;
            _parameters = Abi.Params.ToArray(); _declarations = Caller.Parameters.ToArray();
            _parameterTypes = Caller.Parameters.Select(p => p.Type).ToArray();
            _callerFlags = Caller.Flags; _returnType = Caller.ReturnType;
            _sourceFields = Source.Field.DeclaringType.Fields.ToArray();
            _sourceFieldChecks = _sourceFields.Select(field =>
            {
                int offset = field.Offset; var attributes = field.Attrs; var type = field.Type; var owner = field.DeclaringType;
                return (Func<bool>)(() => field.Offset == offset && field.Attrs == attributes &&
                    field.Type == type && ReferenceEquals(field.DeclaringType, owner));
            }).ToArray();
        }

        internal bool Unchanged() => _native.All(n =>
            !n.Node.Dead && n.Node.Op == n.Shape.Op && n.Node.Type == n.Shape.Type &&
            n.Node.Imm == n.Shape.Immediate && ReferenceEquals(n.Node.Aux, n.Shape.Auxiliary) &&
            ReferenceEquals(n.Node.Block, n.Shape.Block) && n.Node.Addr == n.Shape.Address &&
            n.Node.In.SequenceEqual(n.Shape.Inputs)) &&
            Hir.Statements.SequenceEqual(_statements) &&
            (FieldLanes.Length != 0 || ReferenceEquals(Assignment.Target, Target)) && ReferenceEquals(Target.Pointer, Pointer) &&
            ReferenceEquals(Assignment.Value, Value) && Pointer.Index == _argument && Pointer.Type == _pointerType &&
            Source.Object == null && ReferenceEquals(Source.Field, _field) && Source.DeclaringType == _declaring &&
            ReferenceEquals((Value as HLocal)?.Variable, _variable) &&
            (Snapshot == null || ReferenceEquals(Snapshot.Target, _snapshotTarget) &&
                ReferenceEquals(Snapshot.Value, _snapshotValue)) &&
            Abi.Params.SequenceEqual(_parameters) && Caller.Parameters.SequenceEqual(_declarations) &&
            Caller.Parameters.Select(p => p.Type).SequenceEqual(_parameterTypes) && Caller.Flags == _callerFlags &&
            Caller.ReturnType == _returnType && Source.Field.DeclaringType.Fields.SequenceEqual(_sourceFields) &&
            _sourceFieldChecks.All(check => check());
    }

    internal static Witness? Record(Function function, HBlock hir, HAssign assignment,
        HField source, HAssign? snapshot, Node destination, Node[] stores,
        MethodDef caller, MethodAbi abi, LayoutCalculator layouts, SigFactory sigs,
        Func<Node, StaticPath?> capturePath, Func<bool> bound)
    {
        if (assignment.Target is not HDeref { Pointer: HArg pointer, Type: { } type } target ||
            !Layout(type, layouts, sigs, out int size, out int[] references) ||
            size != 16 || stores.Length != 2 ||
            ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, type) is not { } metadata)
            return null;
        var loads = new List<Node>();
        foreach (Node store in stores)
        {
            if (store is not { Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2, Dead: false } ||
                store.In[1] is not { Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1, Dead: false } load)
                return null;
            loads.Add(load);
        }
        var p = new Witness { Function = function, Hir = hir, Assignment = assignment, Target = target,
            Pointer = pointer, Source = source, Snapshot = snapshot, Value = assignment.Value,
            Destination = destination, Stores = stores.ToArray(), Loads = loads.ToArray(), Caller = caller, Abi = abi,
            Type = type, Size = size, ReferenceOffsets = references,
            Layouts = layouts, Sigs = sigs, Bound = bound, MetadataUnchanged = metadata };
        if (!Validate(p, capturePath, out _, out HashSet<Node> nodes)) return null;
        p.Freeze(nodes);
        return p;
    }

    internal static Witness? RecordFields(Function function, HBlock hir, HDeref target, HField source,
        Node destination, Lane[] lanes, MethodDef caller, MethodAbi abi, LayoutCalculator layouts,
        SigFactory sigs, Func<Node, StaticPath?> capturePath, Func<bool> bound)
    {
        if (target is not { Pointer: HArg pointer, Type: { } type } || lanes.Length != 2 ||
            lanes.Any(l => l.Writes.Length == 0) ||
            !Layout(type, layouts, sigs, out int size, out int[] references) ||
            ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, type) is not { } metadata) return null;
        var assignment = lanes[^1].Writes[^1].Assignment;
        var p = new Witness { Function = function, Hir = hir, Assignment = assignment, Target = target,
            Pointer = pointer, Source = source, Value = assignment.Value, Destination = destination,
            Stores = lanes.Select(l => l.Store).ToArray(), Loads = lanes.Select(l => l.Load).ToArray(),
            Caller = caller, Abi = abi, Type = type, Size = size, ReferenceOffsets = references,
            Layouts = layouts, Sigs = sigs, Bound = bound, MetadataUnchanged = metadata, FieldLanes = lanes.ToArray() };
        if (!Validate(p, capturePath, out _, out HashSet<Node> nodes)) return null;
        p.Freeze(nodes); return p;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used, Func<Node, StaticPath?> capturePath)
    {
        if (address == null || !ReferenceEquals(current, p.Hir) || !p.Unchanged() ||
            !Validate(p, capturePath, out Block? block, out _) ||
            call is not { Dead: false, Type: VT.None } || call.Op is not (Op.Call or Op.TailCall) ||
            !ReferenceEquals(call.Block, block) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) || call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.Destination, null, out long offset) || !p.ReferenceOffsets.Contains((int)offset) || offset < 0 || offset >= p.Size) return false;
        foreach (Node n in p.Function.Blocks.SelectMany(b => b.Nodes))
            if (!n.Dead && n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], call) && used(n))
                return false;
        int before = block!.Nodes.IndexOf(p.Stores[^1]), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, Func<Node, StaticPath?> capturePath,
        out Block? block, out HashSet<Node> nodes)
    {
        block = null; nodes = [];
        if (!p.Bound() || !p.MetadataUnchanged() || p.Type.ContainsGenericParameter ||
            !Layout(p.Type, p.Layouts, p.Sigs, out int size, out int[] references) ||
            size != p.Size || !references.SequenceEqual(p.ReferenceOffsets) ||
            p.Hir.Statements.Count == 0 || !ReferenceEquals(p.Hir.Statements[^1], p.Assignment) ||
            p.Target.Type != p.Type || p.Source.Type != p.Type ||
            p.Pointer.Type is not ByRefSig byref || byref.ElementType != p.Type ||
            p.Pointer.Index < 0 || p.Pointer.Index >= p.Caller.Parameters.Length ||
            p.Caller.Parameters[p.Pointer.Index].Type != byref ||
            !p.Abi.Known || p.Abi.UsesFullySharedRuntime || p.Abi.UsesFullySharedReturnBuffer ||
            p.Destination is not { Op: Op.Param, Type: VT.I64, Aux: null, Dead: false, In.Length: 0 }) return false;
        AbiParam[] arguments = p.Abi.Params.Where(a => a.Role == ParamRole.Argument && a.ArgumentIndex == p.Pointer.Index).ToArray();
        if (arguments.Length != 1 || arguments[0] is not { Pass: PassKind.Integer, Size: 8, Count: 1 } argument ||
            argument.Type != byref || p.Function.Regs.IsStackPosition(argument.Position)) return false;
        int register = p.Function.Regs.IntRegisterOf(argument.Position);
        if (register < 0 || register >= p.Function.Regs.IntArgs.Length ||
            !p.Function.Params.TryGetValue(p.Function.Regs.IntArgs[register], out Node? parameter) ||
            !ReferenceEquals(parameter, p.Destination)) return false;
        if (p.FieldLanes.Length != 0)
        {
            if (!Fields(p)) return false;
        }
        else if (p.Snapshot is { } snapshot)
        {
            if (p.Hir.Statements.Count < 2 || !ReferenceEquals(p.Hir.Statements[^2], snapshot) ||
                snapshot.Target is not HLocal held || p.Value is not HLocal value ||
                held.Type != p.Type || value.Type != p.Type || held.Variable.Type != p.Type ||
                !ReferenceEquals(held.Variable, value.Variable) || !ReferenceEquals(snapshot.Value, p.Source)) return false;
        }
        else if (!ReferenceEquals(p.Value, p.Source)) return false;
        if (p.Source.Object != null || p.Source.Field is not
                { IsStatic: true, IsLiteral: false, IsThreadStatic: false, Offset: >= 0 } field ||
            field.DeclaringType is not { GenericParameters.Length: 0, IsValueType: false } owner ||
            !owner.Fields.Contains(field) || field.Type != p.Type ||
            p.Source.DeclaringType != null && p.Source.DeclaringType != owner.Sig ||
            (owner.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
        var slots = p.Layouts.Statics(owner.Sig).Where(s => ReferenceEquals(s.Field, field)).ToArray();
        if (slots.Length != 1 || slots[0].Offset != field.Offset || slots[0].Size != p.Size || slots[0].Type != p.Type)
            return false;
        var members = new HashSet<Node>(p.Stores.Concat(p.Loads));
        if (members.Count != 4 || p.Stores[0].Block is not { } native || !p.Function.Blocks.Contains(native)) return false;
        int first = int.MaxValue, lastLoad = -1, firstStore = int.MaxValue, lastStore = -1;
        StaticPath? sourcePath = null;
        for (int i = 0; i < 2; i++)
        {
            Node store = p.Stores[i], load = p.Loads[i];
            if (store is not { Op: Op.Store, Type: VT.None, Aux: null, Dead: false, In.Length: 2 } ||
                load is not { Op: Op.Load, Type: VT.I64, Aux: null, Dead: false, In.Length: 1 } ||
                !ReferenceEquals(store.In[1], load) || !ReferenceEquals(store.Block, native) || !ReferenceEquals(load.Block, native) ||
                !At(store.In[0], p.Destination, nodes, out long to) || to != i * 8 ||
                capturePath(load.In[0]) is not { } path || path.Owner != owner.Sig || path.FieldOffset != field.Offset + i * 8)
                return false;
            if (sourcePath != null && (!ReferenceEquals(path.Root, sourcePath.Root) ||
                path.RootIdentity != sourcePath.RootIdentity || path.Steps.Length != sourcePath.Steps.Length ||
                !path.Steps.Select(s => (s.Load, s.Offset, s.Role, s.Identity)).SequenceEqual(
                    sourcePath.Steps.Select(s => (s.Load, s.Offset, s.Role, s.Identity))))) return false;
            sourcePath = path;
            nodes.Add(path.Root);
            foreach (var step in path.Steps)
            {
                nodes.Add(step.Load);
                if (step.Load.In.Length != 1 || !ManagedArrayAggregateStoreBarrierProof.Terms(step.Load.In[0], nodes, out _, out _))
                    return false;
            }
            if (!ManagedArrayAggregateStoreBarrierProof.Terms(load.In[0], nodes, out _, out _)) return false;
            int read = native.Nodes.IndexOf(load), write = native.Nodes.IndexOf(store);
            if (read < 0 || write <= read || write <= lastStore) return false;
            first = Math.Min(first, read); lastLoad = Math.Max(lastLoad, read);
            firstStore = Math.Min(firstStore, write); lastStore = write;
        }
        if (lastLoad >= firstStore || p.Assignment.Address != p.Stores[^1].Addr) return false;
        for (int i = first; i <= lastStore; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect && !members.Contains(native.Nodes[i])) return false;
        nodes.UnionWith(members); nodes.Add(p.Destination); block = native;
        return true;
    }

    // Reuse the already observed native lanes. Static reference reads may have
    // ordinary scheduled locals rather than the stack-only LoadedPartSnapshot;
    // those must be unique retained reads at the exact original load address.
    internal static bool ReadSource(Lane lane, ManagedAggregateCopyBarrierProof.Write write,
        HBlock hir, out HExpr source, out HAssign? capture)
    {
        capture = null;
        if (!ManagedAggregateSnapshotCopyProof.TrySource(lane, write, out source)) return false;
        if (write.Snapshot != null || source is not HLocal local) return true;
        if (local.Variable.AddressTaken || local.Type != local.Variable.Type) return false;
        HAssign[] reads = hir.Statements.OfType<HAssign>().Where(a => a.Target is HLocal target &&
            ReferenceEquals(target.Variable, local.Variable)).ToArray();
        if (reads.Length != 1 || reads[0].Address != lane.Load.Addr ||
            reads[0].Target.Type != local.Type || reads[0].Value.Type != local.Type ||
            reads[0].Value is not HField) return false;
        capture = reads[0]; source = capture.Value; return true;
    }

    private static bool Fields(Witness p)
    {
        if (p.FieldLanes.Length != 2 || !ManagedAggregateSnapshotCopyProof.Validate(p.FieldLanes, p.Hir)) return false;
        var writes = p.FieldLanes.SelectMany(l => l.Writes).ToArray();
        if (writes.Length is < 2 or > 16 || p.Hir.Statements.Count < writes.Length) return false;
        int firstWrite = p.Hir.Statements.Count - writes.Length;
        var captures = new HashSet<HAssign>(); var covered = new HashSet<string>();
        var expected = new List<(FieldDef[] Path, TypeSig Type, int Offset, int Size)>();
        bool Leaves(TypeSig type, int offset, FieldDef[] path, int depth)
        {
            if (depth >= 12) return false;
            if (ParametricReferenceFieldLayout.Reference(type) || type is PrimitiveSig)
            { expected.Add((path, type, offset, p.Layouts.SizeOf(type).Size)); return true; }
            foreach (FieldSlot slot in p.Layouts.Of(type).Fields)
                if (!Leaves(slot.Type, offset + slot.Offset, [.. path, slot.Field], depth + 1)) return false;
            return true;
        }
        if (!Leaves(p.Type, 0, [], 0)) return false;
        int at = firstWrite;
        for (int laneIndex = 0; laneIndex < p.FieldLanes.Length; laneIndex++)
        {
            Lane lane = p.FieldLanes[laneIndex];
            if (!ReferenceEquals(lane.Store, p.Stores[laneIndex]) || !ReferenceEquals(lane.Load, p.Loads[laneIndex]) ||
                !ReferenceEquals(lane.Address, lane.Store.In[0]) || !ReferenceEquals(lane.From, lane.Load.In[0])) return false;
            foreach (var write in lane.Writes)
            {
                if (at >= p.Hir.Statements.Count || !ReferenceEquals(p.Hir.Statements[at++], write.Assignment) ||
                    !ReferenceEquals(write.Assignment.Target, write.Target) || !ReferenceEquals(write.Assignment.Value, write.Value) ||
                    write.Assignment.Address != lane.Store.Addr ||
                    !ReadSource(lane, write, p.Hir, out HExpr source, out HAssign? capture) ||
                    !Path(write.Target, p.Target, p, out FieldDef[] targetPath) ||
                    !Path(source, p.Source, p, out FieldDef[] sourcePath) || !targetPath.SequenceEqual(sourcePath)) return false;
                var matches = expected.Where(e => e.Path.SequenceEqual(targetPath)).ToArray();
                if (matches.Length != 1) return false;
                var leaf = matches[0];
                string identity = string.Join("/", targetPath.Select(f => f.Index));
                if (!covered.Add(identity) || write.Target.Type != leaf.Type || source.Type != leaf.Type ||
                    write.Value.Type != leaf.Type || leaf.Offset < laneIndex * 8 ||
                    leaf.Offset + leaf.Size > laneIndex * 8 + 8 ||
                    !ManagedAggregateSnapshotCopyProof.MatchesLeaf(lane, write, leaf.Offset - laneIndex * 8, leaf.Size)) return false;
                if (capture != null)
                {
                    int read = p.Hir.Statements.IndexOf(capture);
                    if (read < 0 || read >= firstWrite || !captures.Add(capture)) return false;
                }
            }
        }
        if (covered.Count != expected.Count) return false;
        if (captures.Count != 0)
        {
            int start = captures.Min(c => p.Hir.Statements.IndexOf(c));
            for (int i = start; i < firstWrite; i++)
                if (p.Hir.Statements[i] is not HAssign read || !captures.Contains(read)) return false;
        }
        return true;
    }

    private static bool Path(HExpr expression, HExpr root, Witness p, out FieldDef[] path)
    {
        var fields = new List<FieldDef>(); HExpr current = expression;
        for (int depth = 0; depth < 12; depth++)
        {
            bool same = ReferenceEquals(current, root) ||
                current is HDeref { Pointer: HArg a } && root is HDeref { Pointer: HArg b } &&
                    current.Type == root.Type && a.Index == b.Index && a.Type == b.Type ||
                current is HField { Object: null } x && root is HField { Object: null } y &&
                    ReferenceEquals(x.Field, y.Field) && x.Type == y.Type && x.DeclaringType == y.DeclaringType;
            if (same) { path = fields.AsEnumerable().Reverse().ToArray(); return true; }
            if (current is not HField { Object: { Type: { } owner } receiver, Type: { } type } field ||
                owner.ContainsGenericParameter || owner.Definition is not { IsValueType: true } definition ||
                !ReferenceEquals(field.Field.DeclaringType, definition) || !definition.Fields.Contains(field.Field) ||
                field.Field.IsStatic || field.DeclaringType != null && field.DeclaringType != owner ||
                owner is GenericInstSig && field.DeclaringType != owner ||
                !ParametricReferenceFieldLayout.CompleteLayout(owner, p.Layouts, p.Sigs)) break;
            FieldSlot[] slots = p.Layouts.Of(owner).Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
            if (slots.Length != 1 || slots[0].Type != type ||
                p.Sigs.Substitute(field.Field.Type, owner is GenericInstSig g ? g.Arguments : [], []) != type) break;
            fields.Add(field.Field); current = receiver;
        }
        path = []; return false;
    }

    private static bool Layout(TypeSig type, LayoutCalculator layouts, SigFactory sigs,
        out int size, out int[] references)
    {
        size = 0; references = [];
        if (type.ContainsGenericParameter || type.Definition is not { IsValueType: true, IsEnum: false } ||
            !ParametricReferenceFieldLayout.CompleteLayout(type, layouts, sigs) ||
            layouts.SizeOf(type) is not { Known: true, Size: 16 } extent) return false;
        var found = new List<int>();
        bool Visit(TypeSig current, int offset, int depth)
        {
            if (depth >= 12 || current.ContainsGenericParameter ||
                layouts.SizeOf(current) is not { Known: true } measured ||
                offset < 0 || offset > extent.Size - measured.Size) return false;
            if (ParametricReferenceFieldLayout.Reference(current))
            {
                if (measured.Size != 8 || offset % 8 != 0) return false;
                found.Add(offset); return true;
            }
            if (current is PrimitiveSig primitive)
                return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                    Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                    Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                    Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
            if (current.Definition is not { IsValueType: true, IsEnum: false } ||
                !ParametricReferenceFieldLayout.CompleteLayout(current, layouts, sigs)) return false;
            foreach (FieldSlot field in layouts.Of(current).Fields.OrderBy(f => f.Offset))
                if (!Visit(field.Type, offset + field.Offset, depth + 1)) return false;
            return true;
        }
        if (!Visit(type, 0, 0) || found.Count is < 1 or > 2 || found.Distinct().Count() != found.Count) return false;
        size = extent.Size; references = found.ToArray(); return true;
    }

    private static bool At(Node address, Node root, ISet<Node>? visited, out long offset)
    {
        offset = 0;
        return ManagedArrayAggregateStoreBarrierProof.Terms(address, visited, out offset, out var terms) &&
            terms.Length == 1 && ReferenceEquals(terms[0].Node, root) && terms[0].Scale == 1;
    }
}
