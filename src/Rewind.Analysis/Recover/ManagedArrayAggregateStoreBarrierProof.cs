using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained whole value store or complete field-store suffix into one exact array
/// element already performs the CLR reference barrier. Bind every physical word
/// to that same source snapshot.
/// This proof consumes only a separately certified mark-only helper; it never
/// creates an assignment, changes an index, or moves a source evaluation.
/// </summary>
internal static class ManagedArrayAggregateStoreBarrierProof
{
    internal sealed record Lane(Node Store, Node Address, Node Value, int Offset, int Size);

    private sealed record Native(Node Node, Op Op, VT Type, long Immediate, object? Auxiliary,
        Node[] Inputs, Block? Block, ulong Address);

    internal sealed class Witness
    {
        internal required Function Function;
        internal required HBlock Hir;
        internal required HAssign Assignment;
        internal required HElement Target;
        internal required HExpr Source, Array;
        internal required Node ArrayRoot;
        internal required Lane[] Lanes;
        internal required Node[] Members;
        internal required TypeSig Type;
        internal required LayoutCalculator Layouts;
        internal required SigFactory Sigs;
        internal required int Size, Index, DataOffset;
        internal Node? NativeIndex;
        internal ManagedAggregateCopyBarrierProof.Lane[] FieldLanes = [];
        internal HAssign[] PairedWrites = [];
        internal PairedSource? Pair;
        internal required Func<bool> Bound, MetadataUnchanged;
        internal Node? Frame;
        internal int FrameOffset;
        private Native[] _native = [];
        private HVar? _sourceVariable, _arrayVariable;
        private int _sourceArgument, _arrayArgument;
        private HExpr? _indexExpression;
        private HStmt[] _statements = [];
        private Func<bool>[] _hirUnchanged = [];

        internal void Freeze()
        {
            var nodes = new HashSet<Node>(Members) { ArrayRoot };
            if (Frame != null) nodes.Add(Frame);
            if (NativeIndex != null) nodes.Add(NativeIndex);
            if (Pair is { } pair)
            {
                nodes.Add(pair.Producer); nodes.Add(pair.Low); nodes.Add(pair.High);
                foreach (Node input in pair.Producer.In) nodes.Add(input);
                pair.Freeze(Function);
            }
            foreach (Lane lane in Lanes)
            {
                nodes.Add(lane.Store); nodes.Add(lane.Value);
                if (!ElementAddress(lane.Address, ArrayRoot, NativeIndex, Size, nodes, out _))
                    throw new InvalidOperationException("validated array address changed");
                if (Frame != null && !Address(lane.Value.In[0], Frame, nodes, out _))
                    throw new InvalidOperationException("validated frame address changed");
            }
            _native = nodes.Select(n => new Native(n, n.Op, n.Type, n.Imm, n.Aux,
                n.In.ToArray(), n.Block, n.Addr)).ToArray();
            _sourceVariable = (Source as HLocal)?.Variable;
            _arrayVariable = (Array as HLocal)?.Variable;
            _sourceArgument = (Source as HArg)?.Index ?? -2;
            _arrayArgument = (Array as HArg)?.Index ?? -2;
            _indexExpression = Target.Index;
            _statements = Hir.Statements.ToArray();
            var hirChecks = new List<Func<bool>>();
            foreach (HAssign assignment in _statements.OfType<HAssign>())
            {
                HExpr target = assignment.Target, value = assignment.Value;
                ulong address = assignment.Address;
                HVar? variable = (target as HLocal)?.Variable;
                hirChecks.Add(() => ReferenceEquals(assignment.Target, target) &&
                    ReferenceEquals(assignment.Value, value) && assignment.Address == address &&
                    ReferenceEquals((assignment.Target as HLocal)?.Variable, variable));
            }
            _hirUnchanged = hirChecks.ToArray();
        }

        internal bool Unchanged() =>
            _native.All(n => !n.Node.Dead && n.Node.Op == n.Op && n.Node.Type == n.Type &&
                n.Node.Imm == n.Immediate && ReferenceEquals(n.Node.Aux, n.Auxiliary) &&
                ReferenceEquals(n.Node.Block, n.Block) && n.Node.Addr == n.Address &&
                n.Node.In.SequenceEqual(n.Inputs)) &&
            (Pair == null || Pair.Unchanged()) &&
            Hir.Statements.SequenceEqual(_statements) && _hirUnchanged.All(check => check()) &&
            ReferenceEquals(Target.Index, _indexExpression) &&
            ReferenceEquals((Source as HLocal)?.Variable, _sourceVariable) &&
            ReferenceEquals((Array as HLocal)?.Variable, _arrayVariable) &&
            ((Source as HArg)?.Index ?? -2) == _sourceArgument &&
            ((Array as HArg)?.Index ?? -2) == _arrayArgument;
    }

    internal static Witness? Record(Function function, HBlock hir, HAssign assignment,
        Node arrayRoot, IReadOnlyList<Lane> lanes, IReadOnlyList<Node> members,
        LayoutCalculator layouts, SigFactory sigs, int dataOffset, Func<bool> bound,
        Node? frame = null, int frameOffset = 0, Node? nativeIndex = null)
    {
        if (assignment.Target is not HElement { Type: { } type } target ||
            assignment.Value is not (HLocal or HArg) || !Index(target.Index, nativeIndex, out int index) ||
            CaptureLayout(type, layouts, sigs, out int size) is not { } metadata) return null;
        var p = new Witness {
            Function = function, Hir = hir, Assignment = assignment, Target = target,
            Source = assignment.Value, Array = target.Array, ArrayRoot = arrayRoot,
            Lanes = lanes.ToArray(), Members = members.ToArray(), Type = type,
            Layouts = layouts, Sigs = sigs, Size = size, Index = index, DataOffset = dataOffset,
            Bound = bound, MetadataUnchanged = metadata, Frame = frame, FrameOffset = frameOffset,
            NativeIndex = nativeIndex,
        };
        if (!Validate(p, out _, out _)) return null;
        p.Freeze();
        return p.Unchanged() ? p : null;
    }

    internal static Witness? RecordFields(Function function, HBlock hir,
        HElement target, HLocal source, Node arrayRoot,
        IReadOnlyList<ManagedAggregateCopyBarrierProof.Lane> fields,
        LayoutCalculator layouts, SigFactory sigs, Func<bool> bound,
        Node frame, int frameOffset, Node? nativeIndex = null)
    {
        if (target.Type is not { } type || fields.Count != 2 ||
            !Index(target.Index, nativeIndex, out int index) ||
            CaptureLayout(type, layouts, sigs, out int size) is not { } metadata || size != 16)
            return null;
        var lanes = new List<Lane>();
        foreach (var lane in fields)
        {
            if (!Address(lane.From, frame, null, out long from) ||
                from - frameOffset is < 0 or > 8 || lane.Writes.Length == 0) return null;
            lanes.Add(new(lane.Store, lane.Address, lane.Load, (int)(from - frameOffset), 8));
        }
        var p = new Witness {
            Function = function, Hir = hir, Assignment = fields[^1].Writes[^1].Assignment,
            Target = target, Source = source, Array = target.Array, ArrayRoot = arrayRoot,
            Lanes = lanes.ToArray(), Members = fields.SelectMany(l => new[] { l.Load, l.Store }).ToArray(),
            Type = type, Layouts = layouts, Sigs = sigs, Size = size, Index = index, DataOffset = 32,
            Bound = bound, MetadataUnchanged = metadata, Frame = frame, FrameOffset = frameOffset,
            NativeIndex = nativeIndex, FieldLanes = fields.ToArray(),
        };
        if (!Validate(p, out _, out _)) return null;
        p.Freeze(); return p.Unchanged() ? p : null;
    }

    // Reuses FinishRegisterStruct's existing paired-result local and exact
    // producer. No new HIR local, assignment or managed source read is created.
    internal sealed record PairedSource(Node Producer, Node Low, Node High,
        HAssign Produced, HCall Invocation, HLocal Source, MethodAbi Abi,
        HBlock EmittedIn, HMethod Body, Cfg Cfg)
    {
        private Func<bool>[] _checks = [];
        internal void Freeze(Function function)
        {
            var checks = new List<Func<bool>>();
            var info = (CallInfo)Producer.Aux!;
            ulong target = info.Target; bool indirect = info.Indirect, noReturn = info.NoReturn;
            string? intrinsic = info.Intrinsic; ArgSlot[] slots = info.Slots.ToArray();
            checks.Add(() => ReferenceEquals(Producer.Aux, info) && info.Target == target &&
                info.Indirect == indirect && info.NoReturn == noReturn && info.Intrinsic == intrinsic &&
                info.Slots.SequenceEqual(slots));
            var speculative = info.SpeculativeStackInputs;
            var speculativeEntries = speculative?.ToArray();
            checks.Add(() => ReferenceEquals(info.SpeculativeStackInputs, speculative) &&
                (speculative == null || speculative.SequenceEqual(speculativeEntries!)));
            HStmt[] producerStatements = EmittedIn.Statements.ToArray();
            HExpr producedTarget = Produced.Target;
            TypeSig? sourceAnnotation = Source.Type, targetAnnotation = producedTarget.Type, invocationType = Invocation.Type;
            checks.Add(() => EmittedIn.Statements.SequenceEqual(producerStatements) &&
                ReferenceEquals(Source.Type, sourceAnnotation) &&
                ReferenceEquals(producedTarget.Type, targetAnnotation) && ReferenceEquals(Invocation.Type, invocationType));
            var method = Invocation.Method;
            var declaring = Invocation.DeclaringType; var constrained = Invocation.Constrained;
            var independent = Invocation.ReceiverIndependentTarget; bool virtualCall = Invocation.Virtual;
            HExpr? receiver = Invocation.This; HExpr[] arguments = Invocation.Arguments.ToArray();
            TypeSig[] methodArguments = Invocation.MethodArguments.ToArray();
            MethodDef[] alternatives = Invocation.Alternatives.ToArray();
            var flags = method.Flags; var owner = method.DeclaringType; var returned = method.ReturnType;
            ulong methodAddress = method.Address;
            var parameters = method.Parameters.ToArray(); var genericParameters = method.GenericParameters.ToArray();
            checks.Add(() => ReferenceEquals(Produced.Target, producedTarget) &&
                ReferenceEquals(Produced.Value, Invocation) && ReferenceEquals(Invocation.Method, method) &&
                ReferenceEquals(Invocation.DeclaringType, declaring) && ReferenceEquals(Invocation.Constrained, constrained) &&
                ReferenceEquals(Invocation.ReceiverIndependentTarget, independent) && Invocation.Virtual == virtualCall &&
                ReferenceEquals(Invocation.This, receiver) && Invocation.Arguments.SequenceEqual(arguments) &&
                Invocation.MethodArguments.SequenceEqual(methodArguments) && Invocation.Alternatives.SequenceEqual(alternatives) &&
                method.Flags == flags && ReferenceEquals(method.DeclaringType, owner) &&
                ReferenceEquals(method.ReturnType, returned) && method.Address == methodAddress &&
                method.Parameters.SequenceEqual(parameters) && method.GenericParameters.SequenceEqual(genericParameters));
            foreach (ParamDef parameter in parameters)
            {
                int position = parameter.Position; TypeSig type = parameter.Type;
                checks.Add(() => parameter.Position == position && ReferenceEquals(parameter.Type, type));
            }
            ReturnKind returnKind = Abi.Return; TypeSig returnType = Abi.ReturnType;
            int returnSize = Abi.ReturnSize, returnCount = Abi.ReturnCount;
            bool known = Abi.Known, doubles = Abi.ReturnIsDouble;
            bool shared = Abi.UsesFullySharedRuntime, sharedBuffer = Abi.UsesFullySharedReturnBuffer;
            AbiParam[] abiParameters = Abi.Params.ToArray();
            checks.Add(() => Abi.Return == returnKind && ReferenceEquals(Abi.ReturnType, returnType) &&
                Abi.ReturnSize == returnSize && Abi.ReturnCount == returnCount &&
                Abi.Known == known && Abi.ReturnIsDouble == doubles &&
                Abi.UsesFullySharedRuntime == shared && Abi.UsesFullySharedReturnBuffer == sharedBuffer &&
                Abi.Params.SequenceEqual(abiParameters));
            Block[] blocks = function.Blocks.ToArray();
            checks.Add(() => function.Blocks.SequenceEqual(blocks));
            foreach (Block block in blocks)
            {
                Block[] predecessors = block.Preds.ToArray(), successors = block.Succs.ToArray();
                int scope = block.Scope;
                checks.Add(() => block.Scope == scope && block.Preds.SequenceEqual(predecessors) &&
                    block.Succs.SequenceEqual(successors));
            }
            _checks = checks.ToArray();
        }
        internal bool Unchanged() => _checks.All(check => check());
    }

    internal static Witness? RecordPairedFields(Function function, HBlock hir,
        HElement target, HLocal source, Node arrayRoot, Node lowStore, Node highStore,
        HAssign lowWrite, HAssign highWrite, PairedSource pair,
        LayoutCalculator layouts, SigFactory sigs, Func<bool> bound, Node? nativeIndex = null)
    {
        if (target.Type is not { } type || !Index(target.Index, nativeIndex, out int index) ||
            CaptureLayout(type, layouts, sigs, out int size) is not { } metadata || size != 16 ||
            lowStore.In.Length != 2 || highStore.In.Length != 2) return null;
        var p = new Witness {
            Function = function, Hir = hir, Assignment = highWrite, Target = target,
            Source = source, Array = target.Array, ArrayRoot = arrayRoot,
            Lanes = [new(lowStore, lowStore.In[0], lowStore.In[1], 0, 8),
                new(highStore, highStore.In[0], highStore.In[1], 8, 8)],
            Members = [lowStore, highStore], Type = type, Layouts = layouts, Sigs = sigs,
            Size = size, Index = index, DataOffset = 32, Bound = bound, MetadataUnchanged = metadata,
            NativeIndex = nativeIndex, Pair = pair, PairedWrites = [lowWrite, highWrite],
        };
        if (!Validate(p, out _, out _)) return null;
        p.Freeze(); return p.Unchanged() ? p : null;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!p.Unchanged() || !Validate(p, out Block? block, out long elementAt) ||
            !ReferenceEquals(current, p.Hir) || address == null ||
            call is not { Dead: false, Type: VT.None, Addr: > 0,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !ElementAddress(address, p.ArrayRoot, p.NativeIndex, p.Size, null, out long marked) || marked != elementAt)
            return false;
        // This mark-only contract has no managed return. A native return consumer
        // is a separate semantic obligation, including consumers in later blocks.
        foreach (Block b in p.Function.Blocks)
            foreach (Node n in b.Phis.Concat(b.Nodes))
                if (!n.Dead && n.Op == Op.Proj && n.In.Length == 1 &&
                    ReferenceEquals(n.In[0], call) && used(n)) return false;
        int last = block!.Nodes.IndexOf(p.Lanes[^1].Store), after = block.Nodes.IndexOf(call);
        if (last < 0 || after <= last) return false;
        for (int i = last + 1; i < after; i++)
            if (!block.Nodes[i].Dead && (block.Nodes[i].IsEffect || block.Nodes[i].Op == Op.Load))
                return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out long elementAt)
    {
        block = null;
        elementAt = (long)p.DataOffset + (long)p.Index * p.Size;
        if (!p.Bound() || !p.MetadataUnchanged() || p.DataOffset != 32 ||
            !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) ||
            p.ArrayRoot is not { Dead: false, Type: VT.I64 } ||
            !Stable(p.Source, p.Type) || p.Array.Type is not SzArraySig array ||
            !Stable(p.Array, array) || !Same(array.ElementType, p.Type) ||
            p.FieldLanes.Length == 0 && p.PairedWrites.Length == 0 && (!ReferenceEquals(p.Assignment.Target, p.Target) ||
                !ReferenceEquals(p.Assignment.Value, p.Source)) ||
            !ReferenceEquals(p.Target.Array, p.Array) || !Same(p.Target.Type, p.Type) ||
            !Index(p.Target.Index, p.NativeIndex, out int index) || index != p.Index ||
            !SingleDefinition(p.Hir, p.Source) || !SingleDefinition(p.Hir, p.Array) ||
            !SingleDefinition(p.Hir, p.Target.Index) || p.Size is not (8 or 16) ||
            p.Hir.Statements.Count == 0 || !ReferenceEquals(p.Hir.Statements[^1], p.Assignment) ||
            p.Lanes.Length != p.Size / 8 || p.Members.Distinct().Count() != p.Members.Length ||
            p.Lanes.Select(l => l.Store).Distinct().Count() != p.Lanes.Length)
            return false;
        var offsets = new HashSet<int>();
        int lastStore = -1, firstStore = int.MaxValue, firstMember = int.MaxValue, lastLoad = -1;
        foreach (Lane lane in p.Lanes)
        {
            if (lane.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null,
                    In.Length: 2, Addr: > 0, Block: { } native } ||
                !p.Function.Blocks.Contains(native) || block != null && !ReferenceEquals(block, native) ||
                !ReferenceEquals(lane.Store.In[0], lane.Address) ||
                !ReferenceEquals(lane.Store.In[1], lane.Value) ||
                lane.Value is not { Dead: false, Type: VT.I64 } ||
                lane.Size != 8 || lane.Offset < 0 || lane.Offset % 8 != 0 ||
                lane.Offset > p.Size - 8 || !offsets.Add(lane.Offset) ||
                !p.Members.Contains(lane.Store) ||
                !ElementAddress(lane.Address, p.ArrayRoot, p.NativeIndex, p.Size, null, out long at) ||
                at != elementAt + lane.Offset) return false;
            block = native;
            int stored = native.Nodes.IndexOf(lane.Store);
            if (stored < 0 || stored <= lastStore) return false;
            firstStore = Math.Min(firstStore, stored); lastStore = stored;
            if (p.Frame != null)
            {
                if (lane.Value is not { Op: Op.Load, Aux: null, In.Length: 1, Addr: > 0 } load ||
                    !ReferenceEquals(load.Block, native) || !p.Members.Contains(load) ||
                    !Address(load.In[0], p.Frame, null, out long from) ||
                    from != (long)p.FrameOffset + lane.Offset) return false;
                int loaded = native.Nodes.IndexOf(load);
                if (loaded < 0) return false;
                firstMember = Math.Min(firstMember, loaded); lastLoad = Math.Max(lastLoad, loaded);
            }
            else if (lane.Value.Op is not (Op.Param or Op.Proj))
            {
                // Reaching loads, phis and reinterpretation need their own snapshot
                // proof. This entry only accepts exact existing call/argument lanes.
                return false;
            }
        }
        if (block == null || p.Hir.Scope != block.Scope ||
            p.Assignment.Address != p.Lanes[^1].Store.Addr ||
            offsets.Count != p.Size / 8 || p.FieldLanes.Length != 0 && !Fields(p) ||
            p.PairedWrites.Length != 0 && !PairedFields(p)) return false;
        if (p.Frame != null)
        {
            if (p.Frame is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0 } ||
                !p.Function.Params.TryGetValue(p.Function.Regs.StackPointer, out Node? sp) ||
                !ReferenceEquals(sp, p.Frame) || p.FrameOffset >= 0 ||
                (long)p.FrameOffset + p.Size > 0 || ReferenceEquals(p.Frame, p.ArrayRoot) ||
                p.Source is not HLocal ||
                p.Members.Length != p.Lanes.Length * 2 || lastLoad >= firstStore)
                return false;
        }
        else
        {
            if (p.Members.Length != p.Lanes.Length) return false;
            firstMember = firstStore;
        }
        var members = p.Members.ToHashSet();
        foreach (Node n in members)
            if (!ReferenceEquals(n.Block, block) || !block.Nodes.Contains(n)) return false;
        for (int i = firstMember; i <= lastStore; i++)
        {
            Node n = block.Nodes[i];
            if (!n.Dead && (n.IsEffect || n.Op == Op.Load) && !members.Contains(n)) return false;
        }
        return true;
    }

    private static bool PairedFields(Witness p)
    {
        if (p.Pair is not { } pair || p.FieldLanes.Length != 0 || p.Frame != null ||
            p.PairedWrites.Length != 2 || p.Lanes.Length != 2 ||
            !SameStable(pair.Source, p.Source) || !RetainedPair(p, pair)) return false;
        TypeLayout layout = p.Layouts.Of(p.Type);
        FieldSlot[] slots = layout.Fields.OrderBy(s => s.Offset).ToArray();
        if (layout.Size != 16 || layout.DataSize != 10 || layout.Align != 8 || slots.Length != 2 ||
            slots[0].Offset != 0 || slots[0].Size != 8 || !ParametricReferenceFieldLayout.Reference(slots[0].Type) ||
            slots[1].Offset != 8 || slots[1].Size != 2 ||
            slots[1].Type is not PrimitiveSig { Element: Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 })
            return false;
        for (int i = 0; i < 2; i++)
        {
            HAssign write = p.PairedWrites[i];
            HExpr value = write.Value;
            // The paired-return lowering may keep a low-16-bit conversion.
            // Every accepted conversion keeps those bits; no byte, checked,
            // arithmetic, floating or reference/numeric conversion is accepted.
            for (int depth = 0; i == 1 && value is HConv convert && depth < 8; depth++)
            {
                if (convert.Kind is not (HConvKind.I2 or HConvKind.U2 or HConvKind.I4 or
                    HConvKind.U4 or HConvKind.I8 or HConvKind.U8)) return false;
                value = convert.Operand;
            }
            if (write.Address != p.Lanes[i].Store.Addr ||
                !Same(write.Target.Type, slots[i].Type) || !Same(write.Value.Type, slots[i].Type) ||
                !FieldPath(write.Target, p.Target, p, out FieldDef[] targetPath) ||
                !FieldPath(value, p.Source, p, out FieldDef[] sourcePath) ||
                targetPath.Length != 1 || sourcePath.Length != 1 ||
                !ReferenceEquals(targetPath[0], slots[i].Field) ||
                !targetPath.SequenceEqual(sourcePath)) return false;
        }
        return p.Hir.Statements.Count >= 2 &&
            ReferenceEquals(p.Hir.Statements[^2], p.PairedWrites[0]) &&
            ReferenceEquals(p.Hir.Statements[^1], p.PairedWrites[1]);
    }

    private static bool RetainedPair(Witness p, PairedSource pair)
    {
        if (!pair.Unchanged() || pair.Producer is not
                { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0, Block: { } from,
                    Aux: CallInfo { Intrinsic: null, NoReturn: false } } ||
            p.Lanes[0].Store.Block is not { } to || !p.Function.Blocks.Contains(from) ||
            !p.Function.Blocks.Contains(to) || !pair.Cfg.IsReachable(from) || !pair.Cfg.IsReachable(to) ||
            from.Scope != to.Scope || pair.EmittedIn.Scope != from.Scope || p.Hir.Scope != to.Scope ||
            !pair.Body.Blocks.Contains(pair.EmittedIn) || !pair.Body.Blocks.Contains(p.Hir) ||
            pair.Source is not { Variable.AddressTaken: true } source || !Stable(source, p.Type) ||
            !pair.Body.Locals.Contains(source.Variable) ||
            pair.Produced.Target is not HLocal target || !SameStable(target, source) ||
            !ReferenceEquals(pair.Produced.Value, pair.Invocation) || pair.Produced.Address != pair.Producer.Addr ||
            !Same(pair.Invocation.Type, p.Type) ||
            !pair.EmittedIn.Statements.Contains(pair.Produced) ||
            !pair.Abi.Known || pair.Abi.Return != ReturnKind.StructInRegisterPair ||
            pair.Abi.ReturnSize != 16 || pair.Abi.ReturnBuffer != null ||
            pair.Abi.UsesFullySharedRuntime || pair.Abi.UsesFullySharedReturnBuffer ||
            !Same(pair.Abi.ReturnType, p.Type)) return false;
        TypeSig[] classArguments = pair.Invocation.DeclaringType is GenericInstSig generic ? generic.Arguments : [];
        if (!Same(p.Sigs.Substitute(pair.Invocation.Method.ReturnType, classArguments,
                pair.Invocation.MethodArguments), p.Type)) return false;
        int producer = from.Nodes.IndexOf(pair.Producer), firstStore = to.Nodes.IndexOf(p.Lanes[0].Store);
        if (producer < 0 || firstStore < 0 ||
            (ReferenceEquals(from, to) ? producer >= firstStore : !pair.Cfg.Dominates(from, to))) return false;
        Node[] values = [pair.Low, pair.High];
        int[] expected = [CallResult.IntReturn, CallResult.IntReturn2];
        for (int i = 0; i < 2; i++)
            if (values[i] is not { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } projection ||
                !ReferenceEquals(projection, p.Lanes[i].Value) || projection.Imm != expected[i] ||
                !ReferenceEquals(projection.In[0], pair.Producer) || !ReferenceEquals(projection.Block, from) ||
                from.Nodes.IndexOf(projection) <= producer ||
                ReferenceEquals(from, to) && from.Nodes.IndexOf(projection) >= firstStore) return false;

        // This is FinishRegisterStruct's one fresh managed snapshot. Its native
        // producer remains at its own PC, before the existing bounds branch.
        // By-value uses are copies; writes, addressing and implicit ref escapes
        // would invalidate the captured value and therefore fail closed.
        int definitions = 0, producerCalls = 0;
        bool invalid = false;
        foreach (HBlock block in pair.Body.Blocks)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign assignment && Contains(assignment.Target, source.Variable))
            {
                if (!ReferenceEquals(assignment, pair.Produced)) return false;
                definitions++;
            }
            FinallyFolding.Visit(statement, expression =>
            {
                if (ReferenceEquals(expression, pair.Invocation)) producerCalls++;
                else if (expression is HCall other && statement.Address == pair.Producer.Addr &&
                    ReferenceEquals(other.Method, pair.Invocation.Method)) invalid = true;
                if (expression is HLocal local && ReferenceEquals(local.Variable, source.Variable) &&
                    local.Type != null && !Same(local.Type, p.Type)) invalid = true;
                if (expression is HAddressOf address && Contains(address.Target, source.Variable)) invalid = true;
                if (expression is HCall call &&
                    (Contains(call.This, source.Variable) || Escapes(call.Method, call.Arguments, source.Variable)))
                    invalid = true;
                if (expression is HNewObject created && Escapes(created.Constructor, created.Arguments, source.Variable))
                    invalid = true;
            });
        }
        if (ReferenceEquals(from, to) && pair.EmittedIn.Statements.IndexOf(pair.Produced) >=
            p.Hir.Statements.IndexOf(p.PairedWrites[0])) return false;
        return definitions == 1 && producerCalls == 1 && !invalid;
    }

    private static bool Escapes(MethodDef method, HExpr[] arguments, HVar variable)
    {
        for (int i = 0; i < arguments.Length && i < method.Parameters.Length; i++)
            if (method.Parameters[i].Type is ByRefSig or PointerSig && Contains(arguments[i], variable)) return true;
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

    private sealed record Leaf(FieldDef[] Path, TypeSig Type, int Offset, int Size);

    private static bool Fields(Witness p)
    {
        if (p.FieldLanes.Length != p.Lanes.Length || p.Source is not HLocal ||
            !ManagedAggregateSnapshotCopyProof.Validate(p.FieldLanes, p.Hir)) return false;
        var leaves = new List<Leaf>();
        void Visit(TypeSig type, FieldDef[] path, int offset)
        {
            if (type is PrimitiveSig || ParametricReferenceFieldLayout.Reference(type))
            { leaves.Add(new(path, type, offset, p.Layouts.SizeOf(type).Size)); return; }
            foreach (FieldSlot slot in p.Layouts.Of(type).Fields)
                Visit(slot.Type, [.. path, slot.Field], offset + slot.Offset);
        }
        Visit(p.Type, [], 0);
        var written = new HashSet<int>();
        var assignments = new List<HAssign>();
        for (int i = 0; i < p.FieldLanes.Length; i++)
        {
            var lane = p.FieldLanes[i];
            if (!ReferenceEquals(lane.Store, p.Lanes[i].Store) ||
                !ReferenceEquals(lane.Load, p.Lanes[i].Value)) return false;
            foreach (var write in lane.Writes)
            {
                if (!ReferenceEquals(write.Assignment.Target, write.Target) ||
                    !ReferenceEquals(write.Assignment.Value, write.Value) ||
                    write.Assignment.Address != lane.Store.Addr ||
                    !FieldPath(write.Target, p.Target, p, out FieldDef[] targetPath) ||
                    !ManagedAggregateSnapshotCopyProof.TrySource(lane, write, out HExpr source) ||
                    !FieldPath(source, p.Source, p, out FieldDef[] sourcePath) ||
                    !targetPath.SequenceEqual(sourcePath)) return false;
                int leafIndex = leaves.FindIndex(l => l.Path.SequenceEqual(targetPath));
                if (leafIndex < 0 || !written.Add(leafIndex)) return false;
                Leaf leaf = leaves[leafIndex];
                if (leaf.Offset < p.Lanes[i].Offset || leaf.Offset + leaf.Size > p.Lanes[i].Offset + 8 ||
                    !Same(write.Target.Type, leaf.Type) || !Same(write.Value.Type, leaf.Type) ||
                    !ManagedAggregateSnapshotCopyProof.MatchesLeaf(lane, write, leaf.Offset - p.Lanes[i].Offset, leaf.Size))
                    return false;
                assignments.Add(write.Assignment);
            }
        }
        if (written.Count != leaves.Count || assignments.Count > p.Hir.Statements.Count) return false;
        return p.Hir.Statements.TakeLast(assignments.Count).SequenceEqual(assignments);
    }

    private static bool FieldPath(HExpr expression, HExpr root, Witness p, out FieldDef[] path)
    {
        path = [];
        var fields = new List<HField>();
        HExpr cursor = expression;
        for (int depth = 0; depth < 12 && cursor is HField { Object: { } owner } field; depth++, cursor = owner)
            fields.Add(field);
        bool sameRoot = SameStable(cursor, root) ||
            cursor is HElement a && root is HElement b && Same(a.Type, b.Type) &&
            SameStable(a.Array, b.Array) &&
            (SameStable(a.Index, b.Index) ||
                a.Index is HConst { Value: int x, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } &&
                b.Index is HConst { Value: int y, Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } && x == y);
        if (!sameRoot || fields.Count == 0) return false;
        fields.Reverse();
        TypeSig current = p.Type;
        foreach (HField field in fields)
        {
            FieldSlot[] found = p.Layouts.Of(current).Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
            if (found.Length != 1 || field.Object == null || !Same(field.Object.Type, current) ||
                field.DeclaringType != null && !Same(field.DeclaringType, current) ||
                !Same(field.Type, found[0].Type)) return false;
            current = found[0].Type;
        }
        path = fields.Select(f => f.Field).ToArray(); return true;
    }

    private static bool Stable(HExpr value, TypeSig type) => value switch {
        HLocal local => (local.Type == null || Same(local.Type, type)) && Same(local.Variable.Type, type),
        HArg argument => Same(argument.Type, type),
        _ => false,
    };
    internal static bool SameStable(HExpr a, HExpr b) =>
        a is HLocal x && b is HLocal y && ReferenceEquals(x.Variable, y.Variable) &&
            (x.Type == null || Same(x.Type, x.Variable.Type)) &&
            (y.Type == null || Same(y.Type, y.Variable.Type)) ||
        a is HArg u && b is HArg v && u.Index == v.Index && Same(u.Type, v.Type);

    private static bool SingleDefinition(HBlock block, HExpr value) => value is not HLocal local ||
        block.Statements.OfType<HAssign>().Count(a =>
            a.Target is HLocal target && ReferenceEquals(target.Variable, local.Variable)) <= 1;

    private static bool Index(HExpr value, Node? native, out int index)
    {
        index = 0;
        if (native == null)
        {
            if (value is not HConst { Value: int constant,
                    Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } || constant < 0) return false;
            index = constant; return true;
        }
        return native is { Dead: false, Type: VT.I32 } &&
            (value is HLocal { Variable.Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } local &&
                (local.Type == null || local.Type is PrimitiveSig { Element: Il2CppTypeEnum.I4 }) ||
             value is HArg { Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } });
    }

    // Only full-width affine address arithmetic is expanded. The index term must
    // be an explicit signed Int32 extension; a wrapped 32-bit multiply or an
    // unsigned widened negative index cannot silently acquire managed meaning.
    internal static bool Terms(Node address, ISet<Node>? visited,
        out long offset, out (Node Node, long Scale)[] terms)
    {
        long constant = 0;
        var parts = new List<(Node Node, long Scale)>();
        var pending = new Stack<(Node Node, long Scale)>(); pending.Push((address, 1));
        int budget = 48;
        try
        {
            while (pending.Count != 0)
            {
                if (budget-- == 0) { offset = 0; terms = []; return false; }
                var (n, scale) = pending.Pop();
                if (n.Dead || n.Type != VT.I64) { offset = 0; terms = []; return false; }
                visited?.Add(n);
                if (n is { Op: Op.Const, In.Length: 0 })
                    constant = checked(constant + checked(scale * n.Imm));
                else if (n is { Op: Op.Add, In.Length: 2 })
                { pending.Push((n.In[0], scale)); pending.Push((n.In[1], scale)); }
                else if (n is { Op: Op.Sub, In.Length: 2 } &&
                    n.In[1] is { Op: Op.Const, Type: VT.I64, In.Length: 0, Dead: false } sub)
                { visited?.Add(sub); constant = checked(constant - checked(scale * sub.Imm)); pending.Push((n.In[0], scale)); }
                else if (n is { Op: Op.Mul, In.Length: 2 } &&
                    n.In[1] is { Op: Op.Const, Type: VT.I64, In.Length: 0, Dead: false, Imm: 8 or 16 } factor)
                {
                    visited?.Add(factor);
                    pending.Push((n.In[0], checked(scale * factor.Imm)));
                }
                else if (n is { Op: Op.Shl, In.Length: 2 } &&
                    n.In[1] is { Op: Op.Const, Type: VT.I8 or VT.I64, In.Length: 0, Dead: false, Imm: 3 or 4 } count)
                {
                    // IrBuilder.Shift canonicalizes constant counts to I8;
                    // the shifted value and every affine address term stay I64.
                    // Accept only these literal scales, never a masked/unknown
                    // count, I32 arithmetic, or a narrower multiplication.
                    visited?.Add(count);
                    pending.Push((n.In[0], checked(scale * (1L << (int)count.Imm))));
                }
                else parts.Add((n, scale));
            }
        }
        catch (OverflowException) { offset = 0; terms = []; return false; }
        offset = constant; terms = parts.ToArray(); return true;
    }

    internal static bool ElementAddress(Node address, Node array, Node? index, int size,
        ISet<Node>? visited, out long offset)
    {
        if (!Terms(address, visited, out offset, out var terms)) return false;
        bool seenArray = false, seenIndex = false;
        foreach (var (node, scale) in terms)
        {
            if (ReferenceEquals(node, array) && scale == 1 && !seenArray) seenArray = true;
            else if (index != null && !seenIndex && scale == size &&
                node is { Op: Op.SExt, Type: VT.I64, In.Length: 1 } &&
                ReferenceEquals(node.In[0], index) && index is { Dead: false, Type: VT.I32 })
            { seenIndex = true; visited?.Add(index); }
            else return false;
        }
        return seenArray && seenIndex == (index != null);
    }

    private static Func<bool>? CaptureLayout(TypeSig type, LayoutCalculator layouts, SigFactory sigs, out int size)
    {
        size = 0;
        if (type.ContainsGenericParameter || type.Definition is not { IsValueType: true, IsEnum: false } ||
            !ParametricReferenceFieldLayout.CompleteLayout(type, layouts, sigs) ||
            layouts.SizeOf(type) is not { Known: true } measured || measured.Size is not (8 or 16))
            return null;
        size = measured.Size;
        var checks = new List<Func<bool>>();
        var references = new List<int>();
        bool Visit(TypeSig current, int offset, int width, int depth)
        {
            if (depth >= 12 || current.ContainsGenericParameter ||
                layouts.SizeOf(current) is not { Known: true } extent || extent.Size != width) return false;
            if (ParametricReferenceFieldLayout.Reference(current))
            {
                if (width != 8 || offset % 8 != 0) return false;
                references.Add(offset);
                return true;
            }
            if (current is PrimitiveSig primitive)
                return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                    Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                    Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                    Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
            if (current.Definition is not { IsValueType: true, IsEnum: false } definition ||
                !ParametricReferenceFieldLayout.CompleteLayout(current, layouts, sigs)) return false;
            var flags = definition.Flags; var packing = definition.PackingSize; var sizes = definition.Sizes;
            var fields = definition.Fields.ToArray(); var parameters = definition.GenericParameters.ToArray();
            var valueType = definition.IsValueType; var enumType = definition.IsEnum;
            TypeLayout layout = layouts.Of(current);
            var known = layout.Known; var layoutSize = layout.Size; var dataSize = layout.DataSize; var align = layout.Align;
            var slots = layout.Fields.ToArray();
            checks.Add(() => definition.Flags == flags && definition.PackingSize == packing &&
                Equals(definition.Sizes, sizes) && definition.IsValueType == valueType && definition.IsEnum == enumType &&
                definition.Fields.SequenceEqual(fields) && definition.GenericParameters.SequenceEqual(parameters) &&
                layout.Known == known && layout.Size == layoutSize && layout.DataSize == dataSize &&
                layout.Align == align && layout.Fields.SequenceEqual(slots));
            if (current is GenericInstSig generic)
            {
                var arguments = generic.Arguments.ToArray();
                checks.Add(() => generic.Arguments.SequenceEqual(arguments));
            }
            foreach (FieldSlot slot in slots)
            {
                FieldDef field = slot.Field;
                var rawOffset = field.Offset; var attributes = field.Attrs; var declared = field.Type;
                var owner = field.DeclaringType;
                checks.Add(() => field.Offset == rawOffset && field.Attrs == attributes &&
                    ReferenceEquals(field.Type, declared) && ReferenceEquals(field.DeclaringType, owner));
                if (!Visit(slot.Type, offset + slot.Offset, slot.Size, depth + 1)) return false;
            }
            return true;
        }
        if (!Visit(type, 0, size, 0) || references.Count != 1 || references[0] != 0) return null;
        return () => checks.All(check => check()) && !type.ContainsGenericParameter &&
            ParametricReferenceFieldLayout.CompleteLayout(type, layouts, sigs);
    }

    internal static bool Address(Node address, Node root, ISet<Node>? visited, out long offset)
    {
        offset = 0; Node n = address;
        for (int depth = 0; depth < 16; depth++)
        {
            if (n.Dead || n.Type != VT.I64) return false;
            visited?.Add(n);
            if (ReferenceEquals(n, root)) return true;
            if (n.Op is not (Op.Add or Op.Sub) || n.In.Length != 2 ||
                n.In[1] is not { Op: Op.Const, Dead: false, Type: VT.I64, In.Length: 0 } constant) return false;
            visited?.Add(constant);
            try { offset = checked(offset + (n.Op == Op.Add ? constant.Imm : checked(-constant.Imm))); }
            catch (OverflowException) { return false; }
            n = n.In[0];
        }
        return false;
    }
    private static bool Same(TypeSig? a, TypeSig? b) => a != null && b != null && a.Key == b.Key;
}
