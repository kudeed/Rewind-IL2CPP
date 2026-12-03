using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

// A retained eight-byte frame value is a complete managed copy, even though
// ordinary Store lowering (unlike PieceCopy) did not observe it as one. Bind
// that existing assignment to the exact frame cell and original native load.
internal static class ManagedFrameSingleReferenceCopyBarrierProof
{
    internal sealed record FrameState(IReadOnlyDictionary<int, TypeSig> Types,
        IReadOnlyDictionary<(int Offset, string TypeKey), HVar> Variables,
        IReadOnlyDictionary<int, int> RawCells, ISet<int> Conflicts, ISet<int> ScalarConflicts);
    private sealed record Native(Node Node, Op Operation, VT Type, long Immediate,
        object? Auxiliary, Node[] Inputs, Block? Block, ulong Address);

    internal sealed class Witness
    {
        internal required ManagedClosedAggregateCopyBarrierProof.Witness Copy;
        internal required Function Function;
        internal required MethodDef Caller;
        internal required MethodAbi CallerAbi;
        internal required HBlock Hir;
        internal required FrameState Frame;
        internal required Func<bool> Bound, MetadataUnchanged;
        private Native[] _native = [];
        private KeyValuePair<int, TypeSig>[] _types = [];
        private KeyValuePair<(int Offset, string TypeKey), HVar>[] _variables = [];
        private TypeSig[] _variableTypes = [];
        private FieldDef? _field;
        private TypeSig? _declaring;
        private AbiParam[] _parameters = [];
        private ushort _callerFlags;

        internal void Freeze()
        {
            var lane = Copy.Lanes[0];
            var nodes = new HashSet<Node> { lane.Store, lane.Load, Copy.Receiver, Copy.Stack };
            At(lane.Address, Copy.Receiver, nodes, out _);
            At(lane.From, Copy.Stack, nodes, out _);
            _native = nodes.Select(n => new Native(n, n.Op, n.Type, n.Imm, n.Aux,
                n.In.ToArray(), n.Block, n.Addr)).ToArray();
            int end = Copy.SourceOffset + 8;
            _types = Frame.Types.Where(p => p.Key < end).ToArray();
            _variables = Frame.Variables.Where(p => p.Key.Offset < end).ToArray();
            _variableTypes = _variables.Select(p => p.Value.Type).ToArray();
            _field = Copy.Target.Field; _declaring = Copy.Target.DeclaringType;
            _parameters = CallerAbi.Params.ToArray(); _callerFlags = Caller.Flags;
        }

        internal bool Unchanged() => _native.All(n =>
            !n.Node.Dead && n.Node.Op == n.Operation && n.Node.Type == n.Type &&
            n.Node.Imm == n.Immediate && ReferenceEquals(n.Node.Aux, n.Auxiliary) &&
            ReferenceEquals(n.Node.Block, n.Block) && n.Node.Addr == n.Address &&
            n.Node.In.SequenceEqual(n.Inputs)) &&
            ReferenceEquals(Copy.Target.Field, _field) && ReferenceEquals(Copy.Target.DeclaringType, _declaring) &&
            Caller.Flags == _callerFlags && CallerAbi.Params.SequenceEqual(_parameters) &&
            Frame.Types.Count(p => p.Key < Copy.SourceOffset + 8) == _types.Length &&
            _types.All(p => Frame.Types.TryGetValue(p.Key, out TypeSig? type) && ReferenceEquals(type, p.Value)) &&
            Frame.Variables.Count(p => p.Key.Offset < Copy.SourceOffset + 8) == _variables.Length &&
            _variables.Select((p, i) => Frame.Variables.TryGetValue(p.Key, out HVar? variable) &&
                ReferenceEquals(variable, p.Value) && ReferenceEquals(variable.Type, _variableTypes[i])).All(v => v);
    }

    internal static Witness? Record(Node store, HAssign assignment, Node receiver, Node stack, int sourceOffset,
        MethodDef caller, MethodAbi callerAbi, Function function, HBlock hir, FrameState frame,
        Il2CppModel model, LayoutCalculator layouts, SigFactory sigs, Func<bool> bound)
    {
        if (store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, Addr: > 0, In.Length: 2 } ||
            store.In[1] is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, Addr: > 0, In.Length: 1 } load ||
            assignment.Target is not HField { Object: HArg { Index: -1 } owner } target ||
            assignment.Value is not HLocal source || source.Type is not { } type || owner.Type is not { } ownerType ||
            !OrdinaryValue(ownerType) || !OrdinaryValue(type) || !RecordedEightBytes(type) ||
            sourceOffset >= 0 || sourceOffset % 8 != 0 ||
            layouts.SizeOf(type) is not { Known: true, Size: 8 }) return null;
        var copy = ManagedClosedAggregateCopyBarrierProof.RecordWhole([load, store], assignment,
            receiver, stack, sourceOffset, target, owner, source, layouts, sigs, 8, function.Blocks);
        if (copy == null) return null;
        // All earlier frame extents used for the disjointness check are frozen.
        // New frame identities cannot borrow a stale cached LayoutCalculator size.
        TypeSig[] roots = [ownerType, type, .. frame.Types.Where(p => p.Key < sourceOffset + 8).Select(p => p.Value),
            .. frame.Variables.Where(p => p.Key.Offset < sourceOffset + 8).Select(p => p.Value.Type)];
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, roots);
        if (metadata == null) return null;
        Func<bool>? extents = CaptureExtents(model, layouts, roots);
        if (extents == null) return null;
        var proof = new Witness { Copy = copy, Function = function, Caller = caller, CallerAbi = callerAbi,
            Hir = hir, Frame = frame, Bound = bound, MetadataUnchanged = () => metadata() && extents() };
        if (!Validate(proof)) return null;
        proof.Freeze();
        return proof.Unchanged() ? proof : null;
    }

    internal static bool CanElide(Witness proof, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!proof.Unchanged() || !Validate(proof) || !ReferenceEquals(current, proof.Hir) || call.Addr == 0) return false;
        foreach (Node node in proof.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return false;
        return ManagedClosedAggregateCopyBarrierProof.CanElide(proof.Copy, call, address, current, managedVoid, used);
    }

    private static bool Validate(Witness proof)
    {
        var p = proof.Copy;
        if (!proof.MetadataUnchanged() || !proof.Bound() ||
            !ReferenceEquals(proof.Function.Regs, RegisterModel.Arm64) || p.Lanes.Length != 1 ||
            p.WholeAssignment is not { } assignment || p.DestinationFrameOffset != null ||
            !OrdinaryValue(p.OwnerType) || !OrdinaryValue(p.Type) || !RecordedEightBytes(p.Type) ||
            proof.Caller.IsStatic || proof.Caller.IsGenericDefinition || proof.Caller.DeclaringType.Sig != p.OwnerType ||
            !proof.CallerAbi.Known || proof.CallerAbi.UsesFullySharedRuntime || proof.CallerAbi.UsesFullySharedReturnBuffer ||
            proof.CallerAbi.Params.Count(a => a.Role == ParamRole.This) != 1 ||
            proof.CallerAbi.This is not { Role: ParamRole.This, Pass: PassKind.Integer, ArgumentIndex: -1,
                Position: 0, Count: 1, Size: 8, IsDouble: false } receiver || receiver.Type != p.OwnerType ||
            proof.Function.Regs.IntArgs.Length == 0 ||
            !proof.Function.Params.TryGetValue(proof.Function.Regs.IntArgs[0], out Node? nativeThis) ||
            !ReferenceEquals(nativeThis, p.Receiver) ||
            !proof.Function.Params.TryGetValue(proof.Function.Regs.StackPointer, out Node? nativeStack) ||
            !ReferenceEquals(nativeStack, p.Stack) ||
            p.Target.Type != p.Type || p.Owner.Type != p.OwnerType || p.Source.Type != p.Type ||
            p.Variable.Type != p.Type || !ReferenceEquals(p.Source.Variable, p.Variable) || !p.Variable.AddressTaken ||
            !ReferenceEquals(assignment.Target, p.Target) || !ReferenceEquals(assignment.Value, p.Source) ||
            !ReferenceEquals(p.Target.Object, p.Owner) || p.Owner is not HArg { Index: -1 } ||
            assignment.Address != p.Lanes[0].Store.Addr ||
            p.Lanes[0].Store.Block is not { } block || proof.Hir.Scope != block.Scope ||
            proof.Hir.Statements.Count == 0 || !ReferenceEquals(proof.Hir.Statements[^1], assignment) ||
            p.Layouts.SizeOf(p.Type) is not { Known: true, Size: 8 } ||
            !At(p.Lanes[0].Address, p.Receiver, null, out long targetOffset) || targetOffset % 8 != 0 ||
            !At(p.Lanes[0].From, p.Stack, null, out long sourceOffset) || sourceOffset != p.SourceOffset ||
            !ExactFrame(proof)) return false;
        return true;
    }

    private static bool ExactFrame(Witness proof)
    {
        var p = proof.Copy; var frame = proof.Frame;
        int start = p.SourceOffset; long end = (long)start + 8;
        if (start >= 0 || start % 8 != 0 || end > 0 ||
            !frame.Types.TryGetValue(start, out TypeSig? type) || !ReferenceEquals(type, p.Type) ||
            !frame.Variables.TryGetValue((start, p.Type.Key), out HVar? variable) || !ReferenceEquals(variable, p.Variable) ||
            frame.Conflicts.Any(at => at >= start && at < end) ||
            frame.ScalarConflicts.Any(at => at >= start && at < end) ||
            frame.RawCells.Any(cell => cell.Key < end && (cell.Value <= 0 || start < (long)cell.Key + cell.Value))) return false;
        foreach (var (offset, otherType) in frame.Types)
        {
            if (offset == start || offset >= end) continue;
            var size = p.Layouts.SizeOf(otherType);
            if (!size.Known || size.Size <= 0 || (long)offset + size.Size > start) return false;
        }
        foreach (var entry in frame.Variables)
        {
            if (entry.Key == (start, p.Type.Key) && ReferenceEquals(entry.Value, p.Variable)) continue;
            if (ReferenceEquals(entry.Value, p.Variable)) return false;
            if (entry.Key.Offset >= end) continue;
            var size = p.Layouts.SizeOf(entry.Value.Type);
            if (!size.Known || size.Size <= 0 || (long)entry.Key.Offset + size.Size > start) return false;
        }
        return true;
    }

    // Earlier cells are used only through their extents, but a cached old extent
    // must not conceal overlap already present when this witness is captured.
    // Recompute these bounded roots with the same layout policy and existing model.
    internal static Func<bool>? CaptureExtents(Il2CppModel model, LayoutCalculator layouts, IEnumerable<TypeSig> roots)
    {
        TypeSig[] types = roots.Distinct().ToArray();
        if (!CanonicalFrameSignatures(model.Sigs, layouts, types)) return null;
        bool tailPadding = layouts.ReuseBaseTailPadding;
        var fresh = new LayoutCalculator(model) { ReuseBaseTailPadding = tailPadding };
        var sizes = new List<(TypeSig Type, (int Size, int Align, bool Known) Extent)>();
        var values = new List<(TypeSig Type, TypeLayout Layout)>();
        foreach (TypeSig type in types)
        {
            var extent = layouts.SizeOf(type);
            if (!extent.Known || extent.Size <= 0 || extent != fresh.SizeOf(type)) return null;
            sizes.Add((type, extent));
            if (type.Definition is not { IsValueType: true, IsEnum: false } || type is PrimitiveSig) continue;
            TypeLayout current = layouts.Of(type);
            if (!SameLayout(current, fresh.Of(type))) return null;
            values.Add((type, new TypeLayout { Size = current.Size, Align = current.Align, Known = current.Known,
                DataSize = current.DataSize, Fields = current.Fields.ToArray() }));
        }
        return () => layouts.ReuseBaseTailPadding == tailPadding &&
            sizes.All(entry => layouts.SizeOf(entry.Type) == entry.Extent) &&
            values.All(entry => SameLayout(layouts.Of(entry.Type), entry.Layout));
    }

    // A fresh calculator shares SigFactory. Reject an interned closed signature
    // whose mutable argument array no longer describes its canonical identity;
    // otherwise both calculators could substitute through the same stale object.
    private static bool CanonicalFrameSignatures(SigFactory sigs, LayoutCalculator layouts, IEnumerable<TypeSig> roots)
    {
        var seen = new HashSet<TypeSig>(); var active = new HashSet<TypeSig>();
        bool Visit(TypeSig type, int depth)
        {
            if (depth >= 16 || seen.Count >= 128 || active.Contains(type)) return false;
            if (!seen.Add(type)) return true;
            active.Add(type);
            try
            {
                if (type is GenericInstSig generic)
                {
                    foreach (TypeSig argument in generic.Arguments)
                        if (!Visit(argument, depth + 1)) return false;
                    if (!ReferenceEquals(sigs.GenericInst(generic.Definition, generic.Arguments), generic)) return false;
                }
                if (type.ElementType is { } element && !Visit(element, depth + 1)) return false;
                if (type.Definition is { IsValueType: true, IsEnum: false } && type is not PrimitiveSig)
                    foreach (FieldSlot field in layouts.Of(type).Fields)
                        if (!Visit(field.Type, depth + 1)) return false;
                return true;
            }
            finally { active.Remove(type); }
        }
        return roots.All(type => Visit(type, 0));
    }

    private static bool SameLayout(TypeLayout a, TypeLayout b) => a.Known == b.Known && a.Size == b.Size &&
        a.Align == b.Align && a.DataSize == b.DataSize && a.Fields.Length == b.Fields.Length &&
        a.Fields.Zip(b.Fields).All(pair => ReferenceEquals(pair.First.Field, pair.Second.Field) &&
            ReferenceEquals(pair.First.Type, pair.Second.Type) && pair.First.Offset == pair.Second.Offset &&
            pair.First.Size == pair.Second.Size);

    // An ABI query may have cached the layout before this capture. A recorded
    // larger value cannot borrow that old eight-byte result. Zero means no raw
    // extent was supplied; the complete field layout still has to prove eight.
    private static bool RecordedEightBytes(TypeSig type) => type.Definition?.Sizes.InstanceSize is 0 or 24;

    private static bool OrdinaryValue(TypeSig type) => type is TypeDefSig
        { Definition: { IsValueType: true, IsEnum: false, IsByRefLike: false, GenericParameters.Length: 0 } };

    private static bool At(Node node, Node root, HashSet<Node>? nodes, out long offset, int depth = 0)
    {
        offset = 0;
        if (depth >= 12 || node.Dead || node.Type != VT.I64 || node.Aux != null) return false;
        nodes?.Add(node);
        if (ReferenceEquals(node, root)) return true;
        if (node.Op is not (Op.Add or Op.Sub) || node.In.Length != 2 ||
            node.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } constant ||
            !At(node.In[0], root, nodes, out long prior, depth + 1)) return false;
        nodes?.Add(constant);
        try { offset = node.Op == Op.Add ? checked(prior + constant.Imm) : checked(prior - constant.Imm); return true; }
        catch (OverflowException) { return false; }
    }
}
