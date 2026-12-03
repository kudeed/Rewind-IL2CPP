using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An original x0 aggregate result and its retained whole-value field assignment
/// cover one complete reference slot. The source call and assignment stay in place;
/// only the following exact mark-only helper may disappear.
/// </summary>
internal static class ManagedSingleRegisterAggregateStoreBarrierProof
{
    private sealed record Native(Node Node, Op Operation, VT Type, long Immediate,
        object? Auxiliary, Node[] Inputs, Block? Block, ulong Address);

    internal sealed class Witness
    {
        internal required Node Store, Address, Projection, Producer, Receiver;
        internal required HAssign Assignment;
        internal required HField Target;
        internal required HArg Owner;
        internal required HCall Invocation;
        internal required HBlock Hir;
        internal required IReadOnlyList<HBlock> HirBlocks;
        internal required Function Function;
        internal required MethodDef Caller;
        internal required MethodAbi CallerAbi, SourceAbi;
        internal required TypeSig OwnerType, Type;
        internal required LayoutCalculator Layouts;
        internal required SigFactory Sigs;
        internal required Func<bool> Bound, MetadataUnchanged;
        private Native[] _native = [];
        private FieldDef? _field;
        private TypeSig? _declaring, _invocationDeclaring;
        private MethodDef? _method;
        private HExpr? _this;
        private HExpr[] _arguments = [];
        private ulong _target;
        private ArgSlot[] _slots = [];
        private AbiParam[] _callerParameters = [], _sourceParameters = [];
        private Func<bool>[] _methods = [];

        internal void Freeze()
        {
            var nodes = new HashSet<Node> { Store, Projection, Producer, Receiver };
            At(Address, Receiver, nodes, out _);
            _native = nodes.Select(n => new Native(n, n.Op, n.Type, n.Imm, n.Aux,
                n.In.ToArray(), n.Block, n.Addr)).ToArray();
            _field = Target.Field; _declaring = Target.DeclaringType;
            _method = Invocation.Method; _this = Invocation.This; _invocationDeclaring = Invocation.DeclaringType;
            _arguments = Invocation.Arguments.ToArray();
            var info = (CallInfo)Producer.Aux!;
            _target = info.Target; _slots = info.Slots.ToArray();
            _callerParameters = CallerAbi.Params.ToArray();
            _sourceParameters = SourceAbi.Params.ToArray();
            _methods = [MethodUnchanged(Caller), MethodUnchanged(Invocation.Method)];
        }

        internal bool Unchanged() => _native.All(n =>
            !n.Node.Dead && n.Node.Op == n.Operation && n.Node.Type == n.Type &&
            n.Node.Imm == n.Immediate && ReferenceEquals(n.Node.Aux, n.Auxiliary) &&
            ReferenceEquals(n.Node.Block, n.Block) && n.Node.Addr == n.Address &&
            n.Node.In.SequenceEqual(n.Inputs)) &&
            ReferenceEquals(Target.Field, _field) && ReferenceEquals(Target.DeclaringType, _declaring) &&
            ReferenceEquals(Invocation.Method, _method) && ReferenceEquals(Invocation.This, _this) &&
            ReferenceEquals(Invocation.DeclaringType, _invocationDeclaring) &&
            Invocation.Arguments.SequenceEqual(_arguments) &&
            CallerAbi.Params.SequenceEqual(_callerParameters) && SourceAbi.Params.SequenceEqual(_sourceParameters) &&
            _methods.All(check => check()) &&
            Producer.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info &&
            info.Target == _target && info.Slots.SequenceEqual(_slots);
    }

    internal static Witness? Record(Node store, HAssign assignment, Node receiver,
        MethodDef caller, MethodAbi callerAbi, MethodAbi sourceAbi, Function function,
        HBlock hir, IReadOnlyList<HBlock> hirBlocks, LayoutCalculator layouts,
        SigFactory sigs, Func<bool> bound)
    {
        if (store.In.Length != 2 || store.In[1] is not { Op: Op.Proj, In.Length: 1 } projection ||
            assignment.Target is not HField { Object: HArg { Index: -1, Type: { } ownerType } owner,
                Type: { } type } target || assignment.Value is not HCall invocation) return null;
        Func<bool>? metadata = CaptureMetadata(layouts, caller, invocation.Method, ownerType, type);
        if (metadata == null) return null;
        var p = new Witness
        {
            Store = store, Address = store.In[0], Projection = projection,
            Producer = projection.In[0], Receiver = receiver, Assignment = assignment,
            Target = target, Owner = owner, Invocation = invocation, Caller = caller,
            CallerAbi = callerAbi, SourceAbi = sourceAbi, Function = function,
            Hir = hir, HirBlocks = hirBlocks, OwnerType = ownerType, Type = type,
            Layouts = layouts, Sigs = sigs, Bound = bound, MetadataUnchanged = metadata,
        };
        if (!Validate(p, out _, out _)) return null;
        p.Freeze();
        return p.Unchanged() ? p : null;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!p.Unchanged() || !Validate(p, out Block? block, out int offset) ||
            !ReferenceEquals(current, p.Hir) || address == null ||
            call is not { Dead: false, Type: VT.None, Addr: > 0,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !At(address, p.Receiver, null, out long marked) || marked != offset) return false;
        foreach (Node node in Nodes(p.Function))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 && used(node) &&
                (ReferenceEquals(node.In[0], call) ||
                 ReferenceEquals(node.In[0], p.Producer) && !ReferenceEquals(node, p.Projection))) return false;
        int before = block!.Nodes.IndexOf(p.Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out int offset)
    {
        block = null; offset = 0;
        if (!p.Bound() || !p.MetadataUnchanged() ||
            !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) ||
            p.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null,
                In.Length: 2, Addr: > 0, Block: { } native } ||
            !p.Function.Blocks.Contains(native) ||
            !ReferenceEquals(p.Store.In[0], p.Address) || !ReferenceEquals(p.Store.In[1], p.Projection) ||
            p.Producer is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0 } ||
            !ReferenceEquals(p.Producer.Block, native) ||
            p.Projection is not { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
            p.Projection.Imm != CallResult.IntReturn ||
            !ReferenceEquals(p.Projection.In[0], p.Producer) || !ReferenceEquals(p.Projection.Block, native) ||
            p.Receiver is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } ||
            !CallerThis(p) || !WholeAggregateCallArgumentProof.DirectMethod(p.Producer, p.Invocation.Method) ||
            !Return(p) || !Invocation(p) || !Value(p.OwnerType) || !Value(p.Type) ||
            !ReferenceEquals(p.Assignment.Target, p.Target) || !ReferenceEquals(p.Assignment.Value, p.Invocation) ||
            !ReferenceEquals(p.Target.Object, p.Owner) || p.Owner.Index != -1 || p.Owner.Type != p.OwnerType ||
            p.Target.Type != p.Type || p.Assignment.Address != p.Store.Addr ||
            p.Hir.Scope != native.Scope || !p.HirBlocks.Contains(p.Hir) ||
            p.Hir.Statements.Count == 0 || !ReferenceEquals(p.Hir.Statements[^1], p.Assignment) ||
            !ParametricReferenceFieldLayout.CompleteLayout(p.OwnerType, p.Layouts, p.Sigs) ||
            !SingleReference(p.Type, p, 0)) return false;

        TypeDef owner = p.OwnerType.Definition!;
        TypeLayout layout = p.Layouts.Of(p.OwnerType);
        if (p.Target.Field.IsStatic || !ReferenceEquals(p.Target.Field.DeclaringType, owner) ||
            !owner.Fields.Contains(p.Target.Field) || p.Target.Field.Type != p.Type ||
            p.Target.DeclaringType != null && p.Target.DeclaringType != p.OwnerType) return false;
        FieldSlot[] slots = layout.Fields.Where(s => ReferenceEquals(s.Field, p.Target.Field)).ToArray();
        if (slots.Length != 1 || slots[0].Type != p.Type || slots[0].Size != 8 ||
            slots[0].Offset < 0 || slots[0].Offset % 8 != 0 || slots[0].Offset > layout.Size - 8 ||
            slots[0].Offset != p.Target.Field.Offset - 16 ||
            !At(p.Address, p.Receiver, null, out long stored) || stored != slots[0].Offset) return false;
        offset = slots[0].Offset;
        int produced = native.Nodes.IndexOf(p.Producer), projected = native.Nodes.IndexOf(p.Projection),
            written = native.Nodes.IndexOf(p.Store);
        if (produced < 0 || projected <= produced || written <= projected) return false;
        for (int i = produced + 1; i < written; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect) return false;
        // This entry covers an original inlined call result, not a reloaded or
        // aliased snapshot. It has exactly one native consumer, the complete store.
        int uses = 0;
        foreach (Node user in Nodes(p.Function))
        {
            if (user.Dead) continue;
            foreach (Node input in user.In)
                if (ReferenceEquals(input, p.Projection))
                {
                    if (!ReferenceEquals(user, p.Store)) return false;
                    uses++;
                }
        }
        if (uses != 1) return false;
        int calls = 0, assignments = 0; bool hidden = false;
        foreach (HStmt statement in p.HirBlocks.SelectMany(b => b.Statements))
        {
            if (ReferenceEquals(statement, p.Assignment)) assignments++;
            FinallyFolding.Visit(statement, expression =>
            {
                if (ReferenceEquals(expression, p.Invocation)) calls++;
                if (expression is HCachedDelegate cached &&
                    (!cached.Cache.Field.IsStatic || cached.Cache.Object != null)) hidden = true;
            });
        }
        if (calls != 1 || assignments != 1 || hidden) return false;
        block = native; return true;
    }

    private static bool CallerThis(Witness p)
    {
        if (p.Caller.IsStatic || p.Caller.IsGenericDefinition || p.Caller.DeclaringType.Sig != p.OwnerType ||
            !p.CallerAbi.Known || p.CallerAbi.UsesFullySharedRuntime || p.CallerAbi.UsesFullySharedReturnBuffer ||
            p.CallerAbi.Params.Count(a => a.Role == ParamRole.This) != 1 ||
            p.CallerAbi.This is not { Pass: PassKind.Integer, ArgumentIndex: -1,
                Count: 1, Size: 8, IsDouble: false, Position: 0 } receiver ||
            receiver.Type != p.OwnerType || p.Function.Regs.IntArgs.Length == 0 ||
            !p.Function.Params.TryGetValue(p.Function.Regs.IntArgs[0], out Node? parameter)) return false;
        return ReferenceEquals(parameter, p.Receiver);
    }

    private static bool Return(Witness p) => p.SourceAbi is
        { Known: true, UsesFullySharedRuntime: false, UsesFullySharedReturnBuffer: false,
          Return: ReturnKind.StructInRegister, ReturnSize: 8, ReturnCount: 1, ReturnIsDouble: false } &&
        p.SourceAbi.ReturnBuffer == null && p.SourceAbi.ReturnType == p.Type &&
        p.Invocation.Method.ReturnType == p.Type;

    private static bool Invocation(Witness p) => p.Invocation.Type == p.Type &&
        !p.Invocation.Virtual && p.Invocation.Constrained == null && p.Invocation.ReceiverIndependentTarget == null &&
        p.Invocation.Alternatives.Count == 0 && p.Invocation.MethodArguments.Length == 0 &&
        p.Invocation.Arguments.Length == p.Invocation.Method.Parameters.Length &&
        p.Invocation.Method.IsStatic == (p.Invocation.This == null) &&
        (p.Invocation.DeclaringType == null || p.Invocation.DeclaringType == p.Invocation.Method.DeclaringType.Sig);

    private static bool Value(TypeSig type) => type is TypeDefSig
        { Definition: { IsValueType: true, IsEnum: false, IsByRefLike: false, GenericParameters.Length: 0 } };

    private static bool SingleReference(TypeSig type, Witness p, int depth)
    {
        if (depth >= 12 || !Value(type) ||
            !ParametricReferenceFieldLayout.CompleteLayout(type, p.Layouts, p.Sigs) ||
            p.Layouts.SizeOf(type) is not { Known: true, Size: 8 }) return false;
        TypeLayout layout = p.Layouts.Of(type);
        if (!layout.Known || layout.Size != 8 || layout.Fields.Length != 1) return false;
        FieldSlot leaf = layout.Fields[0];
        if (leaf.Offset != 0 || leaf.Size != 8 || leaf.Field.Offset != 16 ||
            leaf.Field.Type != leaf.Type || leaf.Type.ContainsGenericParameter ||
            p.Layouts.SizeOf(leaf.Type) is not { Known: true, Size: 8 }) return false;
        return ParametricReferenceFieldLayout.Reference(leaf.Type) || SingleReference(leaf.Type, p, depth + 1);
    }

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

    private static IEnumerable<Node> Nodes(Function function) =>
        function.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes));

    // LayoutCalculator and the calling-convention cache retain signature objects.
    // Freeze their raw graph as well as field layouts; an in-place generic argument
    // or array/byref element edit must not reuse this witness through a cached key.
    internal static Func<bool>? CaptureMetadata(LayoutCalculator layouts, MethodDef caller,
        MethodDef source, TypeSig owner, TypeSig result)
    {
        var roots = new List<TypeSig>();
        var seen = new HashSet<TypeSig>(); var active = new HashSet<TypeSig>();
        var checks = new List<Func<bool>>();
        bool Visit(TypeSig type, int depth)
        {
            if (depth >= 16 || seen.Count >= 128 || active.Contains(type) || type is GenericParamSig) return false;
            if (!seen.Add(type)) return true;
            active.Add(type); roots.Add(type);
            try
            {
                if (type is GenericInstSig generic)
                {
                    TypeSig[] arguments = generic.Arguments.ToArray();
                    checks.Add(() => generic.Arguments.SequenceEqual(arguments));
                    foreach (TypeSig argument in arguments)
                        if (!Visit(argument, depth + 1)) return false;
                }
                TypeSig? element = type.ElementType;
                checks.Add(() => ReferenceEquals(type.ElementType, element));
                return element == null || Visit(element, depth + 1);
            }
            finally { active.Remove(type); }
        }
        TypeSig[] signatures = [owner, result, source.DeclaringType.Sig, caller.ReturnType, source.ReturnType,
            .. source.Parameters.Select(p => p.Type), .. caller.Parameters.Select(p => p.Type)];
        if (!signatures.All(type => Visit(type, 0))) return null;
        Func<bool>? layout = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, roots.ToArray());
        return layout == null ? null : () => layout() && checks.All(check => check());
    }

    internal static Func<bool> MethodUnchanged(MethodDef method)
    {
        var flags = method.Flags; TypeDef owner = method.DeclaringType;
        TypeSig result = method.ReturnType; ulong address = method.Address;
        GenericParam[] generic = method.GenericParameters.ToArray();
        ParamDef[] parameters = method.Parameters.ToArray();
        var parts = parameters.Select(p => (Parameter: p, p.Type, p.Position, p.Attrs)).ToArray();
        return () => method.Flags == flags && ReferenceEquals(method.DeclaringType, owner) &&
            ReferenceEquals(method.ReturnType, result) && method.Address == address &&
            method.GenericParameters.SequenceEqual(generic) && method.Parameters.SequenceEqual(parameters) &&
            parts.All(p => ReferenceEquals(p.Parameter.Type, p.Type) &&
                p.Parameter.Position == p.Position && p.Parameter.Attrs == p.Attrs);
    }
}
