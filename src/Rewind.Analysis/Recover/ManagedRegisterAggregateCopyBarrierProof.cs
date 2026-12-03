using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A complete, retained 16-byte call result is copied from x0/x1 into one
/// already typed frame aggregate. Only the mark of its sole complete reference
/// leaf is redundant. The call, source snapshot, stores and their order stay put.
/// </summary>
internal static class ManagedRegisterAggregateCopyBarrierProof
{
    internal sealed record Write(HAssign Assignment, HExpr Target, HExpr Value);
    internal sealed record Lane(Node Store, Node Address, Node Projection, Write[] Writes);
    private sealed record Link(HField Expression, HExpr Receiver, FieldDef Field,
        TypeSig Owner, TypeSig Type, TypeSig? Annotation, int Offset, int Size);
    private sealed record Leaf(FieldDef[] Path, TypeSig Type, int Offset, int Size, bool Reference);
    private sealed record Native(Node Node, Op Operation, VT Type, long Immediate, object? Auxiliary,
        Node[] Inputs, Block? Block, ulong Address);
    internal sealed class Witness
    {
        internal required Lane[] Lanes;
        internal required Node Producer, Stack;
        internal required HAssign SourceAssignment;
        internal required HCall Invocation;
        internal required HVar Snapshot;
        internal required HLocal Owner;
        internal required HExpr Target;
        internal required HBlock Hir;
        internal required IReadOnlyList<HBlock> HirBlocks;
        internal required Function Function;
        internal required MethodAbi Abi;
        internal required TypeSig Type, OwnerType;
        internal required LayoutCalculator Layouts;
        internal required SigFactory Sigs;
        internal required int FrameOffset;
        internal required Func<bool> Bound;
        internal required Func<bool> MetadataUnchanged;
        private Native[] _native = [];
        private Link[][] _paths = [];
        private HExpr? _this;
        private HExpr[] _arguments = [];
        private TypeSig? _declaring;
        private MethodDef? _method;
        private ulong _target;
        private ArgSlot[] _slots = [];

        internal void Freeze()
        {
            var nodes = new HashSet<Node> { Producer, Stack };
            foreach (Lane lane in Lanes)
            {
                nodes.Add(lane.Store); nodes.Add(lane.Projection);
                Address(lane.Address, Stack, nodes, out _);
            }
            _native = nodes.Select(n => new Native(n, n.Op, n.Type, n.Imm, n.Aux,
                n.In.ToArray(), n.Block, n.Addr)).ToArray();
            _this = Invocation.This; _arguments = Invocation.Arguments.ToArray();
            _declaring = Invocation.DeclaringType; _method = Invocation.Method;
            var info = (CallInfo)Producer.Aux!;
            _target = info.Target; _slots = info.Slots.ToArray();
            _paths = Paths(this);
        }

        internal bool Unchanged() => _native.All(n =>
            !n.Node.Dead && n.Node.Op == n.Operation && n.Node.Type == n.Type && n.Node.Imm == n.Immediate &&
            ReferenceEquals(n.Node.Aux, n.Auxiliary) && ReferenceEquals(n.Node.Block, n.Block) &&
            n.Node.Addr == n.Address && n.Node.In.SequenceEqual(n.Inputs)) &&
            ReferenceEquals(Invocation.Method, _method) && ReferenceEquals(Invocation.This, _this) &&
            ReferenceEquals(Invocation.DeclaringType, _declaring) && Invocation.Arguments.SequenceEqual(_arguments) &&
            Producer.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info &&
            info.Target == _target && info.Slots.SequenceEqual(_slots) &&
            Paths(this) is { } paths && paths.Length == _paths.Length &&
            paths.Select((path, i) => path.SequenceEqual(_paths[i])).All(same => same);
    }

    internal static Lane? Capture(Node store, IReadOnlyList<HStmt> statements)
    {
        if (store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Addr: > 0 } ||
            store.In[1] is not { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } projection ||
            projection.Imm is not (CallResult.IntReturn or CallResult.IntReturn2) ||
            statements.Count > 8 || statements.Any(s => s is not HAssign)) return null;
        return new(store, store.In[0], projection, statements.Cast<HAssign>()
            .Select(a => new Write(a, a.Target, a.Value)).ToArray());
    }

    internal static Witness? Record(Lane[] lanes, HAssign sourceAssignment, HCall invocation,
        HVar snapshot, HLocal owner, HExpr target, Node stack, int frameOffset, HBlock hir,
        IReadOnlyList<HBlock> hirBlocks, Function function, MethodAbi abi,
        LayoutCalculator layouts, SigFactory sigs, Func<bool> bound)
    {
        if (lanes.Length != 2 || owner.Type == null || target.Type == null ||
            lanes[0].Projection.In.Length != 1) return null;
        Func<bool>? metadata = CaptureMetadata(layouts, owner.Type, target.Type);
        if (metadata == null) return null;
        var p = new Witness
        {
            Lanes = lanes.ToArray(), Producer = lanes[0].Projection.In[0], Stack = stack,
            SourceAssignment = sourceAssignment, Invocation = invocation, Snapshot = snapshot,
            Owner = owner, Target = target, FrameOffset = frameOffset, Hir = hir,
            HirBlocks = hirBlocks, Function = function, Abi = abi, Type = target.Type, OwnerType = owner.Type,
            Layouts = layouts, Sigs = sigs, Bound = bound, MetadataUnchanged = metadata,
        };
        if (!Validate(p, out _, out _)) return null;
        p.Freeze();
        return p.Unchanged() ? p : null;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!p.Unchanged() || !Validate(p, out Block? block, out long referenceAt) ||
            !ReferenceEquals(current, p.Hir) || address == null ||
            call is not { Dead: false, Type: VT.None, Aux: CallInfo
                { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !Address(address, p.Stack, null, out long marked) || marked != referenceAt) return false;
        foreach (Node node in p.Function.Blocks.SelectMany(b => b.Nodes))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                (ReferenceEquals(node.In[0], call) ||
                 ReferenceEquals(node.In[0], p.Producer) &&
                    node.Imm is not (CallResult.IntReturn or CallResult.IntReturn2)) && used(node)) return false;
        int last = block!.Nodes.IndexOf(p.Lanes[^1].Store), after = block.Nodes.IndexOf(call);
        if (last < 0 || after <= last) return false;
        for (int i = last + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out long referenceAt)
    {
        block = null; referenceAt = 0;
        if (!p.Bound() || !p.MetadataUnchanged() || p.Lanes.Length != 2 ||
            !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) ||
            p.FrameOffset >= 0 || p.FrameOffset % 8 != 0 ||
            p.Stack is not { Op: Op.Param, Type: VT.I64, Dead: false, In.Length: 0, Aux: null } ||
            !p.Function.Params.TryGetValue(p.Function.Regs.StackPointer, out Node? stack) ||
            !ReferenceEquals(stack, p.Stack) ||
            p.Producer is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0, Block: { } native } ||
            !WholeAggregateCallArgumentProof.DirectMethod(p.Producer, p.Invocation.Method) ||
            !WholeAggregateCallArgumentProof.ReturnContract(p.Type, p.Invocation.Method, p.Abi) ||
            p.Invocation.Virtual || p.Invocation.Constrained != null || p.Invocation.Alternatives.Count != 0 ||
            p.Invocation.ReceiverIndependentTarget != null ||
            p.Invocation.Arguments.Length != p.Invocation.Method.Parameters.Length ||
            (p.Invocation.Method.IsStatic ? p.Invocation.This != null : p.Invocation.This == null) ||
            p.Invocation.MethodArguments.Length != 0 || p.Invocation.Type != p.Type ||
            p.Invocation.DeclaringType != null && p.Invocation.DeclaringType != p.Invocation.Method.DeclaringType.Sig ||
            !ReferenceEquals(p.SourceAssignment.Value, p.Invocation) ||
            p.SourceAssignment.Target is not HLocal held || !ReferenceEquals(held.Variable, p.Snapshot) ||
            held.Type != p.Type || p.Snapshot.Type != p.Type || !p.Snapshot.AddressTaken ||
            p.SourceAssignment.Address != p.Producer.Addr ||
            ReferenceEquals(p.Owner.Variable, p.Snapshot) || !p.Owner.Variable.AddressTaken ||
            p.Owner.Type != p.OwnerType || p.Owner.Variable.Type != p.OwnerType ||
            !ValueType(p.OwnerType) || !ValueType(p.Type) ||
            !ParametricReferenceFieldLayout.CompleteLayout(p.OwnerType, p.Layouts, p.Sigs) ||
            !ParametricReferenceFieldLayout.CompleteLayout(p.Type, p.Layouts, p.Sigs) ||
            p.Layouts.Of(p.Type).Size != 16 || p.Layouts.SizeOf(p.Type) is not { Known: true, Size: 16 } ||
            (long)p.FrameOffset + p.Layouts.Of(p.OwnerType).Size > 0 ||
            !Path(p.Target, p.Owner.Variable, p.OwnerType, p, out Link[] targetPath, out int offset) ||
            p.Target.Type != p.Type || offset % 8 != 0 || offset < 0 ||
            offset > p.Layouts.Of(p.OwnerType).Size - 16) return false;
        var leaves = new List<Leaf>();
        if (!Leaves(p.Type, 0, [], p, leaves, 0) || leaves.Count == 0 ||
            leaves.Count(l => l.Reference) != 1 ||
            leaves.Single(l => l.Reference) is not { Offset: 0, Size: 8 } ||
            leaves.Any(l => !l.Reference && (l.Offset < 8 || l.Offset + l.Size > 16))) return false;
        referenceAt = (long)p.FrameOffset + offset;
        if (!p.Function.Blocks.Contains(native) || p.Hir.Scope != native.Scope) return false;
        int callIndex = native.Nodes.IndexOf(p.Producer), previous = callIndex;
        if (callIndex < 0) return false;
        var seenLanes = new HashSet<int>();
        var seenLeaves = new HashSet<Leaf>();
        Write[] writes = p.Lanes.SelectMany(l => l.Writes).ToArray();
        bool whole = writes.Length == 1 && writes[0].Value is HLocal local &&
            ReferenceEquals(local.Variable, p.Snapshot) && local.Type == p.Type &&
            Path(writes[0].Target, p.Owner.Variable, p.OwnerType, p, out Link[] wholePath, out int wholeAt) &&
            wholeAt == offset && wholePath.Select(l => l.Field).SequenceEqual(targetPath.Select(l => l.Field)) &&
            writes[0].Target.Type == p.Type;
        if (whole && writes[0].Assignment.Address != p.Lanes[^1].Store.Addr) return false;
        foreach (Lane lane in p.Lanes)
        {
            if (lane.Store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2, Addr: > 0 } ||
                !ReferenceEquals(lane.Store.Block, native) || !ReferenceEquals(lane.Store.In[0], lane.Address) ||
                !ReferenceEquals(lane.Store.In[1], lane.Projection) ||
                lane.Projection is not { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
                !ReferenceEquals(lane.Projection.Block, native) ||
                !ReferenceEquals(lane.Projection.In[0], p.Producer) ||
                !Address(lane.Address, p.Stack, null, out long stored)) return false;
            int part = lane.Projection.Imm == CallResult.IntReturn ? 0 :
                lane.Projection.Imm == CallResult.IntReturn2 ? 8 : -1;
            int projected = native.Nodes.IndexOf(lane.Projection), si = native.Nodes.IndexOf(lane.Store);
            if (part < 0 || !seenLanes.Add(part) || stored != referenceAt + part ||
                projected <= callIndex || projected >= si || si <= previous) return false;
            previous = si;
            foreach (Write write in lane.Writes)
            {
                if (!ReferenceEquals(write.Assignment.Target, write.Target) ||
                    !ReferenceEquals(write.Assignment.Value, write.Value) ||
                    write.Assignment.Address != lane.Store.Addr) return false;
                if (whole) continue;
                if (!Path(write.Target, p.Owner.Variable, p.OwnerType, p, out Link[] to, out int toAt) ||
                    !Path(write.Value, p.Snapshot, p.Type, p, out Link[] from, out int fromAt)) return false;
                Leaf? leaf = leaves.SingleOrDefault(l => l.Offset == fromAt &&
                    l.Path.SequenceEqual(from.Select(link => link.Field)));
                if (leaf == null || !seenLeaves.Add(leaf) ||
                    write.Target.Type != leaf.Type || write.Value.Type != leaf.Type ||
                    toAt != offset + fromAt || fromAt < part || fromAt + leaf.Size > part + 8 ||
                    !to.Select(link => link.Field).SequenceEqual(targetPath.Select(link => link.Field).Concat(leaf.Path))) return false;
            }
        }
        if (!whole && seenLeaves.Count != leaves.Count || seenLanes.Count != 2 || writes.Length == 0) return false;
        for (int i = callIndex + 1; i <= previous; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect &&
                !p.Lanes.Any(lane => ReferenceEquals(lane.Store, native.Nodes[i]))) return false;
        int start = p.Hir.Statements.Count - writes.Length - 1;
        if (start < 0 || !ReferenceEquals(p.Hir.Statements[start], p.SourceAssignment)) return false;
        for (int i = 0; i < writes.Length; i++)
            if (!ReferenceEquals(p.Hir.Statements[start + i + 1], writes[i].Assignment)) return false;
        int definitions = 0; bool escaped = false;
        foreach (HStmt statement in p.HirBlocks.SelectMany(b => b.Statements))
        {
            if (statement is HAssign { Target: HLocal assigned } && ReferenceEquals(assigned.Variable, p.Snapshot)) definitions++;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf address && ConstructorFolding.Mentions(address.Target, p.Snapshot)) escaped = true;
                if (expression is HCachedDelegate cached && (!cached.Cache.Field.IsStatic || cached.Cache.Object != null)) escaped = true;
            });
        }
        if (definitions != 1 || escaped) return false;
        block = native; return true;
    }

    private static bool Path(HExpr expression, HVar variable, TypeSig rootType, Witness p,
        out Link[] links, out int offset)
    {
        var result = new List<Link>(); offset = 0;
        HExpr current = expression;
        for (int depth = 0; depth < 12; depth++)
        {
            if (current is HLocal local)
            {
                links = result.AsEnumerable().Reverse().ToArray();
                return ReferenceEquals(local.Variable, variable) && local.Type == rootType && variable.Type == rootType;
            }
            if (current is not HField { Object: { Type: { } owner } receiver, Type: { } type } field ||
                !ValueType(owner) || field.Field.IsStatic ||
                !ReferenceEquals(field.Field.DeclaringType, owner.Definition) ||
                field.DeclaringType != null && field.DeclaringType != owner ||
                owner is GenericInstSig && field.DeclaringType != owner ||
                !ParametricReferenceFieldLayout.CompleteLayout(owner, p.Layouts, p.Sigs)) break;
            FieldSlot[] slots = p.Layouts.Of(owner).Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
            if (slots.Length != 1 || slots[0].Type != type || slots[0].Offset < 0) break;
            FieldSlot slot = slots[0];
            offset += slot.Offset;
            result.Add(new(field, receiver, field.Field, owner, type, field.DeclaringType, slot.Offset, slot.Size));
            current = receiver;
        }
        links = []; offset = 0; return false;
    }

    private static Link[][] Paths(Witness p)
    {
        var paths = new List<Link[]>();
        if (!Path(p.Target, p.Owner.Variable, p.OwnerType, p, out Link[] target, out _)) return [];
        paths.Add(target);
        foreach (Write write in p.Lanes.SelectMany(l => l.Writes))
        {
            if (!Path(write.Target, p.Owner.Variable, p.OwnerType, p, out Link[] to, out _) ||
                !Path(write.Value, p.Snapshot, p.Type, p, out Link[] from, out _)) return [];
            paths.Add(to); paths.Add(from);
        }
        return paths.ToArray();
    }

    private static bool Leaves(TypeSig type, int at, FieldDef[] path, Witness p, List<Leaf> leaves, int depth)
    {
        if (depth >= 12 || type.ContainsGenericParameter || p.Layouts.SizeOf(type) is not { Known: true } extent) return false;
        if (ParametricReferenceFieldLayout.Reference(type))
        {
            if (extent.Size != 8 || at % 8 != 0) return false;
            leaves.Add(new(path, type, at, 8, true)); return true;
        }
        if (type is PrimitiveSig primitive && primitive.Element is not (Il2CppTypeEnum.Void or Il2CppTypeEnum.TypedByRef) ||
            type.Definition is { IsEnum: true } && !type.ContainsGenericParameter)
        {
            if (extent.Size is not (1 or 2 or 4 or 8)) return false;
            leaves.Add(new(path, type, at, extent.Size, false)); return true;
        }
        if (!ValueType(type) || !ParametricReferenceFieldLayout.CompleteLayout(type, p.Layouts, p.Sigs)) return false;
        foreach (FieldSlot field in p.Layouts.Of(type).Fields.OrderBy(f => f.Offset))
            if (!Leaves(field.Type, at + field.Offset, [.. path, field.Field], p, leaves, depth + 1)) return false;
        return true;
    }

    private static bool ValueType(TypeSig type) => type is not PrimitiveSig && !type.ContainsGenericParameter &&
        type.Definition is { IsValueType: true, IsEnum: false, IsByRefLike: false } &&
        type is TypeDefSig or GenericInstSig;

    private static bool Address(Node node, Node stack, HashSet<Node>? nodes, out long offset, int depth = 0)
    {
        offset = 0;
        if (depth >= 12 || node.Dead || node.Type != VT.I64 || node.Aux != null) return false;
        nodes?.Add(node);
        if (ReferenceEquals(node, stack)) return true;
        if (node.Op is not (Op.Add or Op.Sub) || node.In.Length != 2 ||
            node.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } constant ||
            !Address(node.In[0], stack, nodes, out long prior, depth + 1)) return false;
        nodes?.Add(constant);
        try { offset = node.Op == Op.Add ? checked(prior + constant.Imm) : checked(prior - constant.Imm); return true; }
        catch (OverflowException) { return false; }
    }

    internal static Func<bool>? CaptureMetadata(LayoutCalculator layouts, params TypeSig[] roots)
    {
        var checks = new List<Func<bool>>();
        var seen = new HashSet<TypeSig>(); var definitions = new HashSet<TypeDef>();
        var rawSeen = new HashSet<(TypeSig Type, TypeDef Owner)>();
        bool RawSignature(TypeSig signature, TypeDef owner, int depth)
        {
            if (depth >= 16 || rawSeen.Count >= 128 || checks.Count >= 1024) return false;
            if (!rawSeen.Add((signature, owner))) return true;
            if (signature is GenericParamSig variable)
            {
                GenericParam parameter = variable.Parameter;
                if (parameter.IsMethodParameter || parameter.OwnerMethod != null ||
                    !ReferenceEquals(parameter.OwnerType, owner) || parameter.Position < 0 ||
                    parameter.Position >= owner.GenericParameters.Length ||
                    !ReferenceEquals(owner.GenericParameters[parameter.Position], parameter)) return false;
                int index = parameter.Index, position = parameter.Position; var flags = parameter.Flags;
                checks.Add(() => parameter.Index == index && parameter.Position == position && parameter.Flags == flags &&
                    !parameter.IsMethodParameter && parameter.OwnerMethod == null && ReferenceEquals(parameter.OwnerType, owner) &&
                    position < owner.GenericParameters.Length && ReferenceEquals(owner.GenericParameters[position], parameter));
                return true;
            }
            if (signature is GenericInstSig generic)
            {
                TypeSig[] arguments = generic.Arguments.ToArray();
                checks.Add(() => generic.Arguments.SequenceEqual(arguments));
                foreach (TypeSig argument in arguments)
                    if (!RawSignature(argument, owner, depth + 1)) return false;
            }
            else if (signature.ElementType is { } element)
            {
                checks.Add(() => ReferenceEquals(signature.ElementType, element));
                if (!RawSignature(element, owner, depth + 1)) return false;
            }
            return true;
        }
        bool Visit(TypeSig type, int depth)
        {
            if (depth >= 16 || seen.Count >= 128 || checks.Count >= 1024 || type.ContainsGenericParameter) return false;
            if (!seen.Add(type)) return true;
            if (type is GenericInstSig generic)
            {
                TypeSig[] args = generic.Arguments.ToArray(); checks.Add(() => generic.Arguments.SequenceEqual(args));
                foreach (TypeSig argument in args) if (!Visit(argument, depth + 1)) return false;
            }
            if (type.Definition is not { } d || !definitions.Add(d)) return true;
            uint flags = d.Flags; var sizes = d.Sizes; int packing = d.PackingSize;
            bool value = d.IsValueType, enumeration = d.IsEnum, byref = d.IsByRefLike,
                defaultPack = d.PackingSizeIsDefault, defaultSize = d.ClassSizeIsDefault;
            TypeSig? baseType = d.BaseType, underlying = d.EnumUnderlyingType;
            GenericParam[] parameters = d.GenericParameters.ToArray();
            checks.Add(() => d.Flags == flags && d.Sizes.Equals(sizes) && d.PackingSize == packing &&
                d.IsValueType == value && d.IsEnum == enumeration && d.IsByRefLike == byref &&
                d.PackingSizeIsDefault == defaultPack && d.ClassSizeIsDefault == defaultSize &&
                ReferenceEquals(d.BaseType, baseType) && ReferenceEquals(d.EnumUnderlyingType, underlying) &&
                d.GenericParameters.SequenceEqual(parameters));
            foreach (GenericParam parameter in parameters)
            {
                int index = parameter.Index, position = parameter.Position; var attrs = parameter.Flags;
                TypeDef? owner = parameter.OwnerType; MethodDef? method = parameter.OwnerMethod;
                bool isMethod = parameter.IsMethodParameter;
                checks.Add(() => parameter.Index == index && parameter.Position == position && parameter.Flags == attrs &&
                    ReferenceEquals(parameter.OwnerType, owner) && ReferenceEquals(parameter.OwnerMethod, method) &&
                    parameter.IsMethodParameter == isMethod);
            }
            if (!value) return true;
            FieldDef[] fields = d.Fields.ToArray(); checks.Add(() => d.Fields.SequenceEqual(fields));
            foreach (FieldDef field in fields)
            {
                if (checks.Count >= 1024) return false;
                int offset = field.Offset; var attrs = field.Attrs; TypeSig raw = field.Type; TypeDef owner = field.DeclaringType;
                checks.Add(() => field.Offset == offset && field.Attrs == attrs &&
                    ReferenceEquals(field.Type, raw) && ReferenceEquals(field.DeclaringType, owner));
                // Substitution is positional; a foreign raw VAR at the same position
                // must neither authorize a field nor survive through a cached layout.
                if (!RawSignature(raw, owner, depth + 1)) return false;
            }
            // The instantiated layout closes generic field signatures. Freeze the
            // intermediate nested definitions as well as the root and return type.
            foreach (FieldSlot field in layouts.Of(type).Fields)
                if (!Visit(field.Type, depth + 1)) return false;
            return true;
        }
        return roots.All(root => Visit(root, 0)) ? () => checks.All(check => check()) : null;
    }
}
