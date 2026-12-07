using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A retained complete register aggregate store into an ordinary managed object's
/// field already writes every reference leaf through the CLR. Observe the actual
/// producer, original lane order and retained assignments. Never emit or move them.
/// </summary>
internal static partial class ManagedObjectAggregateStoreBarrierProof
{
    internal sealed record Leaf(FieldDef[] Path, TypeSig Type, int Offset, int Size, bool Reference);
    internal sealed record Lane(Node Store, Node Projection, int Offset);
    internal sealed record Source(Node Producer, HCall Invocation, MethodAbi Abi,
        HBlock EmittedIn, HLocal? Snapshot, HAssign? Assignment);
    private sealed record Native(Node Node, Op Op, VT Type, long Immediate, object? Auxiliary,
        Node[] Inputs, Block? Block, ulong Address);

    internal sealed class Witness
    {
        internal required Function Function;
        internal required Cfg Cfg;
        internal required HMethod Body;
        internal required HBlock Hir;
        internal required HField Target;
        internal required HExpr Owner;
        internal required Node NativeOwner;
        internal PhiOwnerWitness? PhiOwner;
        internal required Source Source;
        internal required Lane[] Lanes;
        internal required HAssign[] Writes;
        internal required TypeSig OwnerType, Type;
        internal required LayoutCalculator Layouts;
        internal required SigFactory Sigs;
        internal required Func<bool> Bound, MetadataUnchanged;
        internal required int Size;
        private Native[] _native = [];
        private Func<bool>[] _checks = [];

        internal void Freeze()
        {
            var nodes = new HashSet<Node> { NativeOwner, Source.Producer };
            foreach (Node input in Source.Producer.In) nodes.Add(input);
            foreach (Lane lane in Lanes)
            {
                nodes.Add(lane.Store); nodes.Add(lane.Projection);
                Address(lane.Store.In[0], NativeOwner, nodes, out _);
            }
            _native = nodes.Select(n => new Native(n, n.Op, n.Type, n.Imm,
                n.Aux, n.In.ToArray(), n.Block, n.Addr)).ToArray();
            var checks = new List<Func<bool>> {
                ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(Body.Method),
                ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(Source.Invocation.Method),
            };
            foreach (HBlock block in new[] { Hir, Source.EmittedIn }.Distinct())
            {
                HStmt[] statements = block.Statements.ToArray(); int scope = block.Scope;
                checks.Add(() => block.Scope == scope && block.Statements.SequenceEqual(statements));
                foreach (HStmt statement in statements)
                {
                    ulong pc = statement.Address;
                    checks.Add(() => statement.Address == pc);
                    if (statement is HAssign a)
                    {
                        HExpr to = a.Target, from = a.Value;
                        checks.Add(() => ReferenceEquals(a.Target, to) && ReferenceEquals(a.Value, from));
                    }
                    FinallyFolding.Visit(statement, e => FreezeExpression(e, checks));
                }
            }
            if (PhiOwner is { } phiOwner) checks.Add(phiOwner.Current);
            FreezeExpression(Owner, checks);
            FreezeExpression(Target, checks);
            if (Source.Snapshot is { } snapshot) FreezeExpression(snapshot, checks);
            var info = (CallInfo)Source.Producer.Aux!;
            ulong target = info.Target; bool indirect = info.Indirect, noReturn = info.NoReturn;
            string? intrinsic = info.Intrinsic; ArgSlot[] slots = info.Slots.ToArray();
            var speculative = info.SpeculativeStackInputs; var entries = speculative?.ToArray();
            checks.Add(() => ReferenceEquals(Source.Producer.Aux, info) && info.Target == target &&
                info.Indirect == indirect && info.NoReturn == noReturn && info.Intrinsic == intrinsic &&
                info.Slots.SequenceEqual(slots) && ReferenceEquals(info.SpeculativeStackInputs, speculative) &&
                (speculative == null || speculative.SequenceEqual(entries!)));
            MethodAbi abi = Source.Abi;
            bool known = abi.Known, shared = abi.UsesFullySharedRuntime, buffer = abi.UsesFullySharedReturnBuffer;
            ReturnKind kind = abi.Return; TypeSig type = abi.ReturnType;
            int size = abi.ReturnSize, count = abi.ReturnCount; bool floating = abi.ReturnIsDouble;
            AbiParam[] parameters = abi.Params.ToArray();
            checks.Add(() => abi.Known == known && abi.UsesFullySharedRuntime == shared &&
                abi.UsesFullySharedReturnBuffer == buffer && abi.Return == kind && abi.ReturnType == type &&
                abi.ReturnSize == size && abi.ReturnCount == count && abi.ReturnIsDouble == floating &&
                abi.Params.SequenceEqual(parameters));
            Block[] blocks = Function.Blocks.ToArray();
            checks.Add(() => Function.Blocks.SequenceEqual(blocks));
            foreach (Block block in blocks)
            {
                Block[] before = block.Preds.ToArray(), after = block.Succs.ToArray();
                int scope = block.Scope;
                checks.Add(() => block.Scope == scope && block.Preds.SequenceEqual(before) &&
                    block.Succs.SequenceEqual(after));
            }
            _checks = checks.ToArray();
        }

        internal bool Unchanged() => _checks.All(check => check()) && _native.All(n =>
            !n.Node.Dead && n.Node.Op == n.Op && n.Node.Type == n.Type &&
            n.Node.Imm == n.Immediate && ReferenceEquals(n.Node.Aux, n.Auxiliary) &&
            n.Node.In.SequenceEqual(n.Inputs) && ReferenceEquals(n.Node.Block, n.Block) &&
            n.Node.Addr == n.Address);
    }

    internal static Witness? Record(Function function, Cfg cfg, HMethod body, HBlock hir,
        HField target, Node nativeOwner, Source source, Lane[] lanes, HAssign[] writes,
        LayoutCalculator layouts, SigFactory sigs, Func<bool> bound, PhiOwnerWitness? phiOwner = null)
    {
        if (target.Object is not { Type: { } ownerType } owner || target.Type is not { } type ||
            !Layout(type, layouts, sigs, out int size, out _) ||
            CaptureMetadata(ownerType, type, source, layouts, sigs) is not { } metadata) return null;
        var p = new Witness {
            Function = function, Cfg = cfg, Body = body, Hir = hir, Target = target,
            Owner = owner, NativeOwner = nativeOwner, Source = source, Lanes = lanes,
            Writes = writes, OwnerType = ownerType, Type = type, Size = size,
            Layouts = layouts, Sigs = sigs, Bound = bound, MetadataUnchanged = metadata, PhiOwner = phiOwner,
        };
        if (!Validate(p, out _, out _)) return null;
        p.Freeze();
        return p.Unchanged() ? p : null;
    }

    internal static bool CanElide(Witness p, Node call, Node? address, HBlock current,
        bool managedVoid, Func<Node, bool> used)
    {
        if (!p.Unchanged() || !Validate(p, out Block? block, out int referenceAt) ||
            address == null || !ReferenceEquals(current, p.Hir) ||
            call is not { Dead: false, Type: VT.None, Addr: > 0,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            call.Op is not (Op.Call or Op.TailCall) || !ReferenceEquals(call.Block, block) ||
            call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !Address(address, p.NativeOwner, null, out long marked) || marked != referenceAt) return false;
        foreach (Node node in Nodes(p.Function))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 && used(node) &&
                (ReferenceEquals(node.In[0], call) ||
                 ReferenceEquals(node.In[0], p.Source.Producer) &&
                 !p.Lanes.Any(lane => ReferenceEquals(lane.Projection, node)))) return false;
        int before = block!.Nodes.IndexOf(p.Lanes[^1].Store), after = block.Nodes.IndexOf(call);
        if (before < 0 || after <= before) return false;
        for (int i = before + 1; i < after; i++)
            if (!block.Nodes[i].Dead && block.Nodes[i].IsEffect) return false;
        return true;
    }

    private static bool Validate(Witness p, out Block? block, out int referenceAt)
    {
        block = null; referenceAt = 0;
        if (!p.Bound() || !p.MetadataUnchanged() ||
            !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) ||
            !ReferenceOwner(p.OwnerType) || !Stable(p.Owner, p.OwnerType) ||
            !ReferenceEquals(p.Target.Object, p.Owner) || p.Target.Type != p.Type ||
            !Layout(p.Type, p.Layouts, p.Sigs, out int size, out Leaf[] leaves) || size != p.Size ||
            !ObjectField(p.Target, p.OwnerType, p.Layouts, p.Sigs, out int at, out int width) ||
            width != size || p.Lanes.Length != size / 8 || p.Writes.Length == 0 ||
            p.Lanes[0].Store.Block is not { } native || !p.Function.Blocks.Contains(native) ||
            p.Hir.Scope != native.Scope || !p.Body.Blocks.Contains(p.Hir) ||
            !RetainedSource(p, native) || !OwnerStable(p, native)) return false;
        referenceAt = at + leaves.Single(l => l.Reference).Offset;
        var offsets = new HashSet<int>();
        int previous = -1;
        foreach (Lane lane in p.Lanes)
        {
            if (lane.Store is not { Op: Op.Store, Type: VT.None, Aux: null,
                    Dead: false, In.Length: 2, Addr: > 0 } ||
                !ReferenceEquals(lane.Store.Block, native) ||
                !ReferenceEquals(lane.Store.In[1], lane.Projection) ||
                lane.Projection is not { Op: Op.Proj, Type: VT.I64, Aux: null,
                    Dead: false, In.Length: 1 } ||
                !ReferenceEquals(lane.Projection.In[0], p.Source.Producer) ||
                !ReferenceEquals(lane.Projection.Block, p.Source.Producer.Block) ||
                lane.Offset != (lane.Projection.Imm == CallResult.IntReturn ? 0 :
                    lane.Projection.Imm == CallResult.IntReturn2 ? 8 : -1) ||
                lane.Offset < 0 || lane.Offset >= size || !offsets.Add(lane.Offset) ||
                !Address(lane.Store.In[0], p.NativeOwner, null, out long written) ||
                written != at + lane.Offset) return false;
            int index = native.Nodes.IndexOf(lane.Store);
            if (index < 0 || index <= previous) return false;
            previous = index;
        }
        int first = native.Nodes.IndexOf(p.Lanes[0].Store);
        for (int i = first; i <= previous; i++)
            if (!native.Nodes[i].Dead && native.Nodes[i].IsEffect &&
                !p.Lanes.Any(lane => ReferenceEquals(lane.Store, native.Nodes[i]))) return false;
        if (!Writes(p, leaves, at)) return false;
        block = native; return true;
    }

    private static bool RetainedSource(Witness p, Block consumer)
    {
        Source s = p.Source;
        if (s.Producer is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0,
                Block: { } from, Aux: CallInfo { Target: > 0, Indirect: false,
                    Intrinsic: null, NoReturn: false } info } ||
            !p.Function.Blocks.Contains(from) || !p.Cfg.IsReachable(from) || !p.Cfg.IsReachable(consumer) ||
            from.Scope != consumer.Scope || s.EmittedIn.Scope != from.Scope ||
            !p.Body.Blocks.Contains(s.EmittedIn) || info.Slots.Count != s.Producer.In.Length ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            s.Invocation.Method.IsVirtual || s.Invocation.Method.IsAbstract || s.Invocation.Method.IsConstructor ||
            (s.Invocation.Method.Flags & MethodDef.PInvokeImpl) != 0 ||
            s.Invocation.Virtual || s.Invocation.Constrained != null ||
            s.Invocation.ReceiverIndependentTarget != null || s.Invocation.Alternatives.Count != 0 ||
            s.Invocation.Method.IsStatic != (s.Invocation.This == null) ||
            s.Invocation.Arguments.Length != s.Invocation.Method.Parameters.Length ||
            s.Invocation.Type != p.Type || !s.Abi.Known ||
            s.Abi.UsesFullySharedRuntime || s.Abi.UsesFullySharedReturnBuffer ||
            s.Abi.ReturnBuffer != null || s.Abi.ReturnIsDouble ||
            s.Abi.ReturnSize != p.Size || s.Abi.ReturnType != p.Type ||
            s.Abi.Return != (p.Size == 8 ? ReturnKind.StructInRegister : ReturnKind.StructInRegisterPair))
            return false;
        TypeSig[] classes = s.Invocation.DeclaringType is GenericInstSig generic ? generic.Arguments : [];
        if (classes.Length != s.Invocation.Method.DeclaringType.GenericParameters.Length ||
            s.Invocation.MethodArguments.Length != s.Invocation.Method.GenericParameters.Length ||
            classes.Concat(s.Invocation.MethodArguments).Any(t => t.ContainsGenericParameter) ||
            p.Sigs.Substitute(s.Invocation.Method.ReturnType, classes, s.Invocation.MethodArguments) != p.Type)
            return false;
        int producerAt = from.Nodes.IndexOf(s.Producer);
        int firstStore = consumer.Nodes.IndexOf(p.Lanes[0].Store);
        if (producerAt < 0 || firstStore < 0 ||
            (ReferenceEquals(from, consumer) ? producerAt >= firstStore : !p.Cfg.Dominates(from, consumer)))
            return false;
        foreach (Lane lane in p.Lanes)
        {
            int projected = from.Nodes.IndexOf(lane.Projection);
            if (projected <= producerAt ||
                ReferenceEquals(from, consumer) && projected >= firstStore) return false;
        }
        if (s.Snapshot == null)
        {
            // The one-register lowering may leave the original HCall as the whole
            // assignment's value. It must not have crossed an effect or branch.
            if (p.Size != 8 || s.Assignment != null || !ReferenceEquals(from, consumer) ||
                !ReferenceEquals(s.EmittedIn, p.Hir) || p.Writes.Length != 1 ||
                !ReferenceEquals(p.Writes[0].Value, s.Invocation)) return false;
            for (int i = producerAt + 1; i < firstStore; i++)
                if (!from.Nodes[i].Dead && from.Nodes[i].IsEffect) return false;
        }
        else if (s.Assignment == null || !Stable(s.Snapshot, p.Type) ||
            !p.Body.Locals.Contains(s.Snapshot.Variable) ||
            s.Assignment.Target is not HLocal held || !SameStable(held, s.Snapshot) ||
            !ReferenceEquals(s.Assignment.Value, s.Invocation) || s.Assignment.Address != s.Producer.Addr ||
            !s.EmittedIn.Statements.Contains(s.Assignment) ||
            ReferenceEquals(s.EmittedIn, p.Hir) &&
            s.EmittedIn.Statements.IndexOf(s.Assignment) >= p.Hir.Statements.IndexOf(p.Writes[0]))
            return false;
        int calls = 0, definitions = 0; bool invalid = false;
        foreach (HStmt statement in p.Body.Blocks.SelectMany(b => b.Statements))
        {
            if (s.Snapshot is { } snap && statement is HAssign assignment &&
                Contains(assignment.Target, snap.Variable))
            {
                if (!ReferenceEquals(assignment, s.Assignment)) return false;
                definitions++;
            }
            FinallyFolding.Visit(statement, e =>
            {
                if (ReferenceEquals(e, s.Invocation)) calls++;
                else if (e is HCall other && statement.Address == s.Producer.Addr &&
                    ReferenceEquals(other.Method, s.Invocation.Method)) invalid = true;
                if (s.Snapshot is not { } snapshot) return;
                if (e is HLocal l && ReferenceEquals(l.Variable, snapshot.Variable) && l.Type != p.Type ||
                    e is HAddressOf a && Contains(a.Target, snapshot.Variable) ||
                    e is HCall c && (Contains(c.This, snapshot.Variable) || Escapes(c.Method, c.Arguments, snapshot.Variable)) ||
                    e is HNewObject n && Escapes(n.Constructor, n.Arguments, snapshot.Variable)) invalid = true;
            });
        }
        return calls == 1 && !invalid && definitions == (s.Snapshot == null ? 0 : 1);
    }

    private static bool OwnerStable(Witness p, Block consumer)
    {
        if (p.NativeOwner.Op == Op.Phi)
            return p.Owner is HLocal localOwner && p.PhiOwner is { } phi &&
                ReferenceEquals(phi.Function, p.Function) && ReferenceEquals(phi.Body, p.Body) &&
                ReferenceEquals(phi.Phi, p.NativeOwner) && ReferenceEquals(phi.Variable, localOwner.Variable) &&
                ReferenceEquals(phi.Producer, p.Source.Producer) && ReferenceEquals(phi.Consumer, consumer) && phi.Current();
        if (p.NativeOwner is not { Dead: false, Type: VT.I64 } ||
            p.NativeOwner.Op is not (Op.Param or Op.Load or Op.Proj)) return false;
        if (p.Owner is HArg argument)
            return argument.Index == -1 && !p.Body.Method.IsStatic &&
                p.NativeOwner is { Op: Op.Param, In.Length: 0, Aux: null };
        if (p.Owner is not HLocal local || local.Variable.AddressTaken ||
            !p.Body.Locals.Contains(local.Variable)) return false;
        var definitions = p.Body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HLocal l && ReferenceEquals(l.Variable, local.Variable)).ToArray();
        if (definitions.Length != 1 ||
            definitions[0].Address != (p.NativeOwner.Op == Op.Proj && p.NativeOwner.In.Length == 1
                ? p.NativeOwner.In[0].Addr : p.NativeOwner.Addr)) return false;
        bool escaped = false;
        foreach (HStmt statement in p.Body.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(statement, e =>
            {
                if (e is HAddressOf a && Contains(a.Target, local.Variable)) escaped = true;
                if (e is HCall c && Escapes(c.Method, c.Arguments, local.Variable)) escaped = true;
            });
        Block? from = p.NativeOwner.Op == Op.Param ? p.Function.Blocks.FirstOrDefault() : p.NativeOwner.Block;
        return !escaped && from != null && p.Cfg.IsReachable(from) &&
            (ReferenceEquals(from, consumer) || p.Cfg.Dominates(from, consumer));
    }

    private static bool Writes(Witness p, Leaf[] leaves, int at)
    {
        if (p.Hir.Statements.Count < p.Writes.Length) return false;
        for (int i = 0; i < p.Writes.Length; i++)
            if (!ReferenceEquals(p.Hir.Statements[p.Hir.Statements.Count - p.Writes.Length + i], p.Writes[i]))
                return false;
        if (p.Writes.Length == 1 && SameLocation(p.Writes[0].Target, p.Target) &&
            (p.Source.Snapshot == null ? ReferenceEquals(p.Writes[0].Value, p.Source.Invocation) :
                SameStable(p.Writes[0].Value, p.Source.Snapshot)))
            return p.Writes[0].Address == p.Lanes[^1].Store.Addr &&
                p.Writes[0].Target.Type == p.Type && p.Writes[0].Value.Type == p.Type;
        if (p.Source.Snapshot == null || p.Writes.Length != leaves.Length) return false;
        var found = new HashSet<int>(); int laneOrder = -1;
        foreach (HAssign write in p.Writes)
        {
            if (!FieldPath(write.Target, p.Target, p.Layouts, p.Sigs, out FieldDef[] to) ||
                !FieldPath(UnwrapIdentity(write.Value), p.Source.Snapshot, p.Layouts, p.Sigs, out FieldDef[] from) ||
                !to.SequenceEqual(from)) return false;
            int index = Array.FindIndex(leaves, leaf => leaf.Path.SequenceEqual(to));
            if (index < 0 || !found.Add(index)) return false;
            Leaf leaf = leaves[index];
            int position = Array.FindIndex(p.Lanes, l => l.Offset <= leaf.Offset && leaf.Offset + leaf.Size <= l.Offset + 8);
            if (position < laneOrder || position < 0 || write.Address != p.Lanes[position].Store.Addr ||
                write.Target.Type != leaf.Type || write.Value.Type != leaf.Type) return false;
            laneOrder = position;
        }
        return found.Count == leaves.Length;
    }

    internal static bool Layout(TypeSig type, LayoutCalculator layouts, SigFactory sigs,
        out int size, out Leaf[] leaves) =>
        CollectLayout(type, layouts, sigs, 1, out size, out leaves);

    // Incoming pairs retain a complete typed assignment, so both original words
    // may be references. Existing call-result witnesses still use Layout and its
    // exactly-one-reference contract (including their Single reference lookup).
    internal static bool IncomingPairLayout(TypeSig type, LayoutCalculator layouts, SigFactory sigs,
        out int size, out Leaf[] leaves) =>
        CollectLayout(type, layouts, sigs, 2, out size, out leaves) && size == 16;

    private static bool CollectLayout(TypeSig type, LayoutCalculator layouts, SigFactory sigs,
        int maximumReferenceLeaves, out int size, out Leaf[] leaves)
    {
        size = 0; leaves = [];
        if (!Value(type) || !ParametricReferenceFieldLayout.CompleteLayout(type, layouts, sigs) ||
            layouts.SizeOf(type) is not { Known: true, Size: 8 or 16 } extent) return false;
        var result = new List<Leaf>();
        bool Visit(TypeSig current, int at, FieldDef[] path, int depth)
        {
            if (depth >= 12 || current.ContainsGenericParameter ||
                layouts.SizeOf(current) is not { Known: true } measured) return false;
            if (ParametricReferenceFieldLayout.Reference(current))
            {
                if (measured.Size != 8 || at % 8 != 0) return false;
                result.Add(new(path, current, at, 8, true)); return true;
            }
            if (current is PrimitiveSig primitive && primitive.Element is
                Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8)
            {
                if (measured.Size is not (1 or 2 or 4 or 8) || at / 8 != (at + measured.Size - 1) / 8) return false;
                result.Add(new(path, current, at, measured.Size, false)); return true;
            }
            if (!Value(current) || !ParametricReferenceFieldLayout.CompleteLayout(current, layouts, sigs)) return false;
            foreach (FieldSlot field in layouts.Of(current).Fields.OrderBy(f => f.Offset))
                if (!Visit(field.Type, at + field.Offset, [.. path, field.Field], depth + 1)) return false;
            return true;
        }
        if (!Visit(type, 0, [], 0) || result.Count is < 1 or > 16 ||
            result.Count(l => l.Reference) < 1 ||
            result.Count(l => l.Reference) > maximumReferenceLeaves ||
            result.Any(l => l.Offset < 0 || l.Offset > extent.Size - l.Size)) return false;
        size = extent.Size; leaves = result.ToArray(); return true;
    }

    internal static bool ObjectField(HField field, TypeSig owner, LayoutCalculator layouts,
        SigFactory sigs, out int offset, out int size)
    {
        offset = size = 0;
        if (!ReferenceOwner(owner) || field.Field.IsStatic || field.Type == null ||
            !ParametricReferenceFieldLayout.CompleteLayout(owner, layouts, sigs) ||
            ParametricReferenceFieldLayout.FieldOwner(owner, field.Field) is not { } declaring ||
            field.DeclaringType != null && field.DeclaringType != declaring ||
            declaring is GenericInstSig && field.DeclaringType != declaring ||
            sigs.Substitute(field.Field.Type, declaring is GenericInstSig g ? g.Arguments : [], []) != field.Type)
            return false;
        FieldSlot[] slots = layouts.Of(declaring).Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
        if (slots.Length != 1 || slots[0].Type != field.Type || slots[0].Offset < 16 ||
            slots[0].Offset % 8 != 0 || slots[0].Size is not (8 or 16) ||
            slots[0].Offset > layouts.Of(owner).Size - slots[0].Size) return false;
        offset = slots[0].Offset; size = slots[0].Size; return true;
    }

    internal static bool FieldPath(HExpr expression, HExpr root, LayoutCalculator layouts,
        SigFactory sigs, out FieldDef[] path)
    {
        var parts = new List<FieldDef>(); HExpr current = expression;
        for (int depth = 0; depth < 12; depth++)
        {
            if (SameLocation(current, root)) { path = parts.AsEnumerable().Reverse().ToArray(); return true; }
            if (current is not HField { Object: { Type: { } owner } receiver, Type: { } type } field ||
                !Value(owner) || field.Field.IsStatic ||
                !ReferenceEquals(field.Field.DeclaringType, owner.Definition) ||
                !owner.Definition!.Fields.Contains(field.Field) ||
                field.DeclaringType != null && field.DeclaringType != owner ||
                owner is GenericInstSig && field.DeclaringType != owner ||
                !ParametricReferenceFieldLayout.CompleteLayout(owner, layouts, sigs)) break;
            FieldSlot[] slots = layouts.Of(owner).Fields.Where(s => ReferenceEquals(s.Field, field.Field)).ToArray();
            if (slots.Length != 1 || slots[0].Type != type ||
                sigs.Substitute(field.Field.Type, owner is GenericInstSig g ? g.Arguments : [], []) != type) break;
            parts.Add(field.Field); current = receiver;
        }
        path = []; return false;
    }

    internal static HExpr UnwrapIdentity(HExpr value)
    {
        for (int depth = 0; depth < 4 && value is HConv c && c.Type == c.Operand.Type; depth++)
        {
            bool identity = c.Type is PrimitiveSig p && ((c.Kind, p.Element) switch {
                (HConvKind.I1, Il2CppTypeEnum.I1) or (HConvKind.U1, Il2CppTypeEnum.U1) or
                (HConvKind.I2, Il2CppTypeEnum.I2) or (HConvKind.U2, Il2CppTypeEnum.U2) or
                (HConvKind.I4, Il2CppTypeEnum.I4) or (HConvKind.U4, Il2CppTypeEnum.U4) or
                (HConvKind.I8, Il2CppTypeEnum.I8) or (HConvKind.U8, Il2CppTypeEnum.U8) => true,
                _ => false,
            });
            if (!identity) break;
            value = c.Operand;
        }
        return value;
    }

    internal static bool SameStable(HExpr a, HExpr b) =>
        a is HLocal x && b is HLocal y && ReferenceEquals(x.Variable, y.Variable) &&
            x.Type == x.Variable.Type && y.Type == y.Variable.Type && x.Type == y.Type ||
        a is HArg u && b is HArg v && u.Index == v.Index && u.Type != null && u.Type == v.Type;
    internal static bool SameLocation(HExpr a, HExpr b, int depth = 0) =>
        depth < 12 && (SameStable(a, b) || a is HField x && b is HField y &&
        ReferenceEquals(x.Field, y.Field) && x.Type != null && x.Type == y.Type &&
        x.DeclaringType == y.DeclaringType && x.Object != null && y.Object != null &&
        SameLocation(x.Object, y.Object, depth + 1));
    private static bool Stable(HExpr e, TypeSig type) => e.Type == type &&
        (e is HArg || e is HLocal local && local.Variable.Type == type);
    private static bool ReferenceOwner(TypeSig type) => !type.ContainsGenericParameter &&
        ParametricReferenceFieldLayout.Reference(type) &&
        type.Definition is { IsValueType: false, IsInterface: false };
    private static bool Value(TypeSig type) => !type.ContainsGenericParameter && type is TypeDefSig or GenericInstSig &&
        type.Definition is { IsValueType: true, IsEnum: false, IsByRefLike: false };
    private static IEnumerable<Node> Nodes(Function function) =>
        function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes));
    internal static bool Address(Node address, Node root, ISet<Node>? nodes, out long offset)
    {
        var read = new HashSet<Node>();
        if (!ManagedArrayAggregateStoreBarrierProof.Address(address, root, read, out offset) ||
            read.Any(n => !ReferenceEquals(n, root) && n.Aux != null)) return false;
        if (nodes != null) foreach (Node node in read) nodes.Add(node);
        return true;
    }
    private static bool Contains(HExpr? expression, HVar variable) =>
        expression != null && ConstructorFolding.Mentions(expression, variable);
    private static bool Escapes(MethodDef method, HExpr[] arguments, HVar variable) =>
        arguments.Where((a, i) => i < method.Parameters.Length &&
            method.Parameters[i].Type is ByRefSig or PointerSig).Any(a => Contains(a, variable));

    private static Func<bool>? CaptureMetadata(TypeSig owner, TypeSig type, Source source,
        LayoutCalculator layouts, SigFactory sigs)
    {
        var checks = new List<Func<bool>>();
        var roots = new List<TypeSig> { type };
        var seen = new HashSet<TypeSig>();
        TypeSig? current = owner;
        for (int depth = 0; current != null && depth < 16; depth++)
        {
            if (!seen.Add(current) || !ReferenceOwner(current) ||
                !ParametricReferenceFieldLayout.CompleteLayout(current, layouts, sigs)) return null;
            TypeDef definition = current.Definition!;
            TypeLayout layout = layouts.Of(current);
            FieldDef[] fields = definition.Fields.ToArray(); var flags = definition.Flags;
            var sizes = definition.Sizes; int packing = definition.PackingSize; TypeSig? parent = definition.BaseType;
            FieldSlot[] slots = layout.Fields.ToArray();
            int size = layout.Size, data = layout.DataSize, align = layout.Align; bool known = layout.Known;
            checks.Add(() => definition.Fields.SequenceEqual(fields) && definition.Flags == flags &&
                definition.Sizes.Equals(sizes) && definition.PackingSize == packing && definition.BaseType == parent &&
                layout.Fields.SequenceEqual(slots) && layout.Size == size && layout.DataSize == data &&
                layout.Align == align && layout.Known == known);
            foreach (FieldDef field in fields)
            {
                TypeSig raw = field.Type; int offset = field.Offset; var attributes = field.Attrs;
                TypeDef declaring = field.DeclaringType;
                checks.Add(() => field.Type == raw && field.Offset == offset && field.Attrs == attributes &&
                    ReferenceEquals(field.DeclaringType, declaring));
            }
            if (current is GenericInstSig generic)
            {
                TypeSig[] args = generic.Arguments.ToArray();
                checks.Add(() => generic.Arguments.SequenceEqual(args)); roots.AddRange(args);
            }
            roots.AddRange(slots.Select(s => s.Type));
            current = parent == null ? null : sigs.Substitute(parent,
                current is GenericInstSig g ? g.Arguments : [], []);
        }
        if (current != null) return null;
        roots.AddRange(source.Invocation.MethodArguments);
        if (source.Invocation.DeclaringType is { } declaringType) roots.Add(declaringType);
        Func<bool>? values = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, roots.ToArray());
        return values == null ? null : () => values() && checks.All(check => check());
    }

    private static void FreezeExpression(HExpr expression, List<Func<bool>> checks)
    {
        TypeSig? type = expression.Type; checks.Add(() => expression.Type == type);
        switch (expression)
        {
            case HLocal local:
                HVar variable = local.Variable; TypeSig declared = variable.Type; bool addressed = variable.AddressTaken;
                checks.Add(() => ReferenceEquals(local.Variable, variable) && variable.Type == declared &&
                    variable.AddressTaken == addressed); break;
            case HArg argument:
                int index = argument.Index; checks.Add(() => argument.Index == index); break;
            case HField field:
                FieldDef member = field.Field; HExpr? receiver = field.Object; TypeSig? owner = field.DeclaringType;
                checks.Add(() => ReferenceEquals(field.Field, member) && ReferenceEquals(field.Object, receiver) &&
                    field.DeclaringType == owner); break;
            case HConv conversion:
                HConvKind kind = conversion.Kind; HExpr operand = conversion.Operand;
                checks.Add(() => conversion.Kind == kind && ReferenceEquals(conversion.Operand, operand)); break;
            case HCall call:
                MethodDef method = call.Method; HExpr? self = call.This; HExpr[] args = call.Arguments.ToArray();
                TypeSig[] generics = call.MethodArguments.ToArray(); TypeSig? declaring = call.DeclaringType;
                TypeSig? constrained = call.Constrained; MethodDef? independent = call.ReceiverIndependentTarget;
                MethodDef[] alternatives = call.Alternatives.ToArray(); bool virtualCall = call.Virtual;
                checks.Add(() => ReferenceEquals(call.Method, method) && ReferenceEquals(call.This, self) &&
                    call.Arguments.SequenceEqual(args) && call.MethodArguments.SequenceEqual(generics) &&
                    call.DeclaringType == declaring && call.Constrained == constrained &&
                    ReferenceEquals(call.ReceiverIndependentTarget, independent) && call.Virtual == virtualCall &&
                    call.Alternatives.SequenceEqual(alternatives)); break;
        }
    }
}
