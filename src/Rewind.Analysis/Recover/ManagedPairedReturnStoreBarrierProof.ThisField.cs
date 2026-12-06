using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedPairedReturnStoreBarrierProof
{
    // This is the original value-type receiver, not a local retagged as a frame
    // owner. Only its direct closed field and the retained x0/x1 call result are
    // admitted. No source, destination, assignment or exception edge is created.
    internal sealed record ThisFieldEvidence(Node Producer, HAssign Produced, HCall Invocation,
        HVar Snapshot, TypeSig Type, MethodAbi Abi, Node LowStore, Node HighStore,
        HAssign[] Writes, HField Target, HArg Owner, Node Receiver, MethodDef Caller,
        MethodAbi CallerAbi, Function Function, HMethod Body, HBlock Hir,
        Il2CppModel Model, LayoutCalculator Layouts, ThisAddressSnapshot? AddressSnapshot, Func<bool> Bound)
        : ValueEvidence(Producer, Produced, Invocation, Snapshot, Type, Abi, Layouts,
            Model.Sigs, Function.Blocks);

    internal sealed record ThisFieldWitness(ThisFieldEvidence Evidence, Func<bool> Current);

    internal static ThisFieldWitness? RecordThisField(ThisFieldEvidence p, Node call, Node address,
        bool managedVoid, Func<Node, bool> used, out string refusal)
    {
        if (!ThisFieldValid(p, call, address, managedVoid, used, out refusal)) return null;
        TypeSig[] roots = new[] { p.Owner.Type!, p.Type, p.Caller.ReturnType, p.Invocation.Method.DeclaringType.Sig,
                p.Invocation.Method.ReturnType }.Concat(p.Caller.Parameters.Select(parameter => parameter.Type))
            .Concat(p.Invocation.Method.Parameters.Select(parameter => parameter.Type))
            .Where(type => !type.IsVoid).Distinct().ToArray();
        refusal = "metadata-capture";
        if (ManagedClosedAggregateCopyBarrierProof.CaptureClassIdentities(p.Model, p.Layouts, roots) is not { } identities ||
            ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(p.Layouts, roots) is not { } metadata ||
            ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(p.Model, p.Layouts, roots) is not { } extents ||
            ManagedJoinReferenceStoreBarrierProof.CapturePhiScope(p.Function, p.Producer.Block!) is not { } scope)
            return null;
        var checks = new List<Func<bool>> { identities, metadata, extents, scope, p.Bound,
            ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(p.Caller),
            ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(p.Invocation.Method) };
        if (!FreezeThisMethod(p.Caller, p.Model, checks) ||
            p.Owner.Type!.Definition!.Fields.Concat(p.Type.Definition!.Fields)
                .Any(field => !FreezeThisField(field, p.Model, checks))) return null;
        HStmt[] statements = p.Hir.Statements.ToArray(); int hirScope = p.Hir.Scope;
        HAssign[] writes = p.Writes.ToArray();
        checks.Add(() => p.Hir.Scope == hirScope && p.Hir.Statements.SequenceEqual(statements) &&
            p.Writes.SequenceEqual(writes) && p.Body.Locals.Contains(p.Snapshot));
        HAssign[] retained = p.AddressSnapshot is { } addressSnapshot
            ? [p.Produced, addressSnapshot.Assignment, .. writes] : [p.Produced, .. writes];
        foreach (HAssign assignment in retained)
        {
            HExpr target = assignment.Target, value = assignment.Value; ulong pc = assignment.Address;
            checks.Add(() => ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, value) &&
                assignment.Address == pc);
            if (!FreezeThisExpression(target, p.Model, checks) ||
                !(ReferenceEquals(assignment, p.AddressSnapshot?.Assignment)
                    ? FreezeThisAddressExpression(value, p.Model, checks) : FreezeThisExpression(value, p.Model, checks)))
            { refusal = "hir-capture"; return null; }
        }
        if (!FreezeThisExpression(p.Target, p.Model, checks) || !FreezeThisExpression(p.Owner, p.Model, checks))
        { refusal = "hir-capture"; return null; }
        var nodes = new HashSet<Node> { p.Receiver, p.Producer, p.LowStore, p.HighStore, call };
        nodes.UnionWith(p.Producer.In);
        foreach (Node store in new[] { p.LowStore, p.HighStore })
        {
            nodes.Add(store.In[1]);
            if (!ThisAddress(store.In[0], p.Receiver, nodes, out _)) return null;
        }
        if (!ThisAddress(address, p.Receiver, nodes, out _)) return null;
        foreach (Node node in nodes)
        {
            Op op = node.Op; VT type = node.Type; long immediate = node.Imm; object? auxiliary = node.Aux;
            Node[] inputs = node.In.ToArray(); Block? block = node.Block; ulong pc = node.Addr; bool dead = node.Dead;
            checks.Add(() => node.Op == op && node.Type == type && node.Imm == immediate &&
                ReferenceEquals(node.Aux, auxiliary) && node.In.SequenceEqual(inputs) &&
                ReferenceEquals(node.Block, block) && node.Addr == pc && node.Dead == dead);
        }
        foreach (CallInfo info in new[] { p.Producer, call }.Select(node => (CallInfo)node.Aux!))
            FreezeThisCallInfo(info, checks);
        FreezeThisAbi(p.Abi, checks); FreezeThisAbi(p.CallerAbi, checks);
        bool Current() => checks.All(check => check()) &&
            ThisFieldValid(p, call, address, managedVoid, used, out _);
        refusal = "current";
        return Current() ? new(p, Current) : null;
    }

    private static bool ThisFieldValid(ThisFieldEvidence p, Node call, Node address,
        bool managedVoid, Func<Node, bool> used, out string refusal)
    {
        refusal = "owner-binding";
        if (!p.Bound() || p.Model.Image.Arch != CpuArch.Arm64 || p.Model.Image.Os != TargetOs.Android ||
            p.Model.Image.PointerSize != 8 || !ReferenceEquals(p.Function.Regs, RegisterModel.Arm64) ||
            p.Owner is not { Index: -1, Type: TypeDefSig ownerType } ||
            ownerType.Definition is not { IsValueType: true, IsInterface: false, IsEnum: false, IsByRefLike: false,
                GenericParameters.Length: 0 } owner || !ReferenceEquals(owner.Sig, ownerType) ||
            p.Caller.IsStatic || p.Caller.GenericParameters.Length != 0 ||
            !ReferenceEquals(p.Caller.DeclaringType, owner) || !ReferenceEquals(p.Body.Method, p.Caller) ||
            p.Caller.Address == 0 || p.Caller.Address != p.Function.Address ||
            !OriginalMethod(p.Model, p.Caller) || !p.CallerAbi.Known ||
            p.CallerAbi.UsesFullySharedRuntime || p.CallerAbi.UsesFullySharedReturnBuffer ||
            p.CallerAbi.Params.Count(parameter => parameter.Role == ParamRole.This) != 1 ||
            p.CallerAbi.This is not { Role: ParamRole.This, ArgumentIndex: -1, Pass: PassKind.Integer,
                Position: 0, Count: 1, Size: 8, IsDouble: false } receiverAbi ||
            !ReferenceEquals(receiverAbi.Type, ownerType) ||
            p.Receiver is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } ||
            !p.Function.Params.TryGetValue(0, out Node? receiver) || !ReferenceEquals(receiver, p.Receiver) ||
            !WholeAggregateCallArgumentProof.SameAbi(p.CallerAbi,
                new Aapcs64Abi(p.Model, p.Layouts).For(p.Caller, [], []))) return false;

        refusal = "field-layout";
        if (!ReferenceEquals(p.Target.Object, p.Owner) || !ReferenceEquals(p.Target.DeclaringType, ownerType) ||
            !ReferenceEquals(p.Target.Type, p.Type) || !ReferenceEquals(p.Target.Field.Type, p.Type) ||
            !ReferenceEquals(p.Target.Field.DeclaringType, owner) || !OriginalField(p.Model, p.Target.Field) ||
            !Layout(ownerType, p, out TypeLayout? ownerLayout) ||
            !ValueLayout(p, out FieldSlot reference, out FieldSlot payload) ||
            p.Type.Definition is not { IsInterface: false, IsByRefLike: false, GenericParameters.Length: 0 }) return false;
        FieldSlot[] selected = ownerLayout!.Fields.Where(slot => ReferenceEquals(slot.Field, p.Target.Field)).ToArray();
        if (selected.Length != 1 || selected[0].Size != 16 || selected[0].Offset < 0 || selected[0].Offset % 8 != 0 ||
            selected[0].Offset > ownerLayout.Size - 16 || selected[0].Offset != p.Target.Field.Offset - 16 ||
            !ReferenceEquals(selected[0].Type, p.Type) || !OriginalField(p.Model, reference.Field) ||
            !OriginalField(p.Model, payload.Field)) return false;
        int offset = selected[0].Offset;

        refusal = "producer-abi";
        if (!Producer(p, out Block? native) || !OriginalMethod(p.Model, p.Invocation.Method) ||
            p.Invocation.Virtual || p.Invocation.Constrained != null || p.Invocation.Alternatives.Count != 0 ||
            p.Invocation.ReceiverIndependentTarget != null || p.Invocation.UnusedAddressReceiver != null || p.Invocation.Method.IsVirtual ||
            p.Invocation.Method.IsAbstract || p.Invocation.Method.IsConstructor ||
            (p.Invocation.Method.Flags & MethodDef.PInvokeImpl) != 0 ||
            p.Invocation.Method.IsStatic != (p.Invocation.This == null) ||
            p.Invocation.Arguments.Length != p.Invocation.Method.Parameters.Length ||
            p.Invocation.MethodArguments.Length != 0 || p.Invocation.Method.GenericParameters.Length != 0 ||
            p.Invocation.Method.DeclaringType.GenericParameters.Length != 0 ||
            p.Invocation.DeclaringType is not (null or TypeDefSig) ||
            p.Invocation.DeclaringType != null && p.Invocation.DeclaringType != p.Invocation.Method.DeclaringType.Sig ||
            p.Invocation.Method.ReturnType != p.Type || p.Invocation.Type != p.Type ||
            p.Snapshot.Type != p.Type || p.Produced.Target.Type != p.Type || p.Abi.ReturnIsDouble || p.Abi.ReturnBuffer != null ||
            p.Producer.Aux is not CallInfo { Indirect: false, Target: > 0 } info ||
            info.Slots.Count != p.Producer.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Target != p.Invocation.Method.Address ||
            !WholeAggregateCallArgumentProof.SameAbi(p.Abi,
                new Aapcs64Abi(p.Model, p.Layouts).For(p.Invocation.Method, [], []))) return false;

        refusal = "native-stores";
        if (!Store(p.LowStore, CallResult.IntReturn, offset) || !Store(p.HighStore, CallResult.IntReturn2, offset + 8) ||
            !p.Function.Blocks.Contains(native!) || !p.Body.Blocks.Contains(p.Hir) || p.Hir.Scope != native!.Scope ||
            p.Writes.Length != 2) return false;
        bool Store(Node store, int lane, long at) => store is { Op: Op.Store, Type: VT.None, Aux: null,
                Dead: false, In.Length: 2, Addr: > 0 } && ReferenceEquals(store.Block, native) &&
            store.In[1] is { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } projection &&
            projection.Imm == lane && ReferenceEquals(projection.In[0], p.Producer) &&
            ReferenceEquals(projection.Block, native) &&
            ThisAddress(store.In[0], p.Receiver, null, out long actual) && actual == at;

        refusal = "retained-writes";
        if (!LeafWrite(p.Writes[0], reference, false, p.LowStore) ||
            !LeafWrite(p.Writes[1], payload, true, p.HighStore)) return false;
        bool LeafWrite(HAssign write, FieldSlot slot, bool token, Node store) =>
            write.Address == store.Addr && write.Target is HField { Object: { } container } target &&
            SameThisField(container, p.Target) && Field(target, slot, container, p.Type) &&
            ReferenceEquals(target.Type, slot.Type) && ReferenceEquals(target.DeclaringType, p.Type) &&
            Source(write.Value, slot, p, token) && ExactThisPayloadConversions(write.Value, token, p.Sigs);
        HAssign[] retained = p.AddressSnapshot is { } addressSnapshot
            ? [p.Produced, addressSnapshot.Assignment, .. p.Writes] : [p.Produced, .. p.Writes];
        int first = p.Hir.Statements.Count - retained.Length;
        if (first < 0 || p.Produced.Address != p.Producer.Addr ||
            !p.Hir.Statements.Skip(first).SequenceEqual(retained)) return false;
        if (p.AddressSnapshot is { } materialized &&
            !ThisAddressSnapshotValid(p, materialized, call, address, ownerLayout!, offset, out refusal)) return false;

        refusal = "marker";
        if (call is not { Dead: false, Type: VT.None, Addr: > 0,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } mark } ||
            call.Op is not (Op.Call or Op.TailCall) || call.Op == Op.TailCall && !managedVoid ||
            !ReferenceEquals(call.Block, native) || call.In.Length != 1 || !ReferenceEquals(call.In[0], address) ||
            mark.Slots.Count != 1 || mark.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !ThisAddress(address, p.Receiver, null, out long marked) || marked != offset) return false;
        foreach (Node node in p.Function.Blocks.SelectMany(block => block.Nodes.Concat(block.Phis)))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && used(node))
                return false;

        refusal = "native-order-effects";
        int producerAt = native.Nodes.IndexOf(p.Producer), lowAt = native.Nodes.IndexOf(p.LowStore),
            highAt = native.Nodes.IndexOf(p.HighStore), markAt = native.Nodes.IndexOf(call);
        if (producerAt < 0 || lowAt <= producerAt || highAt <= lowAt || markAt <= highAt ||
            native.Nodes.IndexOf(p.LowStore.In[1]) <= producerAt || native.Nodes.IndexOf(p.LowStore.In[1]) >= lowAt ||
            native.Nodes.IndexOf(p.HighStore.In[1]) <= producerAt || native.Nodes.IndexOf(p.HighStore.In[1]) >= highAt ||
            !(p.Producer.Addr < p.LowStore.Addr && p.LowStore.Addr <= p.HighStore.Addr && p.HighStore.Addr < call.Addr)) return false;
        for (int i = producerAt + 1; i < markAt; i++)
        {
            Node node = native.Nodes[i];
            if (node.Dead || ReferenceEquals(node, p.LowStore) || ReferenceEquals(node, p.HighStore)) continue;
            if (node.IsEffect || node.Op == Op.Load) return false;
        }
        refusal = "snapshot-alias";
        return ThisSnapshotPrivate(p);
    }

    private static bool OriginalMethod(Il2CppModel model, MethodDef method) => method.Index >= 0 &&
        method.Index < model.Methods.Length && ReferenceEquals(model.Methods[method.Index], method) &&
        method.DeclaringType.Methods.Contains(method);
    private static bool OriginalField(Il2CppModel model, FieldDef field) => !field.IsStatic && field.Index >= 0 &&
        field.Index < model.Fields.Length && ReferenceEquals(model.Fields[field.Index], field) &&
        field.DeclaringType.Fields.Contains(field);
    private static bool SameThisField(HExpr expression, HField target) => expression is HField field &&
        ReferenceEquals(field.Field, target.Field) && ReferenceEquals(field.Type, target.Type) &&
        ReferenceEquals(field.DeclaringType, target.DeclaringType) &&
        field.Object is HArg { Index: -1 } owner && target.Object is HArg { Index: -1 } original &&
        ReferenceEquals(owner.Type, original.Type);

    private static bool ExactThisPayloadConversions(HExpr expression, bool payload, SigFactory sigs)
    {
        for (int depth = 0; payload && expression is HConv conversion && depth < 8; depth++)
        {
            Il2CppTypeEnum? type = conversion.Kind switch { HConvKind.I2 => Il2CppTypeEnum.I2,
                HConvKind.U2 => Il2CppTypeEnum.U2, HConvKind.I4 => Il2CppTypeEnum.I4,
                HConvKind.U4 => Il2CppTypeEnum.U4, HConvKind.I8 => Il2CppTypeEnum.I8,
                HConvKind.U8 => Il2CppTypeEnum.U8, _ => null };
            if (type == null || !ReferenceEquals(conversion.Type, sigs.Primitive(type.Value))) return false;
            expression = conversion.Operand;
        }
        return expression is HField { Object: HLocal local } field &&
            ReferenceEquals(field.Type, field.Field.Type) && ReferenceEquals(field.DeclaringType, local.Type) &&
            ReferenceEquals(local.Type, local.Variable.Type);
    }

    private static bool ThisAddress(Node node, Node receiver, HashSet<Node>? nodes, out long offset, int depth = 0)
    {
        offset = 0;
        if (depth >= 12 || node.Dead || node.Type != VT.I64 || node.Aux != null) return false;
        nodes?.Add(node);
        if (ReferenceEquals(node, receiver)) return true;
        if (node.Op is not (Op.Add or Op.Sub) || node.In.Length != 2 ||
            node.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } constant ||
            !ThisAddress(node.In[0], receiver, nodes, out long previous, depth + 1)) return false;
        nodes?.Add(constant);
        try { offset = node.Op == Op.Add ? checked(previous + constant.Imm) : checked(previous - constant.Imm); return true; }
        catch (OverflowException) { return false; }
    }

    private static void FreezeThisAbi(MethodAbi abi, List<Func<bool>> checks)
    {
        bool known = abi.Known, shared = abi.UsesFullySharedRuntime, buffer = abi.UsesFullySharedReturnBuffer;
        ReturnKind kind = abi.Return; TypeSig type = abi.ReturnType;
        int size = abi.ReturnSize, count = abi.ReturnCount; bool floating = abi.ReturnIsDouble;
        AbiParam[] parameters = abi.Params.ToArray();
        checks.Add(() => abi.Known == known && abi.UsesFullySharedRuntime == shared &&
            abi.UsesFullySharedReturnBuffer == buffer && abi.Return == kind && abi.ReturnType == type &&
            abi.ReturnSize == size && abi.ReturnCount == count && abi.ReturnIsDouble == floating &&
            abi.Params.SequenceEqual(parameters));
    }
}
