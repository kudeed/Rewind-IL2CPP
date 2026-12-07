using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using ObjectStoreProof = Rewind.Analysis.Recover.ManagedObjectAggregateStoreBarrierProof;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Call-time evidence only. The mark-only helper gate is supplied by Calls.cs.
    // Read the existing semantics and retained HIR; never invoke Eval, resolve a
    // new place, rebuild a return value, or move either original word store.
    private bool CanElideManagedObjectAggregateStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (CanElideManagedIncomingObjectAggregateStoreBarrier(call, address, managedVoid)) return true;
        if (_ptr != 8 || _header != 16 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !_building || _peeking != 0 ||
            !ReferenceEquals(_node, call) || !ReferenceEquals(_block, call.Block) ||
            call.Block is not { } block || address == null ||
            !_hblock.TryGetValue(block, out HBlock? current) || !ReferenceEquals(current, _cur) ||
            _cur.Statements.LastOrDefault() is not HAssign last) return false;

        HField? target = null;
        for (HExpr? candidate = last.Target; candidate is HField field; candidate = field.Object)
        {
            if (field.Object is not (HArg or HLocal) || field.Object.Type is not { } ownerType ||
                ownerType.IsValueType || field.Type is not { } type ||
                !ObjectStoreProof.Layout(type, _p.Layouts, _m.Sigs, out _, out _) ||
                !ObjectStoreProof.ObjectField(field, ownerType, _p.Layouts, _m.Sigs, out _, out _)) continue;
            target = field; break;
        }
        if (target?.Type is not { } aggregate || target.Object is not { Type: { } ownerType2 } owner ||
            !ObjectStoreProof.Layout(aggregate, _p.Layouts, _m.Sigs, out int size, out var leaves) ||
            !ObjectAggregateStoreSuffix(call, size / 8, out Node[] stores) ||
            !ObjectAggregateAddressRoot(address, out Node nativeOwner) ||
            !_sem.TryGetValue(nativeOwner, out Sem? ownerSemantic) || ownerSemantic is not SVal ownerValue ||
            !ObjectStoreProof.SameStable(owner, ownerValue.Expr) ||
            !ObjectAggregateOwnerBinding(owner, nativeOwner, ownerType2)) return false;

        var lanes = new List<ObjectStoreProof.Lane>();
        Node? producer = null;
        foreach (Node store in stores)
        {
            if (store.In[1] is not { Op: Op.Proj, Type: VT.I64, Dead: false, Aux: null,
                    In.Length: 1 } projection || projection.Imm is not (CallResult.IntReturn or CallResult.IntReturn2))
                return false;
            producer ??= projection.In[0];
            if (!ReferenceEquals(producer, projection.In[0])) return false;
            int offset = projection.Imm == CallResult.IntReturn ? 0 : 8;
            lanes.Add(new(store, projection, offset));
        }
        if (producer == null || producer.Block is not { } from ||
            !_hblock.TryGetValue(from, out HBlock? emitted) ||
            lanes.Select(l => l.Offset).Distinct().Count() != size / 8 ||
            !ChosenCalls.TryGetValue(producer, out var chosen) || chosen.Shift != 0) return false;

        ObjectStoreProof.PhiOwnerWitness? phiOwner = nativeOwner.Op == Op.Phi
            ? CaptureObjectAggregatePhiOwner(nativeOwner, owner, producer, call) : null;
        if (nativeOwner.Op == Op.Phi && phiOwner == null) return false;

        HCall? invocation = null;
        HLocal? snapshot = null;
        HAssign? definition = null;
        var semantics = new List<(Node Node, Sem Semantic, Part[] Parts)>();
        if (size == 8)
        {
            if (!_sem.TryGetValue(lanes[0].Projection, out Sem? s) || s is not SVal value ||
                value.Expr.Type != aggregate || last.Target.Type != aggregate ||
                !ObjectStoreProof.SameLocation(last.Target, target)) return false;
            semantics.Add((lanes[0].Projection, value, []));
            if (value.Expr is HCall inline && ReferenceEquals(last.Value, inline)) invocation = inline;
            else if (value.Expr is HLocal captured && ObjectStoreProof.SameStable(last.Value, captured))
                snapshot = captured;
            else return false;
        }
        else
        {
            foreach (var lane in lanes)
            {
                if (!_sem.TryGetValue(lane.Projection, out Sem? semantic) ||
                    semantic is not SParts { Size: 8 } parts || parts.Parts.Count == 0) return false;
                foreach (Part part in parts.Parts)
                {
                    HExpr root = ObjectStoreProof.UnwrapIdentity(part.Value);
                    for (int depth = 0; depth < 12 && root is HField { Object: { } parent }; depth++) root = parent;
                    if (root is not HLocal local || local.Type != aggregate ||
                        local.Variable.Type != aggregate || !_h.Locals.Contains(local.Variable) ||
                        !local.Variable.AddressTaken || _frameVars.Values.Contains(local.Variable)) return false;
                    snapshot ??= local;
                    if (!ObjectStoreProof.SameStable(snapshot, local)) return false;
                }
                semantics.Add((lane.Projection, parts, parts.Parts.ToArray()));
            }
        }

        if (snapshot != null)
        {
            HAssign[] definitions = _h.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, snapshot.Variable)).ToArray();
            if (definitions.Length != 1 || definitions[0].Value is not HCall sourceCall ||
                definitions[0].Address != producer.Addr || !emitted.Statements.Contains(definitions[0])) return false;
            definition = definitions[0]; invocation = sourceCall;
        }
        if (invocation == null || !ReferenceEquals(chosen.Method, invocation.Method) ||
            invocation.Type != aggregate || invocation.Virtual || invocation.Constrained != null ||
            invocation.Alternatives.Count != 0 || invocation.ReceiverIndependentTarget != null ||
            !ObjectAggregateSourceMethod(producer, invocation, chosen.Abi, out Func<bool> methodBound))
            return false;

        bool PartsMatch()
        {
            foreach (var lane in lanes)
            {
                var saved = semantics.Single(s => ReferenceEquals(s.Node, lane.Projection));
                if (!_sem.TryGetValue(saved.Node, out Sem? now) || !ReferenceEquals(now, saved.Semantic)) return false;
                if (size == 8)
                {
                    if (now is not SVal v || (snapshot == null
                        ? !ReferenceEquals(v.Expr, invocation)
                        : !ObjectStoreProof.SameStable(v.Expr, snapshot))) return false;
                    continue;
                }
                if (now is not SParts { Size: 8 } parts || !parts.Parts.SequenceEqual(saved.Parts) || snapshot == null)
                    return false;
                var wordLeaves = leaves.Where(leaf => lane.Offset <= leaf.Offset &&
                    leaf.Offset + leaf.Size <= lane.Offset + 8).ToArray();
                if (parts.Parts.Count != wordLeaves.Length) return false;
                var seen = new HashSet<int>();
                foreach (Part part in parts.Parts)
                {
                    if (!ObjectStoreProof.FieldPath(ObjectStoreProof.UnwrapIdentity(part.Value), snapshot,
                            _p.Layouts, _m.Sigs, out FieldDef[] path)) return false;
                    int index = Array.FindIndex(wordLeaves, leaf => leaf.Path.SequenceEqual(path));
                    if (index < 0 || !seen.Add(index) || part.Offset != wordLeaves[index].Offset - lane.Offset ||
                        part.Size != wordLeaves[index].Size || part.Value.Type != wordLeaves[index].Type) return false;
                }
            }
            return true;
        }
        if (!PartsMatch()) return false;
        HAssign[] writes;
        if (ObjectStoreProof.SameLocation(last.Target, target) &&
            (snapshot == null ? ReferenceEquals(last.Value, invocation) : ObjectStoreProof.SameStable(last.Value, snapshot)))
            writes = [last];
        else
        {
            if (_cur.Statements.Count < leaves.Length) return false;
            writes = _cur.Statements.TakeLast(leaves.Length).OfType<HAssign>().ToArray();
            if (writes.Length != leaves.Length) return false;
        }
        bool Bound() =>
            _hblock.TryGetValue(block, out HBlock? consumer) && ReferenceEquals(consumer, current) &&
            _hblock.TryGetValue(from, out HBlock? emitter) && ReferenceEquals(emitter, emitted) &&
            _sem.TryGetValue(nativeOwner, out Sem? binding) && ReferenceEquals(binding, ownerSemantic) &&
            binding is SVal retainedOwner && ObjectStoreProof.SameStable(owner, retainedOwner.Expr) &&
            ObjectAggregateOwnerBinding(owner, nativeOwner, ownerType2) &&
            (snapshot == null || _h.Locals.Contains(snapshot.Variable) && !_frameVars.Values.Contains(snapshot.Variable)) &&
            ChosenCalls.TryGetValue(producer, out var selected) &&
            ReferenceEquals(selected.Method, chosen.Method) && ReferenceEquals(selected.Abi, chosen.Abi) &&
            selected.Shift == 0 && methodBound() && PartsMatch();
        var source = new ObjectStoreProof.Source(producer, invocation, chosen.Abi, emitted, snapshot, definition);
        var proof = ObjectStoreProof.Record(_fn, _cfg, _h, _cur, target, nativeOwner, source,
            lanes.ToArray(), writes, _p.Layouts, _m.Sigs, Bound, phiOwner);
        if (proof == null || !ObjectStoreProof.CanElide(proof, call, address, _cur, managedVoid, IsUsed))
            return false;
        string sourceKind = size == 8 ? "single call result" : "paired call result";
        _h.Notes.Add($"object aggregate store barrier ({sourceKind}, {aggregate.DisplayName}): 0x{call.Addr:X}");
        return true;
    }

    private static bool ObjectAggregateStoreSuffix(Node call, int count, out Node[] stores)
    {
        stores = [];
        if (count is not (1 or 2) || call.Block is not { } block) return false;
        int at = block.Nodes.IndexOf(call);
        if (at < 0) return false;
        var found = new List<Node>();
        for (int i = at - 1, budget = 0; i >= 0 && budget++ < 64; i--)
        {
            Node node = block.Nodes[i];
            if (node.Dead || !node.IsEffect) continue;
            if (node is not { Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2 } ||
                node.In[1] is not { Op: Op.Proj, Type: VT.I64, In.Length: 1 }) return false;
            found.Add(node);
            if (found.Count == count) { found.Reverse(); stores = found.ToArray(); return true; }
        }
        return false;
    }

    private static bool ObjectAggregateAddressRoot(Node address, out Node root)
    {
        root = address;
        for (int depth = 0; depth < 16; depth++)
        {
            if (root.Dead || root.Type != VT.I64) return false;
            if (root.Op is not (Op.Add or Op.Sub))
                return root.Op is Op.Param or Op.Load or Op.Proj or Op.Phi;
            if (root.Aux != null || root.In.Length != 2 ||
                root.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 })
                return false;
            root = root.In[0];
        }
        return false;
    }

    private bool ObjectAggregateOwnerBinding(HExpr owner, Node native, TypeSig type)
    {
        if (type.ContainsGenericParameter || type.IsValueType ||
            !ParametricReferenceFieldLayout.Reference(type)) return false;
        if (owner is HLocal local)
            return local.Type == type && local.Variable.Type == type && !local.Variable.AddressTaken &&
                _h.Locals.Contains(local.Variable) && !_frameVars.Values.Contains(local.Variable);
        if (owner is not HArg { Index: -1 } || _method.IsStatic ||
            _method.GenericParameters.Length != 0 || _method.DeclaringType.GenericParameters.Length != 0 ||
            _method.DeclaringType.Sig != type || !_abi.Known || _abi.UsesFullySharedRuntime ||
            _abi.UsesFullySharedReturnBuffer || _abi.Params.Count(p => p.Role == ParamRole.This) != 1 ||
            _abi.This is not { Pass: PassKind.Integer, Count: 1, Size: 8, Position: 0 } receiver ||
            receiver.Type != type || !_fn.Params.TryGetValue(_fn.Regs.IntArgs[0], out Node? parameter) ||
            !ReferenceEquals(parameter, native)) return false;
        return WholeAggregateCallArgumentProof.SameAbi(_abi, new Aapcs64Abi(_m, _p.Layouts).For(_method, [], []));
    }

    private bool ObjectAggregateSourceMethod(Node producer, HCall invocation, MethodAbi abi,
        out Func<bool> bound)
    {
        bound = () => false;
        if (producer.Aux is not CallInfo { Target: > 0, Indirect: false, Intrinsic: null, NoReturn: false } info ||
            invocation.Method.IsVirtual || invocation.Method.IsAbstract || invocation.Method.IsConstructor ||
            (invocation.Method.Flags & MethodDef.PInvokeImpl) != 0) return false;
        TypeSig[] classes = invocation.DeclaringType is GenericInstSig generic ? generic.Arguments : [];
        TypeSig[] methods = invocation.MethodArguments;
        if (classes.Length != invocation.Method.DeclaringType.GenericParameters.Length ||
            methods.Length != invocation.Method.GenericParameters.Length ||
            classes.Concat(methods).Any(t => t.ContainsGenericParameter) ||
            !WholeAggregateCallArgumentProof.SameAbi(abi,
                new Aapcs64Abi(_m, _p.Layouts).For(invocation.Method, classes, methods))) return false;
        ulong target = info.Target;
        MethodDef method = invocation.Method;
        Func<bool> selected;
        if (classes.Length == 0 && methods.Length == 0)
        {
            bool Ordinary() => method.Address == target &&
                _m.MethodsByAddress.TryGetValue(target, out var found) &&
                found.Count == 1 && ReferenceEquals(found[0], method) &&
                (!_m.InstsByAddress.TryGetValue(target, out var instances) || instances.Count == 0);
            if (!Ordinary()) return false;
            selected = Ordinary;
        }
        else
        {
            // Shared generic code needs the real, already resolved MethodInfo
            // operand; the selected address alone cannot identify type arguments.
            AbiParam[] descriptors = abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
            if (descriptors.Length != 1 || descriptors[0].Pass != PassKind.Integer ||
                _fn.Regs.IsStackPosition(descriptors[0].Position) ||
                IntAt(producer, descriptors[0].Position) is not { } descriptor ||
                !_sem.TryGetValue(descriptor, out Sem? semantic) ||
                semantic is not SMethod { Inst: { } instance } named ||
                !ReferenceEquals(named.Method, method)) return false;
            TypeSig[] savedClasses = instance.ClassArguments.ToArray();
            TypeSig[] savedMethods = instance.MethodArguments.ToArray();
            bool DescriptorBound() =>
                ReferenceEquals(IntAt(producer, descriptors[0].Position), descriptor) &&
                _sem.TryGetValue(descriptor, out Sem? now) && ReferenceEquals(now, semantic) &&
                ReferenceEquals(named.Method, method) && ReferenceEquals(named.Inst, instance) &&
                ReferenceEquals(instance.Method, method) &&
                instance.ClassArguments.SequenceEqual(savedClasses) && instance.MethodArguments.SequenceEqual(savedMethods) &&
                savedClasses.SequenceEqual(classes) && savedMethods.SequenceEqual(methods);
            bool ExactInstance() => DescriptorBound() && instance.Address == target &&
                _m.InstsByAddress.TryGetValue(target, out var found) && found.Contains(instance);
            if (ExactInstance()) selected = ExactInstance;
            else
            {
                // Address zero keeps the concrete descriptor identity. A separate,
                // registered canonical reference body must prove this exact target.
                // Initial scope uses the already normalized immutable MethodInfo slot.
                if (!DescriptorBound() || descriptor is not { Op: Op.SlotValue, Type: VT.I64,
                        Dead: false, Aux: null, In.Length: 0 } ||
                    ClosedReferenceSharedMethodBodyProof.Capture(_m, _p.Layouts, method,
                        instance, target, abi) is not { } sharedBody)
                    return false;
                long slot = descriptor.Imm; ulong pc = descriptor.Addr; Block? block = descriptor.Block;
                Node[] inputs = producer.In.ToArray(); ArgSlot[] slots = info.Slots.ToArray();
                selected = () => producer is { Op: Op.Call, Dead: false } &&
                    info is { Indirect: false, Intrinsic: null, NoReturn: false } &&
                    producer.In.SequenceEqual(inputs) && info.Slots.SequenceEqual(slots) &&
                    DescriptorBound() && descriptor is { Op: Op.SlotValue, Type: VT.I64,
                    Dead: false, Aux: null, In.Length: 0 } && descriptor.Imm == slot &&
                    descriptor.Addr == pc && ReferenceEquals(descriptor.Block, block) && sharedBody();
            }
        }
        bound = () => producer.Aux is CallInfo current && ReferenceEquals(current, info) &&
            current.Target == target && ReferenceEquals(invocation.Method, method) &&
            invocation.MethodArguments.SequenceEqual(methods) &&
            (invocation.DeclaringType is GenericInstSig g ? g.Arguments : []).SequenceEqual(classes) &&
            selected() && WholeAggregateCallArgumentProof.SameAbi(abi,
                new Aapcs64Abi(_m, _p.Layouts).For(method, classes, methods));
        return true;
    }
}
