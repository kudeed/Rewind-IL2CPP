using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private int _virtualCallSplitNodes;

    // Calls with different reference parameter types can share one physical ABI. Keep each call's
    // original typed arguments by asking the existing CFG splitter to give the join back to its
    // incoming paths, instead of selecting one signature for a widened object-valued phi.
    private void RequestVirtualCallSplit(Node call, Node target)
    {
        if (NoMergedDispatch || call.Op is not (Op.Call or Op.TailCall) || target.Op != Op.Phi || target.Dead ||
            call.Block is not { } block || !ReferenceEquals(target.Block, block) ||
            _fn.TryRegions.Count != 0 || block.Scope != -1 || block.Preds.Count is < 2 or > 4 ||
            block.Nodes.Count > 64 || !_cfg.IsReachable(block) ||
            call.Aux is not CallInfo { Indirect: true, Target: 0, Intrinsic: null, NoReturn: false } info ||
            info.Slots.Count != call.In.Length || info.Slots.Count == 0 || info.Slots[0].Kind != ArgSlotKind.Target ||
            !ReferenceEquals(call.In[0], target) || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 || Projections(call).Values.Any(IsUsed) ||
            !VirtualSplitBlock(block)) return;
        // A tail call has no result projection; that does not make its return value unused.
        // Admit only a real terminal void-to-void dispatch. The per-edge proof below still
        // requires every candidate's exact void ABI, receiver, descriptor and arguments.
        if (call.Op == Op.TailCall && (!_abi.Known || _abi.Return != ReturnKind.Void ||
            !_abi.ReturnType.IsVoid || _abi.ReturnBuffer != null || !_method.ReturnType.IsVoid ||
            block.Succs.Count != 0 || !ReferenceEquals(block.Terminator, call) ||
            !ReferenceEquals(block.Nodes.LastOrDefault(node => !node.Dead), call))) return;

        int budget = 64;
        var active = new HashSet<Node>();
        var edges = new Dictionary<Block, int>();
        var methods = new HashSet<MethodDef>();
        MethodAbi? commonAbi = null;
        bool Visit(Node value)
        {
            if (--budget < 0 || value.Dead || value.Type != VT.I64 || !active.Add(value)) return false;
            try
            {
                if (value.Op == Op.Phi)
                {
                    if (value.Block is not { } owner || !owner.Phis.Contains(value) ||
                        owner.Preds.Count is < 2 or > 4 || value.In.Length != owner.Preds.Count ||
                        owner.Scope != -1 || !_cfg.IsReachable(owner) || edges.ContainsKey(owner)) return false;
                    for (int edge = 0; edge < value.In.Length; edge++)
                    {
                        edges[owner] = edge;
                        bool valid = Visit(value.In[edge]);
                        edges.Remove(owner);
                        if (!valid) return false;
                    }
                    return true;
                }
                if (Peek(value) is not SVTable { MethodInfo: false } selected) return false;
                TypeSig? actualReceiver = Peek(selected.Object) switch
                {
                    SVal v => v.Type,
                    SNewObject made => made.Type,
                    _ => null,
                };
                TypeSig? contract = selected.Interface ?? VirtualReceiverType(selected.Object, actualReceiver, value);
                if (contract?.Definition is not { } ownerType || ownerType.IsValueType ||
                    contract.ContainsGenericParameter || ownerType.GenericParameters.Length != 0) return false;
                MethodDef? method;
                if (selected.Interface != null)
                {
                    MethodDef[] slots = ownerType.Methods.Where(m => m.HasSlot && m.Slot == selected.Slot && !m.IsStatic).ToArray();
                    method = slots.Length == 1 ? slots[0] : null;
                }
                else method = FindVirtual(contract, selected.Slot);
                if (method == null || method.IsStatic || !method.IsVirtual || !method.ReturnType.IsVoid ||
                    method.GenericParameters.Length != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
                    method.Parameters.Any(p => !IsReference(p.Type) || p.Type.ContainsGenericParameter)) return false;
                MethodAbi abi = _p.Abi.For(method, [], []);
                if (!abi.Known || abi.UsesFullGenericSharing || abi.Return != ReturnKind.Void || abi.ReturnBuffer != null ||
                    abi.This is not { Position: 0 } || abi.Params.Any(p => p.Pass != PassKind.Integer ||
                        p.Count != 1 || p.Size != _ptr || p.Position is < 0 or > 7) ||
                    !ReferenceEquals(Way(IntAt(call, 0)), selected.Object)) return false;
                AbiParam[] descriptors = abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
                if (descriptors is not [var descriptor] || Way(IntAt(call, descriptor.Position)) is not { } hidden ||
                    Peek(hidden) is not SVTable { MethodInfo: true } named ||
                    !ReferenceEquals(named.Object, selected.Object) || named.Slot != selected.Slot ||
                    named.Interface?.Key != selected.Interface?.Key) return false;
                foreach (AbiParam parameter in abi.Params.Where(p => p.Role == ParamRole.Argument))
                {
                    Node? argument = Way(IntAt(call, parameter.Position));
                    if (argument == null || parameter.Type == null) return false;
                    if (argument.IsConstValue(0)) continue;
                    TypeSig? actual = Peek(argument) switch
                    {
                        SVal v => v.Type,
                        SNewObject made => made.Type,
                        _ => null,
                    };
                    if (!ExactDispatchReference(actual, parameter.Type) &&
                        !ExactDispatchReference(TestedType(argument, value.Block), parameter.Type)) return false;
                }
                if (commonAbi != null && (abi.Params.Count != commonAbi.Params.Count ||
                    abi.Params.Zip(commonAbi.Params).Any(p => p.First.Role != p.Second.Role ||
                        p.First.ArgumentIndex != p.Second.ArgumentIndex || p.First.Position != p.Second.Position ||
                        p.First.Pass != p.Second.Pass || p.First.Count != p.Second.Count ||
                        p.First.Size != p.Second.Size || p.First.IsDouble != p.Second.IsDouble))) return false;
                commonAbi ??= abi;
                methods.Add(method);
                return methods.Count <= 8;
            }
            finally { active.Remove(value); }
        }
        Node? Way(Node? value)
        {
            var seen = new HashSet<Node>();
            while (value is { Op: Op.Phi, Block: { } owner } && edges.TryGetValue(owner, out int edge))
            {
                if (!seen.Add(value) || value.In.Length != owner.Preds.Count || edge >= value.In.Length) return null;
                value = value.In[edge];
            }
            return value;
        }
        if (!Visit(target) || methods.Count < 2) return;
        int extra = (block.Preds.Count - 1) * block.Nodes.Count(n => !n.Dead);
        if (_virtualCallSplitNodes + extra > 256 || MergedObjects.Contains(target)) return;
        _virtualCallSplitNodes += extra;
        // ClassMerges.SplitAt still supplies the complete SSA-use/separability check. No call is
        // accepted by this request: each cloned call must pass the ordinary resolver on the rebuild.
        MergedObjects.Add(target);
    }

    private bool ExactDispatchReference(TypeSig? actual, TypeSig expected)
    {
        if (actual == null || !IsReference(actual) || !IsReference(expected) ||
            actual.ContainsGenericParameter || expected.ContainsGenericParameter) return false;
        if (expected.Key == _object.Key) return true;
        var seen = new HashSet<string>();
        var pending = new Stack<TypeSig>();
        pending.Push(actual);
        while (pending.TryPop(out TypeSig? type))
        {
            if (!seen.Add(type.Key)) continue;
            if (seen.Count > 128) return false;
            if (type.Key == expected.Key) return true;
            if (type.Definition is not { } definition) continue;
            TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
            if (arguments.Length != definition.GenericParameters.Length) return false;
            if (definition.BaseType is { } basis) pending.Push(_m.Sigs.Substitute(basis, arguments, []));
            foreach (TypeSig implemented in definition.Interfaces)
                pending.Push(_m.Sigs.Substitute(implemented, arguments, []));
        }
        return false;
    }

    private bool VirtualSplitBlock(Block block, bool allowCycle = false, bool allowLoopHeader = false)
    {
        if (block.Preds.Distinct().Count() != block.Preds.Count ||
            block.Preds.Any(p => p.Scope != block.Scope || p.Succs.Count(s => ReferenceEquals(s, block)) != 1) ||
            block.Phis.Any(p => !p.Dead && (p.In.Length != block.Preds.Count || p.Aux != null)) ||
            _l.Normalization.CopyInitializations.Keys.Any(n => ReferenceEquals(n.Block, block)) ||
            _l.Normalization.Casts.Any(c => ReferenceEquals(c.At, block) || ReferenceEquals(c.From?.Block, block) ||
                c.Over?.Any(n => ReferenceEquals(n.Block, block)) == true) ||
            _l.Normalization.CheckedArithmetic.Count != 0)
            return false;
        // Keep node-keyed normalization facts and exception gates out of this new cloning path.
        if (block.Nodes.Any(n => n.Aux != null && !(n.Op is Op.Call or Op.TailCall &&
                n.Aux is CallInfo { Intrinsic: null } || n.Op == Op.Switch && n.Aux is List<Block>) ||
            n.Op == Op.Idiom || n.Op == Op.Branch && n.In.Length == 1 && Function.IsTryEntry(n.In[0]))) return false;
        // A call in a loop body can be duplicated per incoming edge when its outputs immediately
        // rejoin. A loop header additionally requires the separate closed reference-return induction;
        // even that path excludes a direct self edge.
        if (allowCycle) return allowLoopHeader
            ? !block.Preds.Contains(block) && !block.Succs.Contains(block)
            : !block.Preds.Any(p => _cfg.Dominates(block, p));
        var seen = new HashSet<Block>();
        var pending = new Stack<Block>(block.Succs);
        while (pending.TryPop(out Block? next))
        {
            if (ReferenceEquals(next, block)) return false;
            if (!seen.Add(next)) continue;
            if (seen.Count > 512) return false;
            foreach (Block successor in next.Succs) pending.Push(successor);
        }
        return true;
    }
}
