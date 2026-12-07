using Rewind.Analysis.Arm64;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitRuntimeClassConstructor(Node call, HelperInfo helper, bool tail)
    {
        // Keep the physical return convention unknown until every real consumer
        // has been checked. The runtime API's logical void signature is not proof
        // that a surviving x0/x1/FP result may be discarded.
        if (tail || helper is not { Kind: HelperKind.RuntimeClassConstructor,
                IntArgs: 1, NoReturn: false, ReturnsValue: false })
            return RefuseRuntimeClassConstructor(call, "helper-contract-or-tail");
        if (call.Op != Op.Call || call.Type != VT.None || call.Aux is not CallInfo
                { Indirect: false, NoReturn: false, Intrinsic: null } info)
            return RefuseRuntimeClassConstructor(call, "mir-call-shape");
        if (call.In.Length != 1 || info.Slots.Count != 1 ||
            info.Slots[0] is not { Kind: ArgSlotKind.IntReg, Index: 0 })
            return RefuseRuntimeClassConstructor(call, "argument-slots");
        if (!DispatchReturnLanes(call, ReturnKind.Void))
            return RefuseRuntimeClassConstructor(call, "live-return-lane");
        if (_uses.TryGetValue(call, out List<Node>? users) && users.Any(n => !n.Dead && n.Op != Op.Proj))
            return RefuseRuntimeClassConstructor(call, "direct-result-use");

        // Deliberately no Eval/Value probing: rejected callers must leave their
        // original metadata/native expression and diagnostics untouched. A direct
        // TypeInfo slot is non-null and identifies one exact runtime type; object
        // headers, System.Type values, arbitrary pointers and inferred annotations
        // do not establish that contract.
        Node klass = call.In[0];
        if (klass is not { Op: Op.SlotValue, Type: VT.I64 } || klass.In.Length != 0)
            return RefuseRuntimeClassConstructor(call, "klass-node");
        TypeSig? target = _p.Defaults.Slots.TryGetValue(klass.UImm, out TypeDef? known) ? known.Sig :
            _m.ResolveUsageSlot(klass.UImm) is { Kind: UsageKind.TypeInfo, Type: { } named } ? named : null;
        if (target == null) return RefuseRuntimeClassConstructor(call, "typeinfo-unresolved");
        if (!ClosedRuntimeClassType(target)) return RefuseRuntimeClassConstructor(call, "target-not-closed", target);
        if (!PointerAggregateScalars.Nameable(target, _method.DeclaringType))
            return RefuseRuntimeClassConstructor(call, "target-not-nameable", target);
        if (RuntimeClassConstructorMethod() is not { } method)
            return RefuseRuntimeClassConstructor(call, "framework-reference", target);

        var token = new HTypeExpr(HTypeOp.TypeToken, target, null) { Type = method.Parameters[0].Type };
        var effect = new HCall { Method = method, Arguments = [token], Type = method.ReturnType };
        // Explicit at the original call, even for BeforeFieldInit types and even
        // without a following static access. Do not use a lazy result expression
        // or the metadata/ClassInit removal path.
        Emit(new HEval(effect), call.Addr);
        _h.Notes.Add($"explicit runtime class constructor for {target.DisplayName} retained at 0x{call.Addr:X}");
        return true;
    }


    private bool RefuseRuntimeClassConstructor(Node call, string stage, TypeSig? resolvedTarget = null)
    {
        // The selector/sink are the existing passive exception-plan channel. The
        // factory never evaluates a value, resolves metadata, checks another
        // proof, or edits the graph. A disabled observer allocates no snapshot.
        A64Lifter.TryObserveExceptionPlan(_fn.Address, "hir-runtime-class-constructor/refused", () =>
        {
            const int maxNodes = 64, maxDepth = 4, maxInputs = 16, maxText = 160;
            string? Text(string? value) => value == null || value.Length <= maxText ? value : value[..maxText];
            var nodes = new List<(Node Node, int Depth)> { (call, 0) };
            var seen = new HashSet<Node> { call };
            bool limited = false;
            foreach (Node input in call.In.Take(maxInputs))
                if (seen.Add(input)) nodes.Add((input, 0));
            if (call.In.Length > maxInputs) limited = true;
            for (int i = 0; i < nodes.Count; i++)
            {
                var (node, depth) = nodes[i];
                if (!_uses.TryGetValue(node, out List<Node>? uses)) continue;
                foreach (Node user in uses)
                {
                    if (seen.Contains(user)) continue;
                    if (depth >= maxDepth || nodes.Count == maxNodes) { limited = true; continue; }
                    seen.Add(user); nodes.Add((user, depth + 1));
                }
            }
            object Describe(Node node) => new
            {
                node_id = node.Id, op = node.Op.ToString(), vt = node.Type.ToString(),
                native_pc = $"0x{node.Addr:X}", dead = node.Dead, imm = node.Imm, uimm = node.UImm,
                block_id = node.Block?.Id, input_count = node.In.Length,
                inputs = node.In.Take(maxInputs).Select((input, index) => new
                { index, node_id = input.Id, op = input.Op.ToString(), native_pc = $"0x{input.Addr:X}" }).ToArray(),
                users = _uses.TryGetValue(node, out List<Node>? uses)
                    ? uses.Take(maxNodes).Select(n => n.Id).ToArray() : [],
                user_count = _uses.TryGetValue(node, out List<Node>? all) ? all.Count : 0,
                call = node.Aux is CallInfo info ? new
                {
                    target = $"0x{info.Target:X}", indirect = info.Indirect, no_return = info.NoReturn,
                    intrinsic = Text(info.Intrinsic), slot_count = info.Slots.Count,
                    slots = info.Slots.Take(maxInputs).Select(slot => new { kind = slot.Kind.ToString(), slot.Index }).ToArray(),
                } : null,
            };
            return new
            {
                schema = "runtime-class-constructor-refusal-v1", rejection_stage = stage,
                original_method_index = _method.Index, caller_pc = $"0x{call.Addr:X}",
                resolved_target_key = Text(resolvedTarget?.Key),
                truncated = limited || resolvedTarget is { } type && type.Key.Length > maxText || nodes.Any(pair =>
                    pair.Node.In.Length > maxInputs || _uses.TryGetValue(pair.Node, out List<Node>? users) && users.Count > maxNodes ||
                    pair.Node.Aux is CallInfo ci && (ci.Slots.Count > maxInputs || ci.Intrinsic is { Length: > maxText })),
                limits = new { maxNodes, maxDepth, maxInputs, maxText },
                interpretation = "first failed gate and bounded existing MIR users; no semantic proof or replay",
                nodes = nodes.Select(pair => Describe(pair.Node)).ToArray(),
            };
        });
        return false;
    }

    private static bool ClosedRuntimeClassType(TypeSig type, int depth = 0)
    {
        if (depth > 16 || type.ContainsGenericParameter) return false;
        return type switch
        {
            PrimitiveSig p => p.Element is not (Il2CppTypeEnum.Void or Il2CppTypeEnum.TypedByRef),
            TypeDefSig d => d.Definition.GenericParameters.Length == 0,
            GenericInstSig g => g.Arguments.Length != 0 &&
                g.Arguments.Length == g.Definition.GenericParameters.Length &&
                g.Arguments.All(a => ClosedRuntimeClassType(a, depth + 1)),
            _ => false
        };
    }

    private MethodDef? RuntimeClassConstructorMethod() => FrameworkClassConstructor.MethodFor(_m);
}
