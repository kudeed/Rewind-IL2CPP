using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This helper is already recognized by its complete native/API contract. The
    // unresolved question is caller-level: does its returned invoke-data pair
    // feed exactly one indirect call, and can that call be bound to a managed
    // interface member without dropping generic/RCW/variance/failure effects?
    // Capture the existing graph only; never Eval, replay, rewrite or infer a target.
    private void ObserveInterfaceInvokeDataEntry(Node call, ulong target)
    {
        A64Lifter.TryObserveExceptionPlan(_fn.Address, "hir-interface-invoke-data-entry/caller-proof-pending", () =>
        {
            const int maxNodes = 96, maxDepth = 4, maxInputs = 12, maxText = 160;
            string? Text(string? value) => value == null || value.Length <= maxText ? value : value[..maxText];
            var nodes = new List<(Node Node, int Depth)> { (call, 0) };
            var seen = new HashSet<Node> { call };
            foreach (Node input in call.In.Take(maxInputs))
                if (seen.Add(input)) nodes.Add((input, 0));
            bool limited = call.In.Length > maxInputs;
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
                node_id = node.Id, op = node.Op.ToString(), value_type = node.Type.ToString(),
                native_pc = $"0x{node.Addr:X}", dead = node.Dead, immediate = node.Imm, unsigned_immediate = node.UImm,
                block_id = node.Block?.Id, input_count = node.In.Length,
                inputs = node.In.Take(maxInputs).Select((input, index) => new
                { index, node_id = input.Id, op = input.Op.ToString(), native_pc = $"0x{input.Addr:X}", value_type = input.Type.ToString() }).ToArray(),
                use_count = _uses.TryGetValue(node, out List<Node>? all) ? all.Count : 0,
                call = node.Aux is CallInfo info ? new
                {
                    target = $"0x{info.Target:X}", indirect = info.Indirect, no_return = info.NoReturn,
                    intrinsic = Text(info.Intrinsic), slot_count = info.Slots.Count,
                    slots = info.Slots.Take(maxInputs).Select(slot => new { kind = slot.Kind.ToString(), slot.Index }).ToArray(),
                } : null,
            };
            Node[] indirect = nodes.Select(pair => pair.Node)
                .Where(node => node.Aux is CallInfo { Indirect: true }).ToArray();
            Node[] projections = nodes.Select(pair => pair.Node)
                .Where(node => node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call)).ToArray();
            return new
            {
                schema = "interface-invoke-data-caller-proof-pending-v1",
                original_method_index = _method.Index,
                caller_function = $"0x{_fn.Address:X}", caller_pc = $"0x{call.Addr:X}",
                helper_target = $"0x{target:X}", helper_kind = HelperKind.InterfaceInvokeDataEntry.ToString(),
                interpretation = "Known effectful helper; this snapshot proves neither a managed target nor transitive callee equivalence.",
                preserve_until_proved = new[] { "helper effect", "generic dispatch", "variance", "RCW", "metadata initialization", "failure path", "all physical return lanes" },
                truncated = limited || nodes.Any(pair => pair.Node.In.Length > maxInputs ||
                    _uses.TryGetValue(pair.Node, out List<Node>? users) && users.Count > maxNodes ||
                    pair.Node.Aux is CallInfo ci && ci.Slots.Count > maxInputs),
                limits = new { maxNodes, maxDepth, maxInputs, maxText },
                projections = projections.Select(Describe).ToArray(),
                indirect_call_count = indirect.Length,
                indirect_calls = indirect.Take(8).Select(Describe).ToArray(),
                nodes = nodes.Select(pair => Describe(pair.Node)).ToArray(),
            };
        });
    }
}
