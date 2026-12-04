using System.Runtime.CompilerServices;
using System.Text.Json;
using System.Threading;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

// A passive snapshot of an already existing planner invocation. No analysis API
// or native capture is called for diagnostics. Selection runs before any graph
// enumeration/serialization; an immutable JSON string is the only sink argument.
internal static class NativeCleanupInputDiagnostic
{
    internal static Action<string>? DiagnosticSink { get; set; }
    internal static Func<ulong, ulong, bool>? DiagnosticSelection { get; set; }
    private static int _failures;
    internal static int DiagnosticFailures => Volatile.Read(ref _failures);

    internal static void Observe(Function function, HMethod body, Node call, bool chosen, string stage)
    {
        var sink = DiagnosticSink; var selection = DiagnosticSelection;
        if (sink == null || selection == null) return;
        try
        {
            if (!selection(function.Address, call.Addr)) return;
            if (call.Aux is not CallInfo info) return;
            Node[] live = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
                .Where(n => !n.Dead).Distinct().ToArray();
            var uses = new Dictionary<Node, List<Node>>();
            foreach (Node user in live)
                foreach (Node input in user.In.Distinct())
                {
                    if (!uses.TryGetValue(input, out var users)) uses[input] = users = [];
                    users.Add(user);
                }
            int gpIndex = info.Slots.FindIndex(s => s == new ArgSlot(ArgSlotKind.IntReg, 1));
            var source = new HashSet<Node>(); var pending = new Stack<Node>();
            if (gpIndex >= 0 && gpIndex < call.In.Length) pending.Push(call.In[gpIndex]);
            while (pending.Count != 0 && source.Count < 512)
            {
                Node node = pending.Pop(); if (!source.Add(node)) continue;
                // A producer call is an effect root, not part of the pure input DAG.
                if (node.Op != Op.Call) foreach (Node input in node.In) pending.Push(input);
            }
            bool sourceTruncated = pending.Count != 0;
            var observed = new HashSet<Node>(source);
            foreach (Node user in uses.GetValueOrDefault(call, [])) observed.Add(user);
            var forward = new Queue<Node>(observed.Where(n => n.Op == Op.Proj));
            var followed = new HashSet<Node>();
            bool usesTruncated = false;
            while (forward.Count != 0)
            {
                Node node = forward.Dequeue(); if (!followed.Add(node)) continue;
                foreach (Node user in uses.GetValueOrDefault(node, []))
                {
                    if (observed.Count >= 1024 && !observed.Contains(user)) { usesTruncated = true; continue; }
                    observed.Add(user);
                    if (user.Op is Op.Phi or Op.ZExt) forward.Enqueue(user);
                }
            }
            var edges = observed.OrderBy(n => n.Id).SelectMany(n => uses.GetValueOrDefault(n, [])
                .SelectMany(user => user.In.Select((value, index) => (value, index))
                    .Where(p => ReferenceEquals(p.value, n))
                    .Select(p => new { from = n.Id, to = user.Id, input_index = p.index,
                        user_op = user.Op.ToString(), user_pc = Hex(user.Addr),
                        slot = user.Aux is CallInfo ci && p.index < ci.Slots.Count
                            ? ci.Slots[p.index].ToString() : null }))).Take(4097).ToArray();
            var hir = body.Blocks.SelectMany(b => b.Statements.Select(s => (Block: b, Statement: s)))
                .Where(p => p.Statement.Address == call.Addr).Select(p =>
                {
                    HOpaque? opaque = p.Statement switch
                    {
                        HEval eval => eval.Expression as HOpaque,
                        HAssign assignment => assignment.Value as HOpaque,
                        _ => null
                    };
                    return new { statement_identity = RuntimeHelpers.GetHashCode(p.Statement),
                        statement_kind = p.Statement.GetType().Name, pc = Hex(p.Statement.Address),
                        opaque_identity = opaque == null ? (int?)null : RuntimeHelpers.GetHashCode(opaque),
                        text = opaque?.Text, remark = opaque?.Remark,
                        certified_store_barrier = opaque?.CertifiedManagedStoreBarrier,
                        operand_count = opaque?.Operands.Length };
                }).ToArray();
            sink(JsonSerializer.Serialize(new
            {
                schema = "rewind.native-cleanup-gp-input.plan.v1",
                function = Hex(function.Address), function_end = Hex(function.End),
                call_pc = Hex(call.Addr), call_target = Hex(info.Target), stage,
                chosen_call = chosen, function_identity = RuntimeHelpers.GetHashCode(function),
                hir_identity = RuntimeHelpers.GetHashCode(body),
                call = NodeOf(call), gp1_input_index = gpIndex,
                inputs = call.In.Select(NodeOf).ToArray(),
                slots = info.Slots.Select(s => new { kind = s.Kind.ToString(), index = s.Index }).ToArray(),
                origins_identity = info.SpeculativeStackInputs == null ? (int?)null
                    : RuntimeHelpers.GetHashCode(info.SpeculativeStackInputs),
                origins = info.SpeculativeStackInputs?.Select(p => new
                    { key = NodeOf(p.Key), slot = p.Value.Slot, address = NodeOf(p.Value.Address) }).ToArray(),
                source_nodes = source.OrderBy(n => n.Id).Select(NodeOf).ToArray(), source_truncated = sourceTruncated,
                observed_nodes = observed.OrderBy(n => n.Id).Select(NodeOf).ToArray(),
                use_edges = edges.Take(4096).ToArray(), uses_truncated = usesTruncated || edges.Length > 4096,
                cleanup_users = uses.GetValueOrDefault(call, []).Select(NodeOf).ToArray(),
                native_observation_matches = body.UnidentifiedNativeCalls.Count(o =>
                    o == new NativeCallObservation(call.Addr, info.Target, false, false)),
                hir_statements = hir
            }));
        }
        catch
        {
            // Neither a throwing selector nor a sink may affect acceptance/trim.
            Interlocked.Increment(ref _failures);
        }
    }

    private static string Hex(ulong value) => $"0x{value:X}";
    private static object NodeOf(Node node) => new
    {
        id = node.Id, identity = RuntimeHelpers.GetHashCode(node), op = node.Op.ToString(),
        type = node.Type.ToString(), imm = node.Imm, pc = Hex(node.Addr), dead = node.Dead,
        block = node.Block?.Id, inputs = node.In.Select(n => n.Id).ToArray(),
        call = node.Aux is CallInfo info ? new
        {
            target = Hex(info.Target), indirect = info.Indirect, no_return = info.NoReturn,
            intrinsic = info.Intrinsic, slots = info.Slots.Select(s => s.ToString()).ToArray()
        } : null
    };
}
