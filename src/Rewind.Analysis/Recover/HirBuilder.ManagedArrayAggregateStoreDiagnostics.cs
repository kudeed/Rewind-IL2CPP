using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>Opt-in passive snapshots from the existing primary array-barrier gate.</summary>
public static class ManagedArrayAggregateStoreDiagnostics
{
    // A serialized immutable event exposes no mutable recovery objects.
    public static Action<string>? DiagnosticSink { get; set; }
    public static Func<ulong, ulong, bool>? DiagnosticSelection { get; set; }
    private static long _failures;
    public static long ObservationFailures => System.Threading.Interlocked.Read(ref _failures);
    internal static void Failed() => System.Threading.Interlocked.Increment(ref _failures);

    public static IDisposable Install(Func<ulong, ulong, bool> selected, Action<string> sink) =>
        new Scope(selected, sink);

    private sealed class Scope : IDisposable
    {
        private readonly Action<string>? _previousSink = DiagnosticSink;
        private readonly Func<ulong, ulong, bool>? _previousSelector = DiagnosticSelection;
        private int _disposed;

        internal Scope(Func<ulong, ulong, bool> selected, Action<string> sink)
        {
            ArgumentNullException.ThrowIfNull(selected); ArgumentNullException.ThrowIfNull(sink);
            DiagnosticSelection = selected; DiagnosticSink = sink;
        }

        public void Dispose()
        {
            if (System.Threading.Interlocked.Exchange(ref _disposed, 1) != 0) return;
            DiagnosticSink = _previousSink; DiagnosticSelection = _previousSelector;
        }
    }
}

public sealed partial class HirBuilder
{
    private bool RefuseManagedArrayAggregateStore(Node call, Node? address, string gate, string route)
    {
        ObserveManagedArrayAggregateStore(call, address, "refused", gate, route);
        return false;
    }

    private void ObserveManagedArrayAggregateStore(Node call, Node? address, string state, string gate, string route)
    {
        var sink = ManagedArrayAggregateStoreDiagnostics.DiagnosticSink;
        var selected = ManagedArrayAggregateStoreDiagnostics.DiagnosticSelection;
        if (sink == null || selected == null) return;
        try
        {
            if (!selected(_fn.Address, call.Addr)) return;
            object? Expr(HExpr? expression, int depth = 0)
            {
                if (expression == null) return null;
                return new
                {
                    identity = System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(expression),
                    kind = expression.GetType().Name, type = expression.Type?.Key,
                    local = expression is HLocal local ? new
                    {
                        identity = System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(local.Variable),
                        local.Variable.Index, declared = local.Variable.Type.Key, local.Variable.AddressTaken,
                        listed = _h.Locals.Contains(local.Variable),
                    } : null,
                    argument = expression is HArg arg ? arg.Index : (int?)null,
                    constant = expression is HConst constant ? constant.Value?.ToString() : null,
                    field = expression is HField field ? new
                    {
                        field.Field.Index, field.Field.Name, field.Field.Offset,
                        type = field.Field.Type.Key, declaring = field.DeclaringType?.Key,
                    } : null,
                    conversion = expression is HConv conversion ? conversion.Kind.ToString() : null,
                    method = expression is HCall invocation ? invocation.Method.Index : (int?)null,
                    children = depth >= 4 ? Array.Empty<object?>() : expression switch
                    {
                        HElement element => new[] { Expr(element.Array, depth + 1), Expr(element.Index, depth + 1) },
                        HField fieldValue => new[] { Expr(fieldValue.Object, depth + 1) },
                        HConv converted => new[] { Expr(converted.Operand, depth + 1) },
                        HAddressOf taken => new[] { Expr(taken.Target, depth + 1) },
                        _ => Array.Empty<object?>(),
                    },
                };
            }
            object Statement(HStmt statement) => new
            {
                identity = System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(statement),
                kind = statement.GetType().Name, pc = $"0x{statement.Address:X}",
                target = statement is HAssign assignment ? Expr(assignment.Target) : null,
                value = statement is HAssign assigned ? Expr(assigned.Value) : null,
            };
            object Native(Node node) => new
            {
                node.Id, pc = $"0x{node.Addr:X}", op = node.Op.ToString(), type = node.Type.ToString(),
                node.Imm, node.Dead, block = node.Block?.Id, inputs = node.In.Select(n => n.Id).ToArray(),
                auxiliary = node.Aux?.GetType().Name,
                target = node.Aux is CallInfo info ? $"0x{info.Target:X}" : null,
            };
            object? Semantic(Node node)
            {
                if (!_sem.TryGetValue(node, out Sem? semantic)) return null;
                return new
                {
                    kind = semantic.GetType().Name,
                    value = semantic is SVal value ? Expr(value.Expr) : null,
                    size = semantic is SParts parts ? parts.Size : (int?)null,
                    parts = semantic is SParts pieces ? pieces.Parts.Take(8).Select(p =>
                        new { p.Offset, p.Size, value = Expr(p.Value) }).ToArray() : null,
                };
            }
            // Read existing nodes only. No Eval, ResolvePlace, proof replay,
            // Recover, Lift, fresh builder, or recovery-state assignment.
            var graph = new List<Node>();
            var seen = new HashSet<Node>();
            var pending = new Stack<Node>();
            if (address != null) pending.Push(address);
            while (pending.Count != 0 && graph.Count < 64)
            {
                Node node = pending.Pop();
                if (!seen.Add(node)) continue;
                graph.Add(node);
                for (int i = node.In.Length - 1; i >= 0; i--) pending.Push(node.In[i]);
            }
            Block? block = call.Block;
            int markAt = block?.Nodes.IndexOf(call) ?? -1;
            Node[] preceding = block != null && markAt >= 0 ? block.Nodes.Take(markAt).TakeLast(12).ToArray() : [];
            var values = preceding.Where(n => n.Op == Op.Store && n.In.Length == 2).Select(n => n.In[1]).ToHashSet();
            var paired = _pairedAggregateResults.Where(p => values.Contains(p.Key.Low) || values.Contains(p.Key.High))
                .Take(4).Select(p =>
                {
                    var result = p.Value;
                    bool chosen = ChosenCalls.TryGetValue(result.Call, out var choice);
                    return new
                    {
                        low = Native(p.Key.Low), high = Native(p.Key.High),
                        low_semantic = Semantic(p.Key.Low), high_semantic = Semantic(p.Key.High),
                        producer = Native(result.Call), type = result.Type.Key,
                        emitted_block = result.Block.Id, emitted_scope = result.Block.Scope,
                        emitted_index = result.Block.Statements.IndexOf(result.Assignment),
                        produced = Statement(result.Assignment), value_local = result.Value.Index,
                        selected_method = chosen ? choice.Method.Index : (int?)null,
                        selected_abi = !chosen ? null : new
                        {
                            choice.Shift, choice.Abi.Known, kind = choice.Abi.Return.ToString(),
                            choice.Abi.ReturnSize, return_type = choice.Abi.ReturnType.Key,
                            choice.Abi.UsesFullySharedRuntime, choice.Abi.UsesFullySharedReturnBuffer,
                        },
                    };
                }).ToArray();
            string frozen = JsonSerializer.Serialize(new
            {
                schema = "managed-array-aggregate-store-observation-v1",
                state, gate, route, method_token = $"0x{_method.Token:X8}", method_index = _method.Index,
                function = $"0x{_fn.Address:X}", mark_pc = $"0x{call.Addr:X}",
                building = _building, peeking = _peeking, marker = Native(call),
                current_hir_block = _cur?.Id, current_hir_scope = _cur?.Scope,
                hir_tail = _cur?.Statements.TakeLast(4).Select(Statement).ToArray(),
                native_prefix = preceding.Select(Native).ToArray(),
                address_graph = graph.Select(n => new { native = Native(n), semantic = Semantic(n) }).ToArray(),
                address_graph_truncated = pending.Count != 0,
                source_semantics = values.Select(n => new { native = Native(n), semantic = Semantic(n) }).ToArray(),
                paired_results = paired,
            });
            sink(frozen);
        }
        catch
        {
            // Selector, snapshot serialization and sink failures do not change
            // the recovery result, statements, notes or diagnostic counts.
            ManagedArrayAggregateStoreDiagnostics.Failed();
        }
    }
}
