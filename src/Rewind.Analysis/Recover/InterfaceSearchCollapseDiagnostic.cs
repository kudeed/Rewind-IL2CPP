using System.Runtime.CompilerServices;
using System.Text.Json;
using System.Threading;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

// Optional, passive first-gate observation. Collectors receive a serialized value,
// never a Function, Node, ABI, mutable collection, or callback into a proof.
internal static class InterfaceSearchCollapseDiagnostic
{
    internal static Action<string>? DiagnosticSink { get; set; }
    internal static Func<ulong, ulong, bool>? DiagnosticSelection { get; set; }
    private static int _diagnosticFailures;
    internal static int DiagnosticFailures => Volatile.Read(ref _diagnosticFailures);

    // Value-only provenance: no HIR/MIR object is exposed to a selector or sink.
    internal readonly record struct CopiedReceiverSite(int SourceId, ulong SourcePc,
        int ReloadId, ulong ReloadPc, int? HirBlock, int? HirScope, ulong? HirPc,
        string? StatementKind, string? ExpressionKind, string? OpaqueKind);

    internal static void Record(Function function, Node call, string phase, string gate,
        RetainedInterfaceSearchProof.Match? search = null, MethodAbi? abi = null, Node? witness = null,
        TypedInterfaceIntegerSnapshot.Epoch? epoch = null, CopiedReceiverSite? copiedReceiver = null)
    {
        Action<string>? sink = DiagnosticSink;
        Func<ulong, ulong, bool>? selection = DiagnosticSelection;
        if (sink == null || selection == null) return;
        try
        {
            // Selection precedes every graph walk and snapshot allocation. It receives
            // only numeric identities and may not affect a recovery decision by throwing.
            if (!selection(function.Address, call.Addr)) return;
            string snapshot = JsonSerializer.Serialize(new
            {
                schema = "rewind.interface-search-collapse.first-gate.v1",
                function = Hex(function.Address),
                call_pc = Hex(call.Addr),
                phase,
                gate,
                call = Describe(call),
                call_info = CallInputs(call),
                abi = DescribeAbi(abi),
                search = DescribeSearch(search),
                join_phis = call.Block is { } join
                    ? join.Phis.Where(n => !n.Dead).Select(Describe).ToArray()
                    : Array.Empty<object?>(),
                witness = Describe(witness),
                witness_users = Users(function, witness),
                epoch = epoch?.DescribeChanges(function),
                copied_receiver = copiedReceiver is { } copied ? new
                {
                    source_id = copied.SourceId,
                    source_pc = Hex(copied.SourcePc),
                    reload_id = copied.ReloadId,
                    reload_pc = Hex(copied.ReloadPc),
                    hir_block = copied.HirBlock,
                    hir_scope = copied.HirScope,
                    hir_pc = copied.HirPc is { } pc ? Hex(pc) : null,
                    statement_kind = copied.StatementKind,
                    expression_kind = copied.ExpressionKind,
                    opaque_kind = copied.OpaqueKind
                } : null
            });
            sink(snapshot);
        }
        catch
        {
            // A selector, serialization, or collector failure must not change the
            // original guard result, remove an effect, or abort the current recovery.
            Interlocked.Increment(ref _diagnosticFailures);
        }
    }

    private static string Hex(ulong address) => $"0x{address:X}";
    private static int Identity(object? value) => value == null ? 0 : RuntimeHelpers.GetHashCode(value);

    private static object? Describe(Node? node) => node == null ? null : new
    {
        node.Id,
        pc = Hex(node.Addr),
        op = node.Op.ToString(),
        type = node.Type.ToString(),
        node.Dead,
        immediate = node.Imm,
        block = node.Block?.Id,
        scope = node.Block?.Scope,
        auxiliary_kind = node.Aux?.GetType().Name,
        inputs = node.In.Select(input => new
        {
            input.Id,
            pc = Hex(input.Addr),
            op = input.Op.ToString(),
            type = input.Type.ToString(),
            input.Dead,
            immediate = input.Imm,
            block = input.Block?.Id,
            input_ids = input.In.Select(n => n.Id).ToArray()
        }).ToArray()
    };

    private static object? DescribeBlock(Block? block) => block == null ? null : new
    {
        block.Id,
        block.Scope,
        start = Hex(block.Start),
        end = Hex(block.End),
        predecessors = block.Preds.Select(b => b.Id).ToArray(),
        successors = block.Succs.Select(b => b.Id).ToArray()
    };

    private static object? DescribeSearch(RetainedInterfaceSearchProof.Match? search) => search == null ? null : new
    {
        search.Slot,
        receiver = search.Receiver.Id,
        interface_node = search.Interface.Id,
        entry = search.Entry.Id,
        lookup = Describe(search.Lookup),
        pointer = search.FunctionPointer.Id,
        klass = search.Klass.Id,
        count = search.CountLoad.Id,
        table = search.Table.Id,
        key = search.Key.Id,
        offset = search.Offset.Id,
        start = DescribeBlock(search.Start),
        preheader = DescribeBlock(search.Preheader),
        header = DescribeBlock(search.Header),
        latch = DescribeBlock(search.Latch),
        fast = DescribeBlock(search.Fast),
        slow = DescribeBlock(search.Lookup.Block)
    };

    private static object? DescribeAbi(MethodAbi? abi) => abi == null ? null : new
    {
        identity = Identity(abi),
        abi.Known,
        abi.UsesFullySharedRuntime,
        abi.UsesFullySharedReturnBuffer,
        has_return_buffer = abi.ReturnBuffer != null,
        return_kind = abi.Return.ToString(),
        return_type_identity = Identity(abi.ReturnType),
        abi.ReturnSize,
        abi.ReturnCount,
        parameters = abi.Params.Select(parameter => new
        {
            role = parameter.Role.ToString(),
            pass = parameter.Pass.ToString(),
            parameter.Position,
            parameter.Count,
            type_identity = Identity(parameter.Type)
        }).ToArray()
    };

    private static object? CallInputs(Node call) => call.Aux is not CallInfo info ? null : new
    {
        identity = Identity(info),
        target = Hex(info.Target),
        info.Indirect,
        info.NoReturn,
        slots = info.Slots.Select(slot => new { kind = slot.Kind.ToString(), slot.Index }).ToArray(),
        inputs = call.In.Select(Describe).ToArray(),
        origin_identity = Identity(info.SpeculativeStackInputs),
        origins = info.SpeculativeStackInputs?.OrderBy(p => p.Value.Slot).ThenBy(p => p.Key.Id)
            .Select(p => new { load = Describe(p.Key), slot = p.Value.Slot, address = Describe(p.Value.Address) }).ToArray()
    };

    private static object? Users(Function function, Node? witness)
    {
        if (witness == null) return null;
        Node[] users = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
            .Where(n => !n.Dead && n.In.Any(input => ReferenceEquals(input, witness))).ToArray();
        return new
        {
            total = users.Length,
            truncated = users.Length > 128,
            nodes = users.Take(128).Select(Describe).ToArray()
        };
    }
}
