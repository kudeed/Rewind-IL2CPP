using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// Value/reference capture only. No graph is visited until the already selected
// observer serializes this value. An arm records its first actual failed predicate;
// failures in different phi arms are alternatives, never a unique root-cause claim.
internal struct RetainedInterfaceSearchObservation
{
    internal struct Attempt
    {
        internal int Arm;
        internal string? Clause;
        internal Node? Witness, Other, Entry, ArmValue, Lookup, Receiver, Interface,
            SlotNode, DispatchReceiver, Pointer, Klass, Offset, Cursor, Key,
            Remaining, Count, Step, CountLoad, Table;
        internal Block? Join, Slow, Fast, Header, Check, Latch, Preheader, Start, FailureBlock;
        internal Block[]? Region;
        internal HelperKind? LookupKind;
        internal bool? DirectCountGuard, SplitCountGuard, SplitLatch;
        internal ExceptionScalarState.RetainedCaptureObservation Capture;
    }

    internal Attempt Root, First, Second;
    internal Node? Dispatch;
    internal int? InterfaceOffsets, InterfaceOffsetsCount, VTable, VTableEntrySize;

    internal void Save(Attempt attempt)
    {
        if (attempt.Arm < 0) Root = attempt;
        else if (attempt.Arm == 0) First = attempt;
        else Second = attempt;
    }

    internal readonly string CompactGate => Root.Clause is { } root
        ? "search/root:" + root
        : "search/a0:" + (First.Clause ?? "not-attempted") +
            "|a1:" + (Second.Clause ?? "not-attempted");

    private readonly Attempt[] Attempts()
    {
        if (Root.Clause != null) return [Root];
        // Find's normal refusal saves both attempts. A successful arm returns a
        // Match and never reaches this observer. Do not invent an unexecuted arm.
        if (First.Clause == null || Second.Clause == null)
            throw new InvalidOperationException("Incomplete retained search refusal observation.");
        return [First, Second];
    }

    // Version 1 tuple: [1, [[arm, predicate, witnessId, witnessOp, witnessPc,
    // isExactOwnedCapture, captureClause, factId, factOp, factPc], ...]].
    // No graph walk, inputs, users, metadata text, or proof callback.
    internal readonly object CompactCore() => new object[] { 1, Attempts().Select(a => new object?[] {
        a.Arm, a.Clause, a.Witness?.Id, a.Witness?.Op.ToString(), a.Witness?.Addr,
        a.Capture.IsCapture, a.Capture.Clause, a.Capture.Fact?.Id,
        a.Capture.Fact?.Op.ToString(), a.Capture.Fact?.Addr
    }).ToArray() };

    internal static object? NodeFact(Node? node) => node == null ? null : new {
        node.Id, op = node.Op.ToString(), pc = $"0x{node.Addr:X}", type = node.Type.ToString(),
        node.Dead, block = node.Block?.Id, scope = node.Block?.Scope
    };

    private static object? LookupInfo(Node? node) => node?.Aux is not CallInfo info ? null : new {
        target = $"0x{info.Target:X}", info.Indirect, info.NoReturn,
        slot_count = info.Slots.Count, input_count = node.In.Length,
        slots = info.Slots.Take(3).Select(s => new { kind = s.Kind.ToString(), s.Index }).ToArray(),
        inputs = node.In.Take(3).Select(n => n.Id).ToArray(),
        truncated = info.Slots.Count > 3 || node.In.Length > 3
    };

    internal readonly object Describe() => new {
        schema = "rewind.retained-interface-search-refusal.v2",
        interpretation = "first failure per actual phi-arm attempt; capture facts are from its original single guard call; no whole-graph snapshot",
        attempts = Attempts().Select(a => new {
            arm = a.Arm, first_failed_predicate = a.Clause,
            witness = a.Witness?.Id, witness_node = NodeFact(a.Witness), failure_block = a.FailureBlock?.Id,
            lookup = a.Lookup?.Id, lookup_kind_observed = a.LookupKind?.ToString(), lookup_call_info = LookupInfo(a.Lookup),
            receiver = a.Receiver?.Id, dispatch_receiver = a.DispatchReceiver?.Id,
            capture = new {
                is_exact_owned_capture = a.Capture.IsCapture, rejection_stage = a.Capture.Clause,
                fact = NodeFact(a.Capture.Fact), compared_with = NodeFact(a.Capture.ComparedWith)
            }
        }).ToArray(),
        limits = new { max_attempts = 2, max_lookup_slots = 3, recursive_graph_nodes = 0 },
        extra_Find = 0, extra_guard_calls = 0, extra_Eval = 0, extra_Recover = 0
    };
}
