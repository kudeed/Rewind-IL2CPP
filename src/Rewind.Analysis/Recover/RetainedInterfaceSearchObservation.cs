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

    internal readonly object Describe()
    {
        const int maxNodes = 64, maxDepth = 6, maxInputs = 8, maxBlocks = 12, maxEdges = 4, maxSlots = 16;
        Attempt[] attempts = Root.Clause != null ? [Root] :
            new[] { First, Second }.Where(a => a.Clause != null).ToArray();
        var pending = new Queue<(Node Node, int Depth)>();
        var seen = new HashSet<Node>(ReferenceEqualityComparer.Instance);
        var blocks = new HashSet<Block>(ReferenceEqualityComparer.Instance);
        var nodes = new List<object>();
        bool nodeLimit = false, depthLimit = false, inputLimit = false, blockLimit = false, edgeLimit = false, slotLimit = false;
        static int? Id(Node? n) => n?.Id;
        static string Hex(ulong pc) => $"0x{pc:X}";
        void Enqueue(Node? node, int depth = 0)
        {
            if (node != null && !seen.Contains(node)) pending.Enqueue((node, depth));
        }
        void AddBlock(Block? block)
        {
            if (block == null || blocks.Contains(block)) return;
            if (blocks.Count == maxBlocks) { blockLimit = true; return; }
            blocks.Add(block); Enqueue(block.Terminator);
        }
        object? Call(Node? node)
        {
            if (node?.Aux is not CallInfo info) return null;
            slotLimit |= info.Slots.Count > maxSlots || node.In.Length > maxSlots;
            return new {
                target = Hex(info.Target), info.Indirect, info.NoReturn, info.Intrinsic,
                slot_count = info.Slots.Count, input_count = node.In.Length,
                slots = info.Slots.Take(maxSlots).Select(s => new { kind = s.Kind.ToString(), s.Index }).ToArray(),
                inputs = node.In.Take(maxSlots).Select(n => n.Id).ToArray(),
                truncated = info.Slots.Count > maxSlots || node.In.Length > maxSlots
            };
        }
        object DescribeAttempt(Attempt a)
        {
            Node?[] roots = [a.Witness, a.Other, a.Entry, a.ArmValue, a.Lookup,
                a.Receiver, a.Interface, a.SlotNode, a.DispatchReceiver, a.Pointer,
                a.Klass, a.Offset, a.Cursor, a.Key, a.Remaining, a.Count, a.Step, a.CountLoad, a.Table];
            foreach (Node? node in roots) Enqueue(node);
            foreach (Block? block in new[] { a.FailureBlock, a.Join, a.Slow, a.Fast, a.Header, a.Check, a.Latch, a.Preheader, a.Start }) AddBlock(block);
            if (a.Region != null) foreach (Block block in a.Region) AddBlock(block);
            return new {
                arm = a.Arm, first_failed_predicate = a.Clause,
                witness = Id(a.Witness), compared_with = Id(a.Other),
                failure_block = a.FailureBlock?.Id,
                entry = Id(a.Entry), entry_arm_value = Id(a.ArmValue),
                lookup = Id(a.Lookup), lookup_kind_observed = a.LookupKind?.ToString(),
                lookup_call_info = Call(a.Lookup), receiver = Id(a.Receiver),
                interface_node = Id(a.Interface), slot_node = Id(a.SlotNode),
                dispatch_receiver = Id(a.DispatchReceiver), pointer = Id(a.Pointer),
                klass = Id(a.Klass), offset = Id(a.Offset), cursor = Id(a.Cursor), key = Id(a.Key),
                remaining = Id(a.Remaining), count = Id(a.Count), step = Id(a.Step),
                count_load = Id(a.CountLoad), table = Id(a.Table),
                join = a.Join?.Id, slow = a.Slow?.Id, fast = a.Fast?.Id,
                header = a.Header?.Id, check = a.Check?.Id, latch = a.Latch?.Id,
                preheader = a.Preheader?.Id, start = a.Start?.Id,
                direct_count_guard_observed = a.DirectCountGuard,
                split_count_guard_observed = a.SplitCountGuard,
                split_latch_selected = a.SplitLatch
            };
        }
        object[] descriptions = attempts.Select(DescribeAttempt).ToArray();
        while (pending.Count != 0)
        {
            var (node, depth) = pending.Dequeue();
            if (seen.Contains(node)) continue;
            if (seen.Count == maxNodes) { nodeLimit = true; break; }
            seen.Add(node); AddBlock(node.Block);
            bool inputsTruncated = node.In.Length > maxInputs;
            inputLimit |= inputsTruncated;
            nodes.Add(new {
                node.Id, op = node.Op.ToString(), type = node.Type.ToString(), node.Dead,
                pc = Hex(node.Addr), immediate = node.Imm, auxiliary_kind = node.Aux?.GetType().Name,
                block = node.Block?.Id, scope = node.Block?.Scope,
                position_in_nodes = node.Block?.Nodes.IndexOf(node),
                position_in_phis = node.Block?.Phis.IndexOf(node),
                input_count = node.In.Length, inputs = node.In.Take(maxInputs).Select(n => n.Id).ToArray(),
                inputs_truncated = inputsTruncated
            });
            if (depth == maxDepth)
            {
                depthLimit |= node.In.Any(n => !seen.Contains(n));
                continue;
            }
            foreach (Node input in node.In.Take(maxInputs)) Enqueue(input, depth + 1);
        }
        object[] cfg = blocks.OrderBy(b => b.Id).Select(b => {
            bool limited = b.Preds.Count > maxEdges || b.Succs.Count > maxEdges;
            edgeLimit |= limited;
            return (object)new {
                b.Id, b.Scope, node_count = b.Nodes.Count, phi_count = b.Phis.Count,
                predecessor_count = b.Preds.Count, successor_count = b.Succs.Count,
                predecessors = b.Preds.Take(maxEdges).Select(p => p.Id).ToArray(),
                successors = b.Succs.Take(maxEdges).Select(p => p.Id).ToArray(),
                terminator = b.Terminator?.Id, edges_truncated = limited
            };
        }).ToArray();
        return new {
            schema = "rewind.retained-interface-search-refusal.v1",
            interpretation = "first failed predicate in each actual entry-arm attempt; alternatives are not a unique root cause; null facts were not reached",
            dispatch_call_info = Call(Dispatch),
            layout = new { InterfaceOffsets, InterfaceOffsetsCount, VTable, VTableEntrySize },
            attempts = descriptions, nodes, blocks = cfg,
            limits = new { maxNodes, maxDepth, maxInputs, maxBlocks, maxEdges, maxSlots },
            truncated = nodeLimit || depthLimit || inputLimit || blockLimit || edgeLimit || slotLimit,
            limits_reached = new { nodeLimit, depthLimit, inputLimit, blockLimit, edgeLimit, slotLimit },
            extra_Find = 0, extra_guard_calls = 0, extra_Eval = 0, extra_Recover = 0
        };
    }
}
