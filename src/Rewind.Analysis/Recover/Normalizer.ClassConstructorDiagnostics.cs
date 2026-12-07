using System.Text.Json;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // One passive snapshot at the existing Run decision point. The shared
    // exception-plan selector runs before this factory; it owns exception
    // accounting and the journal budget. No proof, metadata resolution, native
    // decoding, graph mutation or pipeline replay is performed here.
    private void ObserveClassConstructorInputs() => A64Lifter.TryObserveExceptionPlan(
        _fn.Address, "post-slot-canonicalization/pre-class-init", ClassConstructorInputSnapshot);

    private object ClassConstructorInputSnapshot()
    {
        const int maxBlocks = 512, maxNodes = 4096, maxEdges = 32768,
            maxInputs = 128, maxUsers = 1024, maxText = 160, maxBytes = 768 * 1024;
        long rootNodes = _fn.Blocks.Sum(block => (long)block.Phis.Count + block.Nodes.Count);
        object Limited(string reason, int nodes = 0, int bytes = 0) => new
        {
            schema = "class-constructor-input-mir-v1", status = "NOT_OBSERVED_LIMIT",
            complete = false, truncated = true, reason, observed_nodes = nodes,
            serialized_bytes = bytes, limits = new { maxBlocks, maxNodes, maxEdges, maxInputs, maxUsers, maxBytes },
            original_block_count = _fn.Blocks.Count, original_root_node_count = rootNodes,
            function_end = $"0x{_fn.End:X}",
        };
        if (_fn.Blocks.Count > maxBlocks || rootNodes > maxNodes || _replace.Count > maxNodes ||
            _slotValues.Count > maxNodes || _fn.Params.Count > maxNodes || _fn.StackParams.Count > maxNodes)
            return Limited("root-count");

        var nodes = new List<Node>();
        var ids = new Dictionary<Node, int>();
        var blocks = new Dictionary<Block, int>();
        var auxIds = new Dictionary<object, int>(ReferenceEqualityComparer.Instance);
        bool capped = false;
        void Add(Node node)
        {
            if (ids.ContainsKey(node)) return;
            if (nodes.Count == maxNodes) { capped = true; return; }
            ids.Add(node, nodes.Count); nodes.Add(node);
        }
        for (int i = 0; i < _fn.Blocks.Count; i++)
        {
            Block block = _fn.Blocks[i];
            if (!blocks.TryAdd(block, i)) return Limited("duplicate-owned-block");
            foreach (Node node in block.Phis.Concat(block.Nodes)) Add(node);
        }
        foreach (Node node in _fn.Params.Values.Concat(_fn.StackParams.Values)) Add(node);
        foreach ((Node from, Node to) in _replace) { Add(from); Add(to); }
        foreach (Node node in _slotValues.Values) Add(node);
        int edges = 0;
        for (int i = 0; i < nodes.Count && !capped; i++)
        {
            Node node = nodes[i];
            if (node.In.Length > maxInputs || edges + node.In.Length > maxEdges) { capped = true; break; }
            edges += node.In.Length;
            foreach (Node input in node.In) Add(input);
        }
        if (capped) return Limited("input-closure", nodes.Count);
        int Id(Node node) => ids[node];
        int? BlockId(Block? block) => block != null && blocks.TryGetValue(block, out int index) ? index : null;
        string? Text(string? value) => value == null || value.Length <= maxText ? value : value[..maxText];
        int? AuxId(object? value)
        {
            if (value == null) return null;
            if (!auxIds.TryGetValue(value, out int id)) auxIds.Add(value, id = auxIds.Count);
            return id;
        }
        var users = nodes.Select(_ => new List<(int Node, int Input)>()).ToArray();
        for (int i = 0; i < nodes.Count; i++)
            for (int input = 0; input < nodes[i].In.Length; input++)
            {
                var list = users[Id(nodes[i].In[input])];
                if (list.Count == maxUsers) return Limited("per-node-users", nodes.Count);
                list.Add((i, input));
            }
        if (_fn.Blocks.Any(block => block.Preds.Count > maxBlocks || block.Succs.Count > maxBlocks) ||
            nodes.Any(node => node.Aux is CallInfo ci && ci.Slots.Count > maxInputs ||
                node.Aux is List<Block> targets && targets.Count > maxNodes) ||
            _fn.TryRegions.Count > maxBlocks) return Limited("edge-or-descriptor-count", nodes.Count);

        object[] nodeRows = nodes.Select((node, index) => (object)new
        {
            id = index, node_id = node.Id, op = node.Op.ToString(), vt = node.Type.ToString(),
            native_pc = $"0x{node.Addr:X}", dead = node.Dead, imm = node.Imm,
            owner_block = BlockId(node.Block), owner_native_id = node.Block?.Id,
            inputs = node.In.Select(Id).ToArray(),
            users = users[index].Select(user => new { node = user.Node, input = user.Input }).ToArray(),
            aux_id = AuxId(node.Aux), aux_type = Text(node.Aux?.GetType().FullName),
            aux_region = node.Aux is int region ? (int?)region : null,
            switch_targets = node.Aux is List<Block> targets ? targets.Select(BlockId).ToArray() : null,
            call = node.Aux is CallInfo call ? new
            {
                target = $"0x{call.Target:X}", indirect = call.Indirect, intrinsic = Text(call.Intrinsic),
                no_return = call.NoReturn,
                helper_kind = program.Helpers.KindAt(call.Target).ToString(),
                slots = call.Slots.Select(slot => new { kind = slot.Kind.ToString(), slot.Index }).ToArray(),
                speculative_stack_input_count = call.SpeculativeStackInputs?.Count,
            } : null,
        }).ToArray();
        int foreignEdges = _fn.Blocks.Sum(block => block.Preds.Concat(block.Succs).Count(other => !blocks.ContainsKey(other)));
        int foreignOwners = nodes.Count(node => node.Block != null && !blocks.ContainsKey(node.Block));
        int foreignSwitchTargets = nodes.Where(node => node.Aux is List<Block>)
            .Sum(node => ((List<Block>)node.Aux!).Count(target => !blocks.ContainsKey(target)));
        object result = new
        {
            schema = "class-constructor-input-mir-v1", status = "OBSERVED",
            complete = foreignEdges == 0 && foreignOwners == 0 && foreignSwitchTargets == 0, truncated = false,
            foreign_edge_endpoints = foreignEdges, foreign_node_owners = foreignOwners,
            foreign_switch_targets = foreignSwitchTargets,
            interpretation = "MIR identity/input/user graph only; not a semantic or native-equivalence proof",
            aux_semantics = "type-and-identity-only; no certificate Current invoked",
            metadata_resolution = "not-invoked; only existing canonical slots and Defaults entries",
            function_end = $"0x{_fn.End:X}", entry_block = _fn.Blocks.Count == 0 ? (int?)null : 0,
            limits = new { maxBlocks, maxNodes, maxEdges, maxInputs, maxUsers, maxBytes },
            counts = new { blocks = _fn.Blocks.Count, nodes = nodes.Count, input_edges = edges,
                replacements = _replace.Count, canonical_slots = _slotValues.Count },
            blocks = _fn.Blocks.Select((block, index) => new
            {
                id = index, native_id = block.Id, scope = block.Scope,
                start = $"0x{block.Start:X}", end = $"0x{block.End:X}",
                predecessors = block.Preds.Select(BlockId).ToArray(), successors = block.Succs.Select(BlockId).ToArray(),
                phi_ids = block.Phis.Select(Id).ToArray(), node_ids = block.Nodes.Select(Id).ToArray(),
            }).ToArray(),
            nodes = nodeRows,
            parameters = _fn.Params.Select(pair => new { variable = pair.Key, node = Id(pair.Value) }).ToArray(),
            stack_parameters = _fn.StackParams.Select(pair => new { offset = pair.Key, node = Id(pair.Value) }).ToArray(),
            replacements = _replace.Select(pair => new { from = Id(pair.Key), to = Id(pair.Value) }).ToArray(),
            canonical_slots = _slotValues.Select(pair => new
            {
                slot = $"0x{pair.Key:X}", node = Id(pair.Value),
                default_type_index = program.Defaults.Slots.TryGetValue(pair.Key, out var type) ? (int?)type.Index : null,
            }).ToArray(),
            try_regions = _fn.TryRegions.Select((region, index) => new
            {
                owned_position = index, declared_index = region.Index, outer = region.Outer,
                funclet = $"0x{region.Funclet:X}",
            }).ToArray(),
        };
        int bytes = JsonSerializer.SerializeToUtf8Bytes(result).Length;
        return bytes <= maxBytes ? result : Limited("serialized-byte-budget", nodes.Count, bytes);
    }
}
