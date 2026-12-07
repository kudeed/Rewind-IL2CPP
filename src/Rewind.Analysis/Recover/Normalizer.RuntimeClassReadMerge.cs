using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A canonicalized metadata load is absent from Nodes. The general merge
    // therefore cannot update that original node's Block, nor should it: the
    // original read and its native/metadata certificate must remain unchanged.
    // This separate placement certificate follows only an exact successful
    // merge. It grants no permission to remove a call, field read or store.
    private static Func<bool>? RuntimeClassReadPlacement(Function fn, Block owner)
    {
        if (!fn.Blocks.Contains(owner) || owner.Start < fn.Address || owner.End > fn.End ||
            owner.Start >= owner.End || ((owner.Start | owner.End) & 3) != 0 || owner.Scope < -1) return null;
        ulong start = owner.Start, end = owner.End, address = fn.Address, functionEnd = fn.End;
        int scope = owner.Scope;
        var regions = new List<(TryRegionInfo Region, int Index, int Outer, ulong Funclet)>();
        var seen = new HashSet<int>();
        for (int current = scope; current >= 0;)
        {
            int index = current >> 1;
            if (!seen.Add(index) || seen.Count > 16 || index >= fn.TryRegions.Count) return null;
            TryRegionInfo region = fn.TryRegions[index];
            if (region.Index != index || region.Outer < -1 || region.Funclet == 0) return null;
            regions.Add((region, index, region.Outer, region.Funclet));
            current = region.Outer;
        }
        return () => fn.Address == address && fn.End == functionEnd && fn.Blocks.Contains(owner) &&
            owner.Start == start && owner.End == end && owner.Scope == scope &&
            regions.All(r => r.Index < fn.TryRegions.Count && ReferenceEquals(fn.TryRegions[r.Index], r.Region) &&
                r.Region.Index == r.Index && r.Region.Outer == r.Outer && r.Region.Funclet == r.Funclet);
    }

    private Action? PrepareRuntimeClassReadMerge(Block destination, Block source, Node jump)
    {
        var affected = _runtimeClassSlotReads.Where(p => p.Value != null &&
            (ReferenceEquals(p.Value.Owner, destination) || ReferenceEquals(p.Value.Owner, source))).ToArray();
        if (affected.Length == 0) return null;
        Function fn = _fn;
        if (!fn.Blocks.Contains(destination) || !fn.Blocks.Contains(source) || source == fn.Entry ||
            source == destination || destination.Scope != source.Scope || destination.End != source.Start ||
            destination.Succs.Count != 1 || destination.Succs[0] != source ||
            source.Preds.Count != 1 || source.Preds[0] != destination || source.Phis.Count != 0 ||
            !ReferenceEquals(destination.Terminator, jump) ||
            jump is not { Dead: false, Op: Op.Jump, Type: VT.None, Aux: null, In.Length: 0 } ||
            source.Terminator == null ||
            destination.Nodes.Take(destination.Nodes.Count - 1).Any(n => n.IsTerminator) ||
            source.Nodes.Take(source.Nodes.Count - 1).Any(n => n.IsTerminator) ||
            destination.Nodes.Any(n => !ReferenceEquals(n.Block, destination)) ||
            source.Nodes.Any(n => !ReferenceEquals(n.Block, source)) ||
            fn.TryGates().Any(g => ReferenceEquals(g.Gate, source) || g.Gate.Succs.Contains(source)) ||
            !InputsMatch(destination) || !InputsMatch(source) || affected.Any(p => !p.Value!.Current())) return null;

        bool InputsMatch(Block target)
        {
            Block[] incoming = fn.Blocks.SelectMany(b => b.Succs.Where(s => s == target).Select(_ => b)).ToArray();
            return incoming.Length == target.Preds.Count && incoming.Distinct().All(b =>
                incoming.Count(p => p == b) == target.Preds.Count(p => p == b));
        }

        Block[] blocks = fn.Blocks.ToArray();
        ulong functionStart = fn.Address, functionEnd = fn.End;
        Block[] predecessors = destination.Preds.ToArray(), successors = source.Succs.ToArray();
        var successorInputs = successors.Distinct().Select(b => (Block: b, Preds: b.Preds.ToArray())).ToArray();
        var regions = fn.TryRegions.Select(r => (Region: r, r.Index, r.Outer, r.Funclet)).ToArray();
        List<Node> destinationNodes = destination.Nodes, sourceNodes = source.Nodes;
        Node[] before = destination.Nodes.ToArray(), after = source.Nodes.ToArray();
        Node[] merged = before.Take(before.Length - 1).Concat(after).ToArray();
        ulong start = destination.Start, sourceStart = source.Start, end = source.End;
        int scope = destination.Scope;
        Func<bool>[] pins = before.Concat(after).Select(n => Pin(n, ReferenceEquals(n, jump) ? n.Block : destination)).ToArray();
        // Require every affected original certificate before changing any of
        // them. In particular, a failed Commit must not publish a partial map.
        return () =>
        {
            if (!ReferenceEquals(_fn, fn) || fn.Address != functionStart || fn.End != functionEnd ||
                !fn.Blocks.SequenceEqual(blocks.Where(b => b != source)) ||
                source.Preds.Count != 0 || source.Succs.Count != 0 ||
                destination.Start != start || destination.End != end || destination.Scope != scope ||
                source.Start != sourceStart || source.End != end || source.Scope != scope ||
                !ReferenceEquals(destination.Nodes, destinationNodes) || !ReferenceEquals(source.Nodes, sourceNodes) ||
                !destination.Nodes.SequenceEqual(merged) || !source.Nodes.SequenceEqual(after) ||
                !destination.Preds.SequenceEqual(predecessors) || !destination.Succs.SequenceEqual(successors) ||
                !fn.TryRegions.SequenceEqual(regions.Select(r => r.Region)) ||
                regions.Any(r => r.Region.Index != r.Index || r.Region.Outer != r.Outer || r.Region.Funclet != r.Funclet) ||
                successorInputs.Any(x => !x.Block.Preds.SequenceEqual(x.Preds.Select(b => b == source ? destination : b))) ||
                fn.Blocks.Any(b => b.Preds.Contains(source) || b.Succs.Contains(source)) ||
                !InputsMatch(destination) || pins.Any(pin => !pin()) ||
                affected.Any(p => !_runtimeClassSlotReads.TryGetValue(p.Key, out var now) ||
                    !ReferenceEquals(now, p.Value) || !p.Value!.OriginalCurrent())) return;
            Func<bool>? placement = RuntimeClassReadPlacement(fn, destination);
            if (placement == null || !placement()) return;
            var replacements = affected.Select(p =>
            {
                RuntimeClassSlotRead original = p.Value!;
                return (p.Key, Evidence: new RuntimeClassSlotRead(original.Value, destination,
                    original.OriginalCurrent, () => original.OriginalCurrent() && placement()));
            }).ToArray();
            if (replacements.Any(p => !p.Evidence.Current())) return;
            foreach (var replacement in replacements) _runtimeClassSlotReads[replacement.Key] = replacement.Evidence;
        };

        static Func<bool> Pin(Node node, Block? owner)
        {
            Op op = node.Op; VT type = node.Type; ulong pc = node.Addr; long imm = node.Imm;
            bool dead = node.Dead; object? aux = node.Aux;
            Node[] inputs = node.In, values = node.In.ToArray();
            return () => node.Op == op && node.Type == type && node.Addr == pc && node.Imm == imm &&
                node.Dead == dead && ReferenceEquals(node.Aux, aux) && ReferenceEquals(node.Block, owner) &&
                ReferenceEquals(node.In, inputs) && node.In.SequenceEqual(values);
        }
    }
}
