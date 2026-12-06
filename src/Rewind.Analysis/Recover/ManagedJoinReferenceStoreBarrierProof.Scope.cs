using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    // A source Phi does not move its definitions, their effects, or the retained
    // store. It may therefore stay inside one existing exception scope. Freeze the
    // region objects and graph relationships; a later region/SSA change must not
    // turn an earlier observation into evidence for a different protected path.
    internal static Func<bool>? CapturePhiScope(Function function, params Block[] participants)
    {
        if (participants.Length == 0 || function.Blocks.Count == 0 ||
            function.Blocks.Distinct().Count() != function.Blocks.Count)
            return null;
        int scope = participants[0].Scope;
        if (!ValidScope(function, scope) || participants.Any(block =>
                !function.Blocks.Contains(block) || block.Scope != scope))
            return null;
        var regions = function.TryRegions.Select(region =>
            (Region: region, region.Index, region.Outer, region.Funclet)).ToArray();
        if (regions.Select((saved, index) => saved.Index == index &&
                ValidScope(function, 2 * index) && ValidScope(function, 2 * index + 1)).Any(valid => !valid))
            return null;
        var graph = function.Blocks.Select(block => (Block: block, block.Scope, block.Start, block.End,
            Preds: block.Preds.ToArray(), Succs: block.Succs.ToArray())).ToArray();
        var blocks = participants.Distinct().Select(block =>
            (Block: block, Nodes: block.Nodes.ToArray(), Phis: block.Phis.ToArray())).ToArray();
        var nodes = blocks.SelectMany(block => block.Nodes.Concat(block.Phis)).Distinct().Select(node =>
            (Node: node, node.Op, node.Type, node.Imm, node.Aux, node.Block, node.Addr, node.Dead,
                Inputs: node.In.ToArray())).ToArray();
        var calls = nodes.Select(saved => saved.Aux).OfType<CallInfo>().Distinct().Select(call =>
            (Call: call, call.Target, call.Indirect, call.Intrinsic, call.NoReturn,
                Slots: call.Slots.ToArray())).ToArray();
        ulong address = function.Address, end = function.End;
        bool Current() => function.Address == address && function.End == end &&
            function.TryRegions.SequenceEqual(regions.Select(saved => saved.Region)) &&
            regions.All(saved => saved.Region.Index == saved.Index && saved.Region.Outer == saved.Outer &&
                saved.Region.Funclet == saved.Funclet) &&
            function.Blocks.SequenceEqual(graph.Select(saved => saved.Block)) &&
            graph.All(saved => saved.Block.Scope == saved.Scope && saved.Block.Start == saved.Start &&
                saved.Block.End == saved.End && saved.Block.Preds.SequenceEqual(saved.Preds) &&
                saved.Block.Succs.SequenceEqual(saved.Succs)) &&
            participants.All(block => block.Scope == scope) && ValidScope(function, scope) &&
            blocks.All(saved => saved.Block.Nodes.SequenceEqual(saved.Nodes) && saved.Block.Phis.SequenceEqual(saved.Phis)) &&
            nodes.All(saved => saved.Node.Op == saved.Op && saved.Node.Type == saved.Type &&
                saved.Node.Imm == saved.Imm && ReferenceEquals(saved.Node.Aux, saved.Aux) &&
                ReferenceEquals(saved.Node.Block, saved.Block) && saved.Node.Addr == saved.Addr &&
                saved.Node.Dead == saved.Dead && saved.Node.In.SequenceEqual(saved.Inputs)) &&
            calls.All(saved => saved.Call.Target == saved.Target && saved.Call.Indirect == saved.Indirect &&
                saved.Call.Intrinsic == saved.Intrinsic && saved.Call.NoReturn == saved.NoReturn &&
                saved.Call.Slots.SequenceEqual(saved.Slots));
        return Current() ? Current : null;
    }
}
