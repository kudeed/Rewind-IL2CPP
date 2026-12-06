using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    // One original null store reaches the marker directly. A second original
    // store is followed by a branch whose two arms both reach that same marker.
    // The third predecessor is another path from the SAME store, not another
    // store value. Discovery does not authorize elision or ignore any effect.
    internal sealed record PathTopology(Function Function, Block Join, Block Null, Block Source,
        Block FirstArm, Block SecondArm, Node NullStore, Node SourceStore, Node Marker, Func<bool> Current);

    internal static PathTopology? CapturePathTopology(Function function, Node store)
    {
        if (store is not { Op: Op.Store, Dead: false, In.Length: 2, Block: { } native } ||
            !function.Blocks.Contains(native) || !native.Nodes.Contains(store) ||
            function.Blocks.Count == 0 || function.Blocks.Distinct().Count() != function.Blocks.Count)
            return null;
        Block? join = null;
        if (native.Succs.Count == 1) join = native.Succs[0];
        else if (native.Succs.Count == 2 && native.Succs.Distinct().Count() == 2 &&
                 native.Succs.All(arm => arm.Succs.Count == 1) &&
                 ReferenceEquals(native.Succs[0].Succs[0], native.Succs[1].Succs[0]))
            join = native.Succs[0].Succs[0];
        if (join == null || ReferenceEquals(join, function.Entry) || join.Preds.Count != 3 ||
            join.Preds.Distinct().Count() != 3 || !ExactPathEdges(function, join) ||
            join.Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect) is not
                { Op: Op.Call or Op.TailCall, Dead: false, Aux: CallInfo { Indirect: false } } marker)
            return null;
        Block[] incoming = join.Preds.ToArray();
        if (incoming.Any(block => block.Succs.Count != 1 || !ReferenceEquals(block.Succs[0], join) ||
                block.Terminator is not { Op: Op.Jump, Dead: false, Aux: null, Type: VT.None, In.Length: 0 }))
            return null;
        Block[] direct = incoming.Where(block => block.Nodes.Any(n => !n.Dead && n.Op == Op.Store)).ToArray();
        if (direct.Length != 1) return null;
        Block nullBlock = direct[0];
        Node? nullStore = nullBlock.Nodes.LastOrDefault(n => !n.Dead && n.Op == Op.Store);
        if (nullStore is not { Aux: null, In.Length: 2 } ||
            nullStore.In[1] is not { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, UImm: 0 })
            return null;
        Block[] arms = incoming.Where(block => !ReferenceEquals(block, nullBlock)).ToArray();
        if (arms.Any(block => block.Preds.Count != 1) ||
            !ReferenceEquals(arms[0].Preds[0], arms[1].Preds[0]))
            return null;
        Block source = arms[0].Preds[0];
        if (source.Succs.Count != 2 || source.Succs.Distinct().Count() != 2 ||
            !source.Succs.All(arms.Contains) ||
            source.Terminator is not { Op: Op.Branch, Dead: false, Aux: null, Type: VT.None, In.Length: 1 })
            return null;
        Node? sourceStore = source.Nodes.LastOrDefault(n => !n.Dead && n.Op == Op.Store);
        if (sourceStore is not { Aux: null, In.Length: 2 } ||
            sourceStore.In[1] is not { Op: Op.Phi, Dead: false, Type: VT.I64, In.Length: 2 } ||
            !ReferenceEquals(sourceStore.In[1].Block, source) ||
            !(ReferenceEquals(store, nullStore) || ReferenceEquals(store, sourceStore)))
            return null;
        Block[] region = [join, nullBlock, source, arms[0], arms[1]];
        if (region.Distinct().Count() != 5 || region.Any(block =>
                !function.Blocks.Contains(block) || block.Scope != join.Scope ||
                block.Nodes.Count > 128 || block.Phis.Count > 8 || !ExactPathEdges(function, block)))
            return null;
        Func<bool>? scope = CapturePhiScope(function, region);
        if (scope == null) return null;
        Block entry = function.Entry;
        bool Current() => scope() && ReferenceEquals(function.Entry, entry) &&
            region.All(block => ExactPathEdges(function, block));
        return Current() ? new(function, join, nullBlock, source, arms[0], arms[1],
            nullStore, sourceStore, marker, Current) : null;
    }

    // Compare edge occurrences, not just predecessor membership. An extra edge
    // on another block cannot hide behind Succs.Contains or an unchanged count.
    private static bool ExactPathEdges(Function function, Block block)
    {
        if (block.Preds.Distinct().Count() != block.Preds.Count ||
            block.Succs.Distinct().Count() != block.Succs.Count ||
            block.Preds.Any(p => !function.Blocks.Contains(p)) ||
            block.Succs.Any(s => !function.Blocks.Contains(s))) return false;
        Block[] actual = function.Blocks.SelectMany(from =>
            from.Succs.Where(to => ReferenceEquals(to, block)).Select(_ => from)).ToArray();
        return actual.Length == block.Preds.Count &&
            block.Preds.All(from => actual.Count(p => ReferenceEquals(p, from)) == 1) &&
            block.Succs.All(to => to.Preds.Count(from => ReferenceEquals(from, block)) == 1);
    }
}
