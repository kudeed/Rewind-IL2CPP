using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // A successful original diamond has completed metadata initialization on
    // both incoming edges of its hot join: either the flag was already set,
    // or the exact original ClassInitSlow returned successfully. A later
    // guard of the very same stable descriptor cannot take its cold edge.
    // This does not equate the later diamond's different user-data outputs.
    internal static Dictionary<Block, Node> DominatingClassInitCompletions(Function fn, int bitflags,
        Func<Node, Node> resolve, Func<Node, bool> originalBranch, Func<Node, bool> originalSlowCall,
        Func<Node, Node?> argument, Func<Node, (ulong Slot, int Field)?> metadataIdentity)
    {
        var result = new Dictionary<Block, Node>();
        if (fn.TryRegions.Count != 0 || fn.Blocks.Count is < 2 or > 4096 || !fn.Blocks.Contains(fn.Entry)) return result;
        var members = fn.Blocks.ToHashSet();
        if (members.Count != fn.Blocks.Count || fn.Blocks.Any(b => b.Scope != -1 ||
            b.Succs.Any(s => !members.Contains(s) || !s.Preds.Contains(b)) ||
            b.Preds.Any(p => !members.Contains(p) || !p.Succs.Contains(b)))) return result;
        var reachable = Reachable(null);
        if (reachable == null) return result;
        var dominance = new Cfg(fn);
        var guards = new List<(Block Head, Block Join, Node Condition, Node Call, (ulong Slot, int Field) Identity)>();
        foreach (Block head in fn.Blocks)
        {
            if (!reachable.Contains(head) || head.Terminator is not { Op: Op.Branch } branch || !originalBranch(branch)) continue;
            Node? condition = ClassInitDiamondProofWithFrame(head, bitflags, resolve, originalSlowCall,
                argument, false, out Node? call, null);
            if (condition == null || call == null || argument(call) is not { } klass ||
                metadataIdentity(resolve(klass)) is not { } identity) continue;
            int hot = condition.Op == Op.CmpNe ? 0 : 1;
            guards.Add((head, head.Succs[hot], condition, call, identity));
        }
        foreach (var seed in guards)
        {
            // Removing the completed join from the original graph must cut
            // every entry path to the later guard. This handles ordinary loop
            // backedges without treating a closed, uninitialized SCC as proof.
            var withoutJoin = Reachable(seed.Join);
            if (withoutJoin == null) continue;
            foreach (var later in guards)
                if (!ReferenceEquals(seed.Head, later.Head) && seed.Identity == later.Identity &&
                    !withoutJoin.Contains(later.Head))
                    result.TryAdd(later.Head, later.Condition);
            // A register can carry bit zero through a lossless low-bit
            // conversion or a merge of the original hot flag and cold reload.
            // Prove each incoming bit, retaining the exact original hot data.
            foreach (Block later in fn.Blocks)
            {
                if (ReferenceEquals(seed.Head, later) || !reachable.Contains(later) || withoutJoin.Contains(later) ||
                    result.ContainsKey(later) || later.Terminator is not { Op: Op.Branch } branch || !originalBranch(branch)) continue;
                if (CompletedClassInitFlagCondition(later, seed.Head, seed.Join, seed.Condition, seed.Call, seed.Identity,
                    bitflags, resolve, metadataIdentity,
                    b => reachable.Contains(b) && !withoutJoin.Contains(b), dominance.Dominates) is { } condition)
                    result.Add(later, condition);
            }
        }
        return result;

        HashSet<Block>? Reachable(Block? forbidden)
        {
            var found = new HashSet<Block>();
            var pending = new Stack<Block>(); pending.Push(fn.Entry);
            while (pending.TryPop(out Block? block))
            {
                if (ReferenceEquals(block, forbidden) || !found.Add(block)) continue;
                if (found.Count > 4096) return null;
                foreach (Block successor in block.Succs) pending.Push(successor);
            }
            return found;
        }
    }

    private Dictionary<Block, Node> KnownDominatingClassInitCompletions()
    {
        var image = program.Model.Image;
        return DominatingClassInitCompletions(_fn, program.Klass.Bitflags, Resolve,
            branch => image.TrySpan(branch.Addr, 4, out _) && TryClassInitBranch(image.U32(branch.Addr), branch.Addr, out _),
            call =>
            {
                if (HelperOf(call) != Rewind.Analysis.Runtime.HelperKind.ClassInitSlow || !image.TrySpan(call.Addr, 4, out _)) return false;
                uint word = image.U32(call.Addr);
                if ((word & 0xfc000000u) != 0x94000000u) return false;
                long relative = ((long)(int)(word << 6) >> 6) * 4;
                return program.Helpers.KindAt(unchecked((ulong)((long)call.Addr + relative))) == Rewind.Analysis.Runtime.HelperKind.ClassInitSlow;
            }, n => IntArg(n, 0), Identity);

        (ulong Slot, int Field)? Identity(Node klass) =>
            StableClassInitMetadataIdentity(klass, Resolve, LeafIdentity);

        (ulong Slot, int Field)? LeafIdentity(Node klass)
        {
            klass = Resolve(klass);
            if (KnownClassForInit(klass) == null) return null;
            if (klass is { Op: Op.SlotValue, Type: VT.I64 }) return (klass.UImm, 0);
            if (klass is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } ||
                Resolve(klass.In[0]) is not { Op: Op.Add, Type: VT.I64, In.Length: 2 } address) return null;
            Node first = Resolve(address.In[0]), second = Resolve(address.In[1]);
            if (first.IsConst) (first, second) = (second, first);
            return first is { Op: Op.SlotValue, Type: VT.I64 } && second.IsConstValue(32) ? (first.UImm, 32) : null;
        }
    }
}
