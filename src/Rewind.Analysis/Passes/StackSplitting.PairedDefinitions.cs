using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Passes;

public static partial class StackSplitting
{
    private sealed record PairedDefinition(Access Low, Access High);

    // An original ARM64 pair store gives both physical words one location. This
    // is a co-location constraint, not evidence of a managed type or call ABI:
    // joining definitions can only keep more dependencies together. The caller
    // still selects the contradictory objects and all escape/EH checks remain.
    // Collect afresh for each Run; no node, metadata or layout witness is cached.
    private static List<PairedDefinition> PairedDefinitions(Function fn, List<Access> all)
    {
        var pairs = new List<PairedDefinition>();
        if (!ReferenceEquals(fn.Regs, RegisterModel.Arm64)) return pairs;
        var stores = all.Where(a => a.User.Op == Op.Store && a.Input == 0 && a.Defines && !a.Uses)
            .ToDictionary(a => a.User);
        foreach (Block block in fn.Blocks)
        {
            var positions = new Dictionary<Node, int>();
            for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
            for (int i = 0; i < block.Nodes.Count; i++)
            {
                Node first = block.Nodes[i];
                if (first is not { Op: Op.Store, Dead: false, In.Length: 2, Addr: > 0 } ||
                    !ReferenceEquals(first.Block, block) || !stores.TryGetValue(first, out Access? lowAccess) ||
                    lowAccess.Start >= 0 || lowAccess.Start + 16 > 0 || lowAccess.End != lowAccess.Start + 8 ||
                    first.In[1] is not { Op: Op.Proj, Type: VT.I64, Dead: false, In.Length: 1 } low ||
                    low.Imm != CallResult.IntReturn || !ReferenceEquals(low.Block, block) ||
                    low.In[0] is not { Op: Op.Call, Type: VT.None, Dead: false, Addr: > 0,
                        Aux: CallInfo { NoReturn: false, Intrinsic: null } } call ||
                    !ReferenceEquals(call.Block, block) || !positions.TryGetValue(call, out int callAt) ||
                    !positions.TryGetValue(low, out int lowAt) || callAt >= lowAt || lowAt >= i) continue;

                // Both stores must be consecutive effects of that native PC.
                // Do not step across a read, a call, a branch or another store.
                int next = i + 1, limit = Math.Min(block.Nodes.Count, i + 65);
                for (; next < limit; next++)
                {
                    Node n = block.Nodes[next];
                    if (!n.Dead && (n.IsEffect || n.IsTerminator || n.Op == Op.Load)) break;
                }
                if (next == limit) continue;
                Node second = block.Nodes[next];
                if (second is not { Op: Op.Store, Dead: false, In.Length: 2 } ||
                    !ReferenceEquals(second.Block, block) || second.Addr != first.Addr ||
                    !stores.TryGetValue(second, out Access? highAccess) ||
                    highAccess.Start != lowAccess.End || highAccess.End != lowAccess.Start + 16 ||
                    second.In[1] is not { Op: Op.Proj, Type: VT.I64, Dead: false, In.Length: 1 } high ||
                    high.Imm != CallResult.IntReturn2 || !ReferenceEquals(high.Block, block) ||
                    !ReferenceEquals(high.In[0], call) || !positions.TryGetValue(high, out int highAt) ||
                    callAt >= highAt || highAt >= next) continue;
                pairs.Add(new(lowAccess, highAccess));
            }
        }
        return pairs;
    }
}
