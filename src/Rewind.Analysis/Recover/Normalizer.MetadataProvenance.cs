using Rewind.Analysis.Ir;
using Rewind.Metadata;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private int MethodRgctxOffset => (program.Model.Version >= MetaVersion.V29_0 ? 7 : 6) * program.Model.Image.PointerSize;

    private bool MethodRgctxRead(Node load, out Node method)
    {
        method = null!;
        load = Resolve(load);
        if (load is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } ||
            Resolve(load.In[0]) is not { Op: Op.Add, In.Length: 2 } address ||
            !InvariantInteger(address.In[1], out ulong offset) || offset != (ulong)MethodRgctxOffset) return false;
        method = Resolve(address.In[0]);
        return true;
    }

    private bool TypeCheckOffset(Node address, long offset, out Node owner)
    {
        address = Resolve(address);
        owner = null!;
        if (address is not { Op: Op.Add, In.Length: 2 }) return false;
        for (int side = 0; side < 2; side++)
            if (Resolve(address.In[side]) is { IsConst: true } constant && IrBuilder.SImm(constant) == offset)
            {
                owner = Resolve(address.In[1 - side]);
                return true;
            }
        return false;
    }

    private static bool EveryReadinessNodeGrounded(HashSet<Node> seen, HashSet<Node> grounded,
        Dictionary<Node, List<Node>> users)
    {
        var pending = new Queue<Node>(grounded);
        while (pending.TryDequeue(out Node? node))
            if (users.TryGetValue(node, out List<Node>? uses))
                foreach (Node user in uses)
                    if (grounded.Add(user)) pending.Enqueue(user);
        return grounded.Count == seen.Count;
    }

    private bool ValidMetadataPhi(Node node)
    {
        if (node.Dead || node.Type != VT.I64 || node.Block is not { } block ||
            !_fn.Blocks.Contains(block) || !block.Phis.Contains(node) || node.In.Length == 0 ||
            node.In.Length != block.Preds.Count || block.Preds.Distinct().Count() != block.Preds.Count) return false;
        var cfg = new Cfg(_fn);
        if (!cfg.IsReachable(block)) return false;
        for (int i = 0; i < node.In.Length; i++)
        {
            Block predecessor = block.Preds[i];
            Node source = Resolve(node.In[i]);
            if (!_fn.Blocks.Contains(predecessor) || !cfg.IsReachable(predecessor) || !predecessor.Succs.Contains(block) ||
                source.Dead || source.Type != VT.I64) return false;
            if (source.Op == Op.SlotValue && source.In.Length == 0) continue;
            if (source.Op == Op.Param && (_fn.Params.Values.Contains(source) || _fn.StackParams.Values.Contains(source))) continue;
            if (source.Block is not { } definition || !cfg.Dominates(definition, predecessor) ||
                !(source.Op == Op.Phi ? definition.Phis : definition.Nodes).Contains(source)) return false;
        }
        return true;
    }
}
