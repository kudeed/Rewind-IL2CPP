using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // When an address merge first loads either a literal slot or a real static field,
    // retain a merge of their loaded values. Each read stays on its original incoming
    // path, after all predecessor effects and before the join's first observable action.
    private bool SpecializeLiteralAddressPhis()
    {
        if (_fn.TryRegions.Count != 0 || _fn.Blocks.Count is < 1 or > 2048 ||
            _fn.Blocks.Any(block => block.Scope != -1) || _result.Casts.Count != 0 ||
            HasTableAddressArithmeticChecks()) return false;
        bool changed = false;
        int budget = 16;
        foreach (Block block in _fn.Blocks)
        foreach (Node phi in block.Phis.ToArray())
        {
            if (budget == 0) return changed;
            if (phi.Dead || phi.Op != Op.Phi || phi.Type != VT.I64 || phi.In.Length is < 2 or > 16 ||
                phi.In.Length != block.Preds.Count || phi.In.Any(input => ReferenceEquals(input, phi)) ||
                block.Preds.Distinct().Count() != block.Preds.Count ||
                !phi.In.Any(input => input.IsConst && IsMetadataSlot(input.UImm)) ||
                block.Preds.Any(pred => ReferenceEquals(pred, block) || pred.Terminator?.Op != Op.Jump ||
                    pred.Succs.Count != 1 || !ReferenceEquals(pred.Succs[0], block))) continue;
            Node[] consumers = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes))
                .Where(node => !node.Dead && node.In.Any(input => ReferenceEquals(input, phi))).Take(2).ToArray();
            if (consumers is not [var load] || load.Op != Op.Load || load.Type != VT.I64 ||
                load.Aux != null || load.In.Length != 1 || !ReferenceEquals(load.In[0], phi) ||
                !ReferenceEquals(load.Block, block) || !OrdinaryTableRead(load)) continue;
            int at = block.Nodes.IndexOf(load);
            if (at < 0 || at > 32) continue;
            bool safePrefix = true;
            foreach (Node node in block.Nodes.Take(at))
            {
                if (node.Dead) continue;
                if (node.Op == Op.Load || !SafeSelectedLoadPart(node) &&
                    node.Op is not (Op.Const or Op.Param or Op.SlotValue)) safePrefix = false;
                if (node.In.Length == 2 &&
                    _result.CheckedArithmetic.Contains((node.Op, node.In[0], node.In[1]))) safePrefix = false;
            }
            if (!safePrefix) continue;
            Node[] reads = new Node[phi.In.Length];
            for (int i = 0; i < reads.Length; i++)
            {
                Block predecessor = block.Preds[i];
                Node read = _fn.NewNode(Op.Load, load.Type, predecessor, phi.In[i]);
                read.Addr = load.Addr;
                read.Imm = load.Imm;
                predecessor.Nodes.Insert(predecessor.Nodes.Count - 1, read);
                reads[i] = read;
            }
            // Keep the original result node so every downstream use, including any loop
            // backedge, still names the value read at this boundary. Only its definition changes.
            block.Nodes.RemoveAt(at);
            load.Op = Op.Phi;
            load.In = reads;
            load.Imm = 0;
            block.Phis.Add(load);
            phi.Dead = true;
            block.Phis.Remove(phi);
            changed = true;
            budget--;
        }
        return changed;
    }
}
