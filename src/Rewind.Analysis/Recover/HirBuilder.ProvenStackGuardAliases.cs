using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Preserve the existing native TLS-guard rule across an exact compiler spill.
    // The spill certificate proves one complete store, original dominance, closed
    // address uses and disjoint writes/calls. No unknown load becomes TPIDR.
    internal int FoldProvenStackGuardAliases()
    {
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64))
            return 0;
        Node? ThreadPointer(Node value, HashSet<Node> visiting)
        {
            if (value is { Op: Op.Param, Type: VT.I64, Imm: A64Lifter.VarTpidr }) return value;
            if (value.Type != VT.I64 || visiting.Count >= 64 || !visiting.Add(value)) return null;
            try
            {
                if (value.Op == Op.Load && value.In.Length == 1 &&
                    (_fn.TryRegions.Count == 0 ? PackedIndexSpillValue(value) : EntryThreadPointerSpill(value)) is { } stored)
                    return ThreadPointer(stored, visiting);
                if (value.Op != Op.Phi || value.Block == null ||
                    value.In.Length != value.Block.Preds.Count || value.In.Length == 0) return null;
                Node? common = null;
                foreach (Node input in value.In)
                {
                    // A plain loop carry changes no bits. Every external way is
                    // still checked, and a cycle without a concrete seed fails.
                    if (ReferenceEquals(input, value)) continue;
                    Node? parameter = ThreadPointer(input, visiting);
                    if (parameter == null || common != null && !ReferenceEquals(common, parameter)) return null;
                    common = parameter;
                }
                return common;
            }
            finally { visiting.Remove(value); }
        }

        var replacements = new Dictionary<Node, Node>();
        foreach (Block block in _fn.Blocks)
        foreach (Node load in block.Nodes)
        {
            if (load.Dead || load is not { Op: Op.Load, Type: VT.I64, In.Length: 1 } ||
                load.In[0] is not { Op: Op.Add, In.Length: 2 } address ||
                !address.In[1].IsConstValue(0x28) ||
                address.In[0] is { Op: Op.Param, Imm: A64Lifter.VarTpidr } ||
                ThreadPointer(address.In[0], []) is not { } parameter) continue;
            replacements[address] = parameter;
        }
        if (replacements.Count == 0) return 0;
        foreach (var (address, parameter) in replacements) address.In[0] = parameter;
        // This is the original rule and original sentinel; normal CFG cleanup
        // decides whether a guard branch became dead. No failure edge is erased here.
        return A64Lifter.FoldResolvedStackGuardReads(_fn);
    }
}
