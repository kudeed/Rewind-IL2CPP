using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    /// <summary>
    /// A branch can dominate protected calls without its straight-line prefix being
    /// protected. In particular, a producer and its callee-saved result copy before
    /// a null branch must not become part of the try merely because both successors
    /// can throw into its handler. Split only such own-code blocks, after handler
    /// discovery but before region dominators and the lost-register proof.
    /// </summary>
    private bool SplitUnprotectedBranchPrefixes(List<Block> parentBlocks,
        Dictionary<Block, int> handlerOf, Dictionary<Block, A64Block> rawOf,
        Dictionary<ulong, Block> blockAt, Func<ulong, int> regionOfCall)
    {
        var candidates = new List<(Block Prefix, A64Block Raw)>();
        foreach (Block prefix in parentBlocks)
        {
            if (handlerOf.ContainsKey(prefix) || _decided.Contains(prefix) ||
                !rawOf.TryGetValue(prefix, out A64Block? raw) ||
                raw.End != BlockEnd.Branch || raw.Instructions.Count < 2 ||
                prefix.Succs.Count != 2 || raw.Successors.Count != 2 ||
                raw.Instructions[^1].Op is not
                    (A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz) ||
                !raw.Instructions.Take(raw.Instructions.Count - 1).Any(instruction =>
                    instruction.IsCall && !IsUnwindCall(instruction) && regionOfCall(instruction.Address) < 0))
                continue;
            candidates.Add((prefix, raw));
        }
        // A terminator already registered as a separate block contradicts the raw
        // range. Refuse before changing any graph edge or installing a try gate.
        if (candidates.Any(candidate => blockAt.ContainsKey(candidate.Raw.Instructions[^1].Address)) ||
            candidates.Select(candidate => candidate.Raw.Instructions[^1].Address).Distinct().Count() != candidates.Count)
            return Fail("conditional exception entry overlaps an existing block");

        foreach (var (prefix, raw) in candidates)
        {
            A64Instruction branch = raw.Instructions[^1];
            var suffix = new Block { Id = _fn.Blocks.Count, Start = branch.Address,
                End = prefix.End, Scope = prefix.Scope };
            var branchRaw = new A64Block { Start = branch.Address, Instructions = [branch],
                End = raw.End, Successors = [.. raw.Successors] };

            // Move the exact original edges, including duplicate edges and a backedge
            // to the prefix. A continuation keeps its original prefix as its entry.
            suffix.Succs.AddRange(prefix.Succs);
            foreach (Block successor in prefix.Succs.Distinct())
                for (int i = 0; i < successor.Preds.Count; i++)
                    if (ReferenceEquals(successor.Preds[i], prefix)) successor.Preds[i] = suffix;
            prefix.Succs.Clear();
            prefix.Succs.Add(suffix);
            suffix.Preds.Add(prefix);
            prefix.End = branch.Address;
            raw.Instructions.RemoveAt(raw.Instructions.Count - 1);
            raw.End = BlockEnd.FallThrough;
            raw.Successors = [branch.Address];
            _fn.Blocks.Add(suffix);
            parentBlocks.Add(suffix);
            rawOf.Add(suffix, branchRaw);
            blockAt.Add(branch.Address, suffix);

            ObserveExceptionPlan("unprotected-call-branch-prefix-split", () => new {
                prefix = $"0x{prefix.Start:X}", branch = $"0x{branch.Address:X}",
                unprotected_calls = raw.Instructions.Where(instruction => instruction.IsCall &&
                    !IsUnwindCall(instruction) && regionOfCall(instruction.Address) < 0)
                    .Select(instruction => $"0x{instruction.Address:X}").ToArray(),
                original_successors = branchRaw.Successors.Select(address => $"0x{address:X}").ToArray(),
                handler_block = false
            });
        }
        return true;
    }
}
