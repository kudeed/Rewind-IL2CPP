using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    /// <summary>
    /// A straight-line prefix before the first native call cannot enter an Itanium landing pad. Keep that
    /// prefix before the synthetic try gate, in its original execution order, so callee-saved values it
    /// establishes are ordinary SSA inputs of both the protected body and its handler. In particular, do
    /// not replace an earlier field read by a fresh read after an exception.
    /// </summary>
    private void KeepTryEntryPrefix(int region, Block entry, List<Block> outside, HashSet<Block> body,
        ISet<int> padLost, Dictionary<Block, A64Block> rawOf)
    {
        if (ReferenceEquals(entry, _fn.Entry) || outside.Count == 0 || entry.Preds.Count == 0 ||
            entry.Preds.Any(pred => !outside.Contains(pred)) ||
            _fn.TryRegions.Any(other => other.Funclet == entry.Start) ||
            !rawOf.TryGetValue(entry, out A64Block? raw) || raw.Instructions.Count < 2 ||
            body.Any(block => !rawOf.ContainsKey(block))) return;

        int count = 0;
        // Retain a real instruction in the protected entry. Branches and calls are never moved across
        // the gate; unsupported instructions do not borrow a no-native-exception proof from this list.
        while (count < raw.Instructions.Count - 1 && count < 64)
        {
            A64Instruction instruction = raw.Instructions[count];
            if (instruction.Address != (count == 0 ? entry.Start : raw.Instructions[count - 1].NextAddress) ||
                instruction.IsCall || instruction.Op is A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz ||
                !PadReadsWrites(instruction, out _, out _) || (instruction.Address & 3) != 0 ||
                instruction.Address < _fn.Address || instruction.NextAddress > _fn.End ||
                !_image.IsMapped(instruction.Address, 4) || _image.U32(instruction.Address) != instruction.Word) break;
            count++;
        }
        if (count == 0) return;
        // Only a value established here and not written again in this region benefits. An alternate
        // landing pad's unexplained setup still cannot be reconstructed by moving the entry boundary.
        bool preserves = false;
        for (byte register = 19; register <= 29 && !preserves; register++)
        {
            if (padLost.Contains(register) || !raw.Instructions.Take(count).Any(i => A64Cfg.Writes(i, register))) continue;
            bool later = body.Any(block => (ReferenceEquals(block, entry) ? rawOf[block].Instructions.Skip(count) :
                rawOf[block].Instructions).Any(i => A64Cfg.Writes(i, register)));
            preserves = !later;
        }
        if (!preserves) return;

        ulong start = entry.Start, split = raw.Instructions[count].Address;
        if (split <= start || raw.Instructions[count - 1].NextAddress != split) return;
        var prefix = new Block { Id = _fn.Blocks.Count, Start = start, End = split, Scope = _fn.TryRegions[region].Outer };
        var prefixRaw = new A64Block
        {
            Start = start, Instructions = raw.Instructions.Take(count).ToList(),
            End = BlockEnd.FallThrough, Successors = [split],
        };
        foreach (Block predecessor in outside)
            for (int i = 0; i < predecessor.Succs.Count; i++)
                if (ReferenceEquals(predecessor.Succs[i], entry))
                {
                    predecessor.Succs[i] = prefix;
                    prefix.Preds.Add(predecessor);
                }
        prefix.Succs.Add(entry);
        entry.Preds.Clear();
        entry.Preds.Add(prefix);
        outside.Clear();
        outside.Add(prefix);
        raw.Instructions.RemoveRange(0, count);
        raw.Start = entry.Start = split;
        rawOf[prefix] = prefixRaw;
        _fn.Blocks.Add(prefix);
    }
}
