using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    /// <summary>Keep exact local exception edges for the first, pre-normalization memory analysis.</summary>
    private NativeExceptionInputs? ExceptionInputs(ItaniumExceptionTable table,
        Dictionary<Block, A64Block> rawOf, Func<ulong, int> regionOfCall)
    {
        if (_fn.Problems.Count != 0 || _fn.End <= _fn.Address || _fn.End - _fn.Address > 1_048_576) return null;
        var calls = new Dictionary<ulong, NativeExceptionInputs.Call>();
        var provedIslandBlocks = new HashSet<A64Block>();
        foreach (var (block, raw) in rawOf)
        {
            if (raw.ReturningLoadIslandSource is not ulong source) continue;
            var sources = rawOf.Where(pair => pair.Value.Instructions.Any(i => i.Address == source)).ToArray();
            var continuations = rawOf.Where(pair => pair.Value.Instructions.Any(i => i.Address == source + 4)).ToArray();
            if (block.Scope != -1 || block.Start != raw.Start || block.End != raw.EndAddress ||
                raw.Instructions.Count != 2 || !_image.IsMapped(source, 4) ||
                sources.Length != 1 || sources[0].Key.Scope != -1 ||
                !sources[0].Value.Instructions.Any(i => i.Address == source && i.Op == A64Op.B && i.Target == raw.Start) ||
                continuations.Length != 1 || continuations[0].Key.Scope != -1 ||
                !A64Cfg.TryReturningLoadIsland(_ctx, A64Decoder.Decode(_image.U32(source), source),
                    _fn.Address, _fn.End, out var load, out var back, allowUnprotectedExceptionSites: true) ||
                raw.Start != load.Address || raw.End != X64.BlockEnd.Jump ||
                !raw.Successors.SequenceEqual(new[] { back.Target }) ||
                !raw.Instructions[0].Equals(load) || !raw.Instructions[1].Equals(back)) return null;
            provedIslandBlocks.Add(raw);
        }
        foreach (var (raw, instruction) in rawOf.Values.SelectMany(raw => raw.Instructions.Select(instruction => (raw, instruction))))
        {
            // Only the separately proved, non-call, unprotected LDR+B block may retain an
            // original physical PC outside the FDE. Ordinary out-of-range code stays unknown.
            if ((instruction.Address & 3) != 0 ||
                (instruction.Address < _fn.Address || instruction.NextAddress > _fn.End) &&
                    !provedIslandBlocks.Contains(raw) ||
                !_image.IsMapped(instruction.Address, 4) || _image.U32(instruction.Address) != instruction.Word) return null;
            if (!instruction.IsCall) continue;
            CallSite[] sites = table.CallSites.Where(site => site.Start < instruction.NextAddress && instruction.Address < site.End).ToArray();
            int region;
            if (sites.Length == 0) region = -1;
            else if (sites is [var site] && site.Start <= instruction.Address && site.End >= instruction.NextAddress)
            {
                if (site.LandingPad == 0 && site.Action == 0 && !site.CatchAll) region = -1;
                else if (site.Catches && regionOfCall(instruction.Address) is int known and >= 0 && known < _fn.TryRegions.Count)
                    region = known;
                else continue; // Foreign cleanup/catch-all paths are not an absence-of-handler proof.
            }
            else continue;
            var observed = new NativeExceptionInputs.Call(region, instruction.Op == A64Op.Blr, instruction.Target);
            if (calls.TryGetValue(instruction.Address, out var old) && old != observed) return null;
            calls[instruction.Address] = observed;
        }
        return calls.Count == 0 ? null : new NativeExceptionInputs(_fn, calls);
    }
}
