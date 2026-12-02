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
        foreach (A64Instruction instruction in rawOf.Values.SelectMany(block => block.Instructions))
        {
            // Native islands and synthesized instructions need their own provenance; do not mistake
            // an attributed address for the original instruction that the LSDA actually describes.
            if ((instruction.Address & 3) != 0 || instruction.Address < _fn.Address || instruction.NextAddress > _fn.End ||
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
