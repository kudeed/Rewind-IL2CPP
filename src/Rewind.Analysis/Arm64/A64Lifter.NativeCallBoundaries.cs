using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

public sealed partial class A64Lifter
{
    // A conditional metadata guard can make the preceding block the common
    // dominator of two protected calls. If that block also contains an earlier
    // unprotected using/dispose/constructor call, planning EH at that coarse
    // boundary invents a path into the catch before its parked local exists.
    //
    // Split the already decoded original instruction sequence after explicitly
    // unprotected direct calls, before EH planning and before helper inlining
    // introduces its own branches. This only adds fall-through basic-block
    // boundaries: no instruction, original branch or call is moved or removed.
    private static void SplitUnprotectedCallContinuations(A64Cfg cfg, ItaniumExceptionTable table)
    {
        var result = new List<A64Block>();
        foreach (A64Block raw in cfg.Blocks)
        {
            // Switch index capture and nonconditional terminal blocks retain
            // their existing route; the affected native shape is a two-way guard.
            if (raw.End != BlockEnd.Branch || raw.Successors.Count != 2 ||
                raw.SwitchIndexLoad != 0 || raw.Instructions.Count < 2 ||
                raw.Start != raw.Instructions[0].Address)
            { result.Add(raw); continue; }

            int first = 0;
            for (int at = 0; at + 1 < raw.Instructions.Count; at++)
            {
                A64Instruction instruction = raw.Instructions[at];
                if (instruction.Op != A64Op.Bl ||
                    raw.Instructions[at + 1].Address != instruction.NextAddress) continue;
                var matching = table.CallSites.Where(site => site.Start <= instruction.Address &&
                    instruction.Address < site.End).Take(2).ToArray();
                if (matching is not [{ LandingPad: 0, Action: 0, Filter: 0 }]) continue;

                var prefix = new A64Block {
                    Start = raw.Instructions[first].Address,
                    End = BlockEnd.FallThrough,
                    Successors = [instruction.NextAddress]
                };
                prefix.Instructions.AddRange(raw.Instructions.Skip(first).Take(at + 1 - first));
                result.Add(prefix);
                first = at + 1;
            }
            if (first == 0) { result.Add(raw); continue; }
            var tail = new A64Block {
                Start = raw.Instructions[first].Address,
                End = raw.End,
                Successors = [.. raw.Successors],
                SwitchIndexLoad = raw.SwitchIndexLoad
            };
            tail.Instructions.AddRange(raw.Instructions.Skip(first));
            result.Add(tail);
        }
        cfg.Blocks = result;
    }
}
