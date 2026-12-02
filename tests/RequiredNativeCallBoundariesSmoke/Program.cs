using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

static void Check(bool condition, string message)
{
    if (!condition) throw new InvalidDataException(message);
}
var split = typeof(A64Lifter).GetMethod("SplitUnprotectedCallContinuations", BindingFlags.Static | BindingFlags.NonPublic)
    ?? throw new MissingMethodException("SplitUnprotectedCallContinuations");
A64Instruction Instruction(A64Op op, ulong address) => new() { Op = op, Address = address };
foreach (string scenario in new[] { "single", "multiple", "protected", "ambiguous", "absent", "indirect",
    "filter", "action", "not-branch", "switch-index", "noncontiguous", "wrong-start" })
{
    var firstCall = Instruction(A64Op.Bl, 0x1004);
    var secondCall = Instruction(scenario == "indirect" ? A64Op.Blr : A64Op.Bl, 0x100c);
    var raw = new A64Block
    {
        Start = scenario == "wrong-start" ? 0x0ffcUL : 0x1000UL,
        End = scenario == "not-branch" ? BlockEnd.Return : BlockEnd.Branch,
        Successors = [0x1100, 0x1200],
        SwitchIndexLoad = scenario == "switch-index" ? 0x1008UL : 0,
        Instructions = [Instruction(A64Op.Nop, 0x1000), firstCall, Instruction(A64Op.Nop, 0x1008),
            secondCall, Instruction(A64Op.BCond, scenario == "noncontiguous" ? 0x1014UL : 0x1010UL)]
    };
    var untouched = new A64Block { Start = 0x1100, End = BlockEnd.Return,
        Instructions = [Instruction(A64Op.Ret, 0x1100)] };
    var cfg = new A64Cfg { Start = 0x1000, Limit = 0x1300, Blocks = [raw, untouched] };
    var table = new ItaniumExceptionTable();
    if (scenario != "absent") table.CallSites.Add(new CallSite(0x100c, 0x1010,
        scenario == "protected" ? 0x1200UL : 0, scenario == "action" ? 1 : 0, scenario == "filter" ? 1 : 0));
    if (scenario == "ambiguous") table.CallSites.Add(new CallSite(0x1008, 0x1010, 0, 0));
    if (scenario == "multiple") table.CallSites.Add(new CallSite(0x1004, 0x1008, 0, 0));
    A64Instruction[] original = cfg.Blocks.SelectMany(b => b.Instructions).ToArray();
    split.Invoke(null, [cfg, table]);
    int expected = scenario == "multiple" ? 4 : scenario == "single" ? 3 : 2;
    Check(cfg.Blocks.Count == expected, "Unexpected split count: " + scenario);
    Check(cfg.Blocks.SelectMany(b => b.Instructions).SequenceEqual(original), "Instructions changed: " + scenario);
    Check(ReferenceEquals(cfg.Blocks[^1], untouched), "Unrelated block changed: " + scenario);
    if (expected > 2)
    {
        for (int i = 0; i < expected - 2; i++)
        {
            A64Block prefix = cfg.Blocks[i], next = cfg.Blocks[i + 1];
            Check(prefix.End == BlockEnd.FallThrough && prefix.Instructions[^1].Op == A64Op.Bl &&
                prefix.Successors.SequenceEqual(new[] { next.Start }) && prefix.EndAddress == next.Start,
                "Split does not retain direct-call fallthrough: " + scenario);
        }
        Check(cfg.Blocks[^2].End == BlockEnd.Branch && cfg.Blocks[^2].Successors.SequenceEqual(raw.Successors),
            "Original conditional targets changed: " + scenario);
        A64Block[] once = cfg.Blocks.ToArray();
        split.Invoke(null, [cfg, table]);
        Check(cfg.Blocks.SequenceEqual(once), "Splitting is not idempotent: " + scenario);
    }
    else Check(ReferenceEquals(cfg.Blocks[0], raw), "Unproved boundary was split: " + scenario);
}
Console.WriteLine("NATIVE_CALL_BOUNDARIES_PASS scenarios=12 instruction-order fallthrough targets idempotence");
