using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    // These identify the saved root-coverage failures, not recovered originals.
    // The synthetic LiftCore cases below exercise their shared decoding contract.
    private static readonly (string Id, byte Register, ulong[] Roots)[] RootCoverageOriginals =
    [
        ("Assembly-CSharp:0x06000178", 21, [0x2088E38]),
        ("Assembly-CSharp:0x06000CBD", 1, [0x22CE218, 0x22CE280]),
        ("Assembly-CSharp:0x06001A63", 21, [0x21916D8]),
        ("Assembly-CSharp:0x06001C04", 22, [0x21D9374]),
    ];

    private static void AllLsdaRootCoverage()
    {
        int before = _checks, positive = 0, negative = 0, lifts = 0;
        foreach (var binding in RootCoverageOriginals)
        foreach (bool wide in new[] { false, true })
        {
            var f = new RootCoverageFixture(binding.Register, wide, binding.Roots.Length);
            Function? full = f.Lift();
            lifts++;
            RootCoverageAccepted(f, full);
            Check(f.Complete.Blocks.SelectMany(block => block.Instructions)
                    .Any(instruction => instruction.Address == f.CleanupRoots[0] + 4 &&
                        instruction.Op == A64Op.Bl && instruction.Target == RootCoverageFixture.EndCatch),
                "complete native proof retains isolated end-catch cleanup for " + binding.Id);
            positive++;
        }

        var splitTail = new RootCoverageFixture(22, true, 1);
        // This extra root starts at a real instruction inside the old raw tail.
        // It must split the proof graph without requiring a fabricated IR block.
        splitTail.F.Table.CallSites.Add(new CallSite(
            splitTail.CleanupRoots[0] + 4, splitTail.CleanupRoots[0] + 8,
            RootCoverageFixture.Tail + 4, 0, 0));
        Function? split = splitTail.Lift();
        lifts++;
        RootCoverageAccepted(splitTail, split);
        Check(splitTail.Managed.Blocks.Any(block => block.Start == RootCoverageFixture.Tail &&
                  block.EndAddress == RootCoverageFixture.Tail + 8) &&
              splitTail.Complete.Blocks.Any(block => block.Start == RootCoverageFixture.Tail &&
                  block.EndAddress == RootCoverageFixture.Tail + 4) &&
              splitTail.Complete.Blocks.Any(block => block.Start == RootCoverageFixture.Tail + 4 &&
                  block.EndAddress == RootCoverageFixture.Tail + 8),
            "all original tail instructions are covered in order across an additional native root leader");
        positive++;

        foreach (var (label, change) in new (string, Action<RootCoverageFixture>)[]
        {
            ("cleanup directly enters selector comparison",
                f => f.Put(f.CleanupRoots[0], B(f.CleanupRoots[0], f.Compare))),
            ("cleanup enters selector comparison after a returning call", f =>
            {
                f.Put(f.CleanupRoots[0], Bl(f.CleanupRoots[0], RootCoverageFixture.Effect));
                f.Put(f.CleanupRoots[0] + 4, B(f.CleanupRoots[0] + 4, f.Compare));
            }),
            ("cleanup enters retained handler",
                f => f.Put(f.CleanupRoots[0], B(f.CleanupRoots[0], f.Good))),
            ("cleanup enters shared memory effect",
                f => f.Put(f.CleanupRoots[0], B(f.CleanupRoots[0], f.Good + 8))),
            ("cleanup enters protected ordinary call",
                f => f.Put(f.CleanupRoots[0], B(f.CleanupRoots[0], Fixture.Left(0)))),
            ("cleanup enters ordinary continuation",
                f => f.Put(f.CleanupRoots[0], B(f.CleanupRoots[0], Fixture.Exit))),
            ("unwind target may return to ordinary continuation", f => f.Context.UnwindNoReturn = false),
            ("changed call target has no no-return contract",
                f => f.Put(RootCoverageFixture.Tail + 4,
                    Bl(RootCoverageFixture.Tail + 4, RootCoverageFixture.Effect))),
        })
        {
            var f = new RootCoverageFixture(21, true, 1);
            change(f);
            Function? full = f.Lift();
            lifts++;
            Check(full == null && f.Failure is { } failure &&
                  failure.StartsWith("an undecoded LSDA cleanup entry ", StringComparison.Ordinal) &&
                  failure.Contains(" reaches retained native code at ", StringComparison.Ordinal),
                label + ": the production entry refuses missing exceptional control flow explicitly");
            Check(f.Decided.Count == 0 && f.Gates.Count == 0 && f.Actual.TryRegions.Count == 0,
                label + ": no old prefix proof or partial region can bypass the preflight");
            Check(f.Actual.Blocks.Count == f.Managed.Blocks.Count &&
                  f.Actual.Blocks.All(block => block.Nodes.Count == 0),
                label + ": rejection precedes SSA and cannot erase an already lifted effect");
            foreach (A64Block raw in f.Managed.Blocks)
            {
                Block actual = f.Actual.Blocks.Single(block => block.Start == raw.Start);
                Check(actual.End == raw.EndAddress &&
                      actual.Succs.Select(block => block.Start).SequenceEqual(raw.Successors),
                    label + ": failure preserves every original block boundary and successor");
            }
            PrefixGraph(f.Actual);
            f.CheckBytes();
            negative++;
        }

        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            scope = "synthetic full LiftCore root-coverage proof; no original recovery",
            originals = RootCoverageOriginals.Select(binding => new
            {
                binding.Id, omitted_cleanup_roots = binding.Roots.Select(pc => $"0x{pc:X}").ToArray()
            }).ToArray(),
            original_model_loads = 0, original_Recover_calls = 0, original_Lift_calls = 0
        }));
        Console.WriteLine($"ALL_LSDA_ROOT_COVERAGE_PASS positive={positive} negative={negative} full_lifts={lifts} checks={_checks - before} original_recovery_credit=0");
    }

    private static void RootCoverageAccepted(RootCoverageFixture f, Function? full)
    {
        Check(full != null && full.Problems.Count == 0 && full.TryRegions.Count == 1 &&
              f.Gates.Count == 1 && full.TryGates().Count() == 1,
            "real LiftCore retains one original managed catch owner despite extra native cleanup roots: " + f.Failure);
        Check(f.Decided.Count == 1 && f.Decided.Single().Start <= f.Branch &&
              f.Branch < f.Decided.Single().End &&
              f.Decided.Single().Succs.Single().Start == f.Good,
            "only the exact old selector block receives the complete native proof decision");
        Check(full!.Blocks.SelectMany(block => block.Nodes).Any(node =>
                  node.Addr == f.Branch && node.Op == Op.Jump),
            "the proven native selector branch is connected to actual lifted control flow");
        Node[] work = full.Blocks.SelectMany(block => block.Nodes).Where(node =>
            !node.Dead && node.Op == Op.Call && node.Aux is CallInfo { Target: 0x3020 }).ToArray();
        Check(work.Select(node => node.Addr).Order().SequenceEqual(
                  new[] { Fixture.Left(0), Fixture.Left(0) + 0x20 }) &&
              work.All(node => node.Block is { Scope: 0 }),
            "both original work calls remain once in their original protected scope");
        Check(full.Blocks.SelectMany(block => block.Nodes).Any(node =>
                  node.Addr == f.Good + 8 && node.Op == Op.Load && node.Block is { Scope: 1 }),
            "the handler's original wrapper read stays in the catch and is never replaced by the proof");
        Check(full.Blocks.Any(block => block.Start <= f.Good + 12 && f.Good + 12 < block.End &&
                  block.Scope == 1),
            "the original end-catch boundary remains represented by the managed catch lifetime");
        Check(f.CleanupRoots.All(root => f.Complete.Blocks.Any(block => block.Start == root)) &&
              f.CleanupRoots.All(root => f.Managed.Blocks.All(block => block.Start != root)),
            "the fixture really includes native cleanup roots missing from the managed graph");
        PrefixGraph(full);
        f.CheckBytes();
    }

    private sealed class RootCoverageFixture
    {
        internal const ulong Tail = 0x1860, BeginCatch = 0x3000, EndCatch = 0x3010,
            Effect = 0x3040, Unwind = 0x3060;
        internal readonly Fixture F = new(1, false);
        internal readonly RootCoverageContext Context;
        internal readonly ulong[] CleanupRoots;
        internal ulong Pad => F.Pads[0];
        internal ulong Compare => Pad + 8;
        internal ulong Branch => Pad + 12;
        internal ulong Good => Pad + 16;
        internal Function Actual = null!;
        internal A64Cfg Managed = null!, Complete = null!;
        internal HashSet<Block> Decided = [];
        internal Dictionary<Block, int> Gates = [];
        internal string? Failure;
        private (ulong Pc, uint Word)[] _bytes = [];

        internal RootCoverageFixture(byte register, bool wide, int roots)
        {
            Context = new RootCoverageContext(F.Image);
            Put(Pad, SelectorMove(register, 1, wide));
            Put(Pad + 4, SelectorMove(23, 0, true));
            Put(Compare, 0x7100041Fu | (uint)register << 5); // cmp wN,#1
            Put(Branch, FlowBranch(Branch, Tail, 1)); // b.ne to the original unwind tail
            Put(Good, SelectorMove(0, 23, true));
            Put(Good + 4, Bl(Good + 4, BeginCatch));
            Put(Good + 8, 0xF9400014); // ldr x20,[x0], original handler wrapper read
            Put(Good + 12, Bl(Good + 12, EndCatch));
            Put(Good + 16, B(Good + 16, Fixture.Exit));
            Put(Tail, SelectorMove(0, 23, true));
            Put(Tail + 4, Bl(Tail + 4, Unwind));
            // A returning/no-contract variant must expose this real continuation.
            Put(Tail + 8, B(Tail + 8, Fixture.Exit));
            CleanupRoots = Enumerable.Range(0, roots).Select(i => 0x1880UL + (ulong)i * 0x20).ToArray();
            for (int index = 0; index < CleanupRoots.Length; index++)
            {
                ulong root = CleanupRoots[index];
                Put(root, SelectorMove(23, 0, true));
                Put(root + 4, Bl(root + 4, EndCatch));
                Put(root + 8, B(root + 8, Tail));
                // Distinct runtime cleanup calls have their own LSDA entries;
                // no two records assign different roots to one protected call.
                ulong protectedCall = index == 0 ? Good + 12 : CleanupRoots[index - 1] + 4;
                F.Table.CallSites.Add(new CallSite(protectedCall, protectedCall + 4, root, 0, 0));
            }
        }

        internal void Put(ulong pc, uint word) => F.Image.Put(pc, word);

        internal Function? Lift()
        {
            var lifter = new A64Lifter(Context);
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            typeof(A64Lifter).GetField("_beginCatch", flags)!.SetValue(lifter, BeginCatch);
            typeof(A64Lifter).GetField("_endCatch", flags)!.SetValue(lifter, EndCatch);
            ulong prologue = (ulong)typeof(A64Lifter).GetMethod("PrologueEnd", flags)!
                .Invoke(lifter, [Fixture.Root])!;
            ulong[] leaders = F.Table.CallSites.SelectMany(site => new[] { site.Start, site.End }).Append(prologue).ToArray();
            Managed = A64Cfg.Build(Context, Fixture.Root,
                F.Table.CallSites.Where(site => site.Catches).Select(site => site.LandingPad).Distinct(),
                leaders, target => target == EndCatch);
            Complete = A64Cfg.Build(Context, Fixture.Root,
                F.Table.CallSites.Where(site => site.LandingPad != 0).Select(site => site.LandingPad).Distinct(),
                leaders, target => target == EndCatch);
            Check(Managed.Problems.Count == 0 && Complete.Problems.Count == 0 &&
                  Managed.Limit == 0x1900 && Complete.Limit == Managed.Limit,
                "both exact current native CFGs decode without a gap");
            _bytes = Complete.Blocks.SelectMany(block => block.Instructions)
                .Select(instruction => (instruction.Address, instruction.Word)).ToArray();
            Function? full = (Function?)typeof(A64Lifter).GetMethod("LiftCore", flags)!
                .Invoke(lifter, [Fixture.Root, F.Table]);
            Actual = (Function)typeof(A64Lifter).GetField("_fn", flags)!.GetValue(lifter)!;
            Decided = (HashSet<Block>)typeof(A64Lifter).GetField("_decided", flags)!.GetValue(lifter)!;
            Gates = (Dictionary<Block, int>)typeof(A64Lifter).GetField("_gates", flags)!.GetValue(lifter)!;
            Failure = (string?)typeof(A64Lifter).GetField("_ehFailure", flags)!.GetValue(lifter);
            return full;
        }

        internal void CheckBytes()
        {
            Check(_bytes.All(pair => F.Image.U32(pair.Pc) == pair.Word),
                "all complete native instructions, including cleanup calls and the throw/unwind tail, remain byte-identical");
        }
    }

    private sealed class RootCoverageContext(ProbeImage image) : ILiftContext
    {
        internal bool UnwindNoReturn = true;
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == Fixture.Root || address >= 0x3000;
        public ulong NextFunctionStart(ulong address) => 0x1900;
        public bool IsNoReturn(ulong target) => target == RootCoverageFixture.Unwind && UnwindNoReturn;
        public CallShape? ShapeOf(ulong target) => null;
    }
}
