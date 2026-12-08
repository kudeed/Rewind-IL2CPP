using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

// Exercise the real region planner on decoded synthetic A64 control flow and explicit LSDA
// records. No recovery note, method name, or hand-built replacement gate is an oracle here.
internal static partial class Program
{
    private static int _checks;
    private static void Check(bool value, string label)
    {
        if (!value) throw new InvalidOperationException(label);
        _checks++;
    }

    private static void Main(string[] args)
    {
        if (args.Contains("--v20-lsda-exception-inputs-only"))
        {
            ExceptionalSavedInputCases();
            return;
        }
        if (args.Contains("--v18-catch-exit-prefix-only"))
        {
            CatchExitPrefixCases();
            return;
        }
        if (args.Contains("--v17-lsda-switch-layout-only"))
        {
            AllLsdaSwitchLayoutCoverage();
            return;
        }
        if (args.Contains("--v17-all-lsda-roots-only"))
        {
            AllLsdaRootCoverage();
            return;
        }
        DiscardedPredecessors();
        VoidEndCatchTails();
        Shared(2, false);
        Shared(2, true);
        Shared(3, true);
        var single = new Fixture(1, false);
        Check(single.Plan(), "single region still plans");
        WellFormed(single);
        var separate = new Fixture(2, false, shared: false);
        Check(separate.Plan(), "nested regions with distinct native entries still plan");
        WellFormed(separate);
        Check(separate.Gates.Single(g => g.Value == 1).Key.Start !=
              separate.Gates.Single(g => g.Value == 0).Key.Start,
            "distinct native entries are not merged into one gate chain");

        var ambiguous = new Fixture(2, false);
        CallSite site = ambiguous.Table.CallSites[0];
        ambiguous.Table.CallSites.Add(site with { Filter = 2 });
        Check(!ambiguous.Plan() && ambiguous.Failure == "a landing pad entered for different catch clauses",
            "conflicting LSDA clause remains rejected before gate insertion");
        Check(ambiguous.Gates.Count == 0, "ambiguous LSDA installs no gates");

        var enteredHandler = new Fixture(2, false);
        enteredHandler.Image.Put(Fixture.Entry, Cbz(Fixture.Entry, enteredHandler.Pads[0], 0));
        Check(!enteredHandler.Plan() && enteredHandler.Failure!.StartsWith("a handler is also reached"),
            "ordinary native edge into a handler remains rejected");
        Check(enteredHandler.Gates.Count == 0, "invalid handler entry installs no gates");
        ExceptionBranchPrefixCases();
        SelectorLandingPadCases();
        SelectorStackSpillCases();
        SelectorFlowCases();
        CatchExitPrefixCases();
        AllLsdaRootCoverage();
        ExceptionalSavedInputCases();
        AllLsdaSwitchLayoutCoverage();
        Console.WriteLine($"NESTED_TRY_GATE_PASS checks={_checks}");
    }

    private static void Shared(int depth, bool loop)
    {
        var f = new Fixture(depth, loop);
        Check(f.Plan(), $"{depth} nested regions sharing an entry plan: {f.Failure}");
        WellFormed(f);
        Block next = f.Function.Entry.Succs.Single();
        for (int region = depth - 1; region >= 0; region--)
        {
            Check(f.Gates.TryGetValue(next, out int found) && found == region,
                "common native entry is reached through outer-to-inner gates");
            Check(next.Start == Fixture.Entry,
                "every shared-entry gate remains at the original entry address");
            Check(next.Scope == (region == depth - 1 ? -1 : 2 * (region + 1)),
                "gate executes in the immediately enclosing scope");
            next = next.Succs[1];
        }
        Check(ReferenceEquals(next, f.At[Fixture.Entry]) && next.Scope == 0,
            "innermost gate enters original protected code");
        if (loop)
        {
            Block back = f.At[Fixture.Left(0)];
            Check(back.Succs.Contains(f.At[Fixture.Entry]),
                "native loop backedge within the protected body bypasses gates");
            Check(!back.Succs.Any(f.Gates.ContainsKey),
                "ordinary iteration does not recreate the try entry");
        }
    }

    private static void WellFormed(Fixture f)
    {
        var reached = new HashSet<Block>();
        var work = new Stack<Block>();
        work.Push(f.Function.Entry);
        while (work.Count > 0)
        {
            Block b = work.Pop();
            if (!reached.Add(b)) continue;
            foreach (Block s in b.Succs) work.Push(s);
        }
        Check(f.Gates.Count == f.Depth && f.Function.TryRegions.Count == f.Depth,
            "one planned gate per original region");
        foreach ((Block gate, int region) in f.Gates)
        {
            Check(reached.Contains(gate) && gate.Preds.Count != 0,
                "no gate is orphaned and removed by lifter reachability");
            Check(gate.Succs.Count == 2 && gate.Succs[0].Scope == 2 * region + 1 &&
                  gate.Succs[1].Scope == 2 * region,
                "exceptional and protected successor roles retain their scopes");
            Check(reached.Contains(gate.Succs[0]) &&
                  gate.Succs[0].Succs.Single().Start == f.Pads[region],
                "the original handler remains reachable through its own landing");
        }
        foreach (Block b in f.Function.Blocks)
        {
            foreach (Block s in b.Succs)
                Check(s.Preds.Count(p => ReferenceEquals(p, b)) ==
                      b.Succs.Count(p => ReferenceEquals(p, s)),
                    "successor and predecessor multiplicities agree");
            foreach (Block p in b.Preds)
                Check(p.Succs.Contains(b), "no stale predecessor survives rewiring");
        }
    }

    private static uint B(ulong at, ulong to) =>
        0x14000000u | ((uint)(((long)to - (long)at) >> 2) & 0x03FFFFFFu);
    private static uint Bl(ulong at, ulong to) => B(at, to) | 0x80000000u;
    private static uint Cbz(ulong at, ulong to, byte register) =>
        0xB4000000u | (((uint)(((long)to - (long)at) >> 2) & 0x7FFFFu) << 5) | register;

    private sealed class Fixture
    {
        internal const ulong Root = 0x1000, Entry = 0x1010, Exit = 0x1700;
        private const ulong BeginCatch = 0x3000, EndCatch = 0x3010, Work = 0x3020;
        internal static ulong Left(int layer) => 0x1020 + (ulong)layer * 0x80;
        private static ulong Right(int layer) => Left(layer) + 0x20;
        internal readonly int Depth;
        internal readonly ProbeImage Image = new();
        internal readonly ItaniumExceptionTable Table = new();
        internal readonly List<ulong> Pads = [];
        internal Function Function = null!;
        internal Dictionary<ulong, Block> At = [];
        internal Dictionary<Block, int> Gates = [];
        internal string? Failure;
        private readonly bool _shared;

        internal Fixture(int depth, bool loop, bool shared = true)
        {
            Depth = depth;
            _shared = shared;
            Image.Put(Root, 0xD503201Fu);
            Image.Put(Root + 4, B(Root + 4, shared ? Entry : Root + 8));
            if (!shared)
            {
                Image.Put(Root + 8, Bl(Root + 8, Work));
                Image.Put(Root + 12, B(Root + 12, Entry));
            }
            Image.Put(Entry, Cbz(Entry, Left(0), 0));
            Image.Put(Entry + 4, B(Entry + 4, Right(0)));
            Image.Put(Exit, 0xD65F03C0u);
            for (int t = 0; t < depth; t++)
            {
                ulong pad = 0x1800 + (ulong)t * 0x20;
                Pads.Add(pad);
                ulong continuation = t + 1 == depth ? Exit : Left(t + 1);
                Image.Put(pad, Bl(pad, BeginCatch));
                Image.Put(pad + 4, Bl(pad + 4, EndCatch));
                Image.Put(pad + 8, B(pad + 8, continuation));
                foreach (ulong call in new[] { Left(t), Right(t) })
                {
                    Image.Put(call, Bl(call, Work));
                    ulong next = t + 1 == depth ? Exit : call == Left(t) ? Left(t + 1) : Right(t + 1);
                    if (loop && t == 0 && call == Left(t))
                    {
                        Image.Put(call + 4, Cbz(call + 4, Entry, 2));
                        Image.Put(call + 8, B(call + 8, next));
                    }
                    else Image.Put(call + 4, B(call + 4, next));
                    Table.CallSites.Add(new(call, call + (loop && t == 0 && call == Left(t) ? 8UL : 4UL), pad, 1, 1));
                }
            }
            if (!shared) Table.CallSites.Add(new(Root + 8, Root + 12, Pads[^1], 1, 1));
        }

        internal bool Plan()
        {
            var context = new ProbeContext(Image);
            var lifter = new A64Lifter(context);
            A64Cfg cfg = A64Cfg.Build(context, Root, Pads,
                Table.CallSites.SelectMany(s => new[] { s.Start, s.End }).Append(_shared ? Entry : Root + 8),
                target => target == EndCatch);
            Check(cfg.Problems.Count == 0, "native synthetic fixture decodes without a gap");
            Function = new Function { Address = Root, End = 0x1900, Regs = RegisterModel.Arm64 };
            var raw = new Dictionary<Block, A64Block>();
            At = [];
            foreach (A64Block original in cfg.Blocks)
            {
                var block = new Block { Id = Function.Blocks.Count, Start = original.Start, End = original.EndAddress };
                Function.Blocks.Add(block);
                At.Add(block.Start, block);
                raw.Add(block, original);
            }
            foreach ((Block b, A64Block original) in raw)
                foreach (ulong target in original.Successors)
                {
                    Block successor = At[target];
                    b.Succs.Add(successor);
                    successor.Preds.Add(b);
                }
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            typeof(A64Lifter).GetField("_fn", flags)!.SetValue(lifter, Function);
            typeof(A64Lifter).GetField("_beginCatch", flags)!.SetValue(lifter, BeginCatch);
            typeof(A64Lifter).GetField("_endCatch", flags)!.SetValue(lifter, EndCatch);
            bool planned = (bool)typeof(A64Lifter).GetMethod("PlanRegions", flags)!
                .Invoke(lifter, [Table, Pads, raw, At])!;
            Gates = (Dictionary<Block, int>)typeof(A64Lifter).GetField("_gates", flags)!.GetValue(lifter)!;
            Failure = (string?)typeof(A64Lifter).GetField("_ehFailure", flags)!.GetValue(lifter);
            return planned;
        }
    }

    private sealed class ProbeImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ProbeImage()
        {
            MemoryBase = 0x1000;
            Memory = new byte[0x1000];
            Arch = CpuArch.Arm64;
            Os = TargetOs.Android;
            PointerSize = 8;
            Sections.Add(new(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        }
        internal void Put(ulong pc, uint word) =>
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(pc - MemoryBase)), 4), word);
    }

    private sealed class ProbeContext(ProbeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == Fixture.Root || address >= 0x3000;
        public ulong NextFunctionStart(ulong address) => 0x1900;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => null;
    }
}
