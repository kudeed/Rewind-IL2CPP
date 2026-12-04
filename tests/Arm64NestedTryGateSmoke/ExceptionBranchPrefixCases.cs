using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    // The producer is outside the original LSDA region, then its reference result
    // is copied to x19 before a branch whose ordinary and cold-throw successors are
    // protected. Exercise actual A64 decoding, region planning and full SSA lifting.
    // Exception ownership is checked on the actual call's Scope; this is not a CLR run.
    private static void ExceptionBranchPrefixCases()
    {
        int before = _checks, positive = 0, boundaries = 0, lifts = 0;
        foreach (PrefixBranchKind kind in Enum.GetValues<PrefixBranchKind>())
        {
            var f = new ExceptionPrefixFixture(kind);
            Check(f.Plan(), kind + ": actual native prefix plans: " + f.Failure);
            PrefixGraph(f);
            Check(f.Gates.Single().Key.Start == f.BranchPc && f.At[ExceptionPrefixFixture.Prefix].Scope == -1,
                kind + ": unprotected producer and x19 copy remain before the gate");
            Check(f.Raw[f.At[ExceptionPrefixFixture.Prefix]].Instructions.All(i => i.Address < f.BranchPc) &&
                  f.Raw[f.At[f.BranchPc]].Instructions is [{ Address: var pc }] && pc == f.BranchPc,
                kind + ": exact original prefix and conditional terminator are separate blocks");
            PrefixLift(f, producerProtected: false, lost19: false, exactProducer: true);
            positive++; lifts++;
        }

        var direct = new ExceptionPrefixFixture(PrefixBranchKind.Cbz, indirect: false);
        Check(direct.Plan(), "direct BL producer uses the same bounded entry rule");
        PrefixGraph(direct);
        PrefixLift(direct, producerProtected: false, lost19: false, exactProducer: true);
        positive++; lifts++;

        var protectedProducer = new ExceptionPrefixFixture(PrefixBranchKind.Cbz, protectProducer: true);
        Check(protectedProducer.Plan(), "an original protected producer still plans");
        PrefixGraph(protectedProducer);
        Check(!protectedProducer.At.ContainsKey(protectedProducer.BranchPc) &&
              protectedProducer.Gates.Single().Key.Start == ExceptionPrefixFixture.Prefix,
            "protected-only prefix is not split or moved outside its original region");
        PrefixLift(protectedProducer, producerProtected: true, lost19: true, exactProducer: false);
        boundaries++; lifts++;

        var changedInside = new ExceptionPrefixFixture(PrefixBranchKind.Cbnz, writeInside: true);
        Check(changedInside.Plan(), "a real callee-save write inside protected code still plans conservatively");
        PrefixGraph(changedInside);
        PrefixLift(changedInside, producerProtected: false, lost19: true, exactProducer: false);
        boundaries++; lifts++;

        // These use the real planner rather than a hand-built graph helper call.
        // The cold site is unreachable in these variants; the live Work site still
        // supplies the real region and landing pad.
        foreach (bool selfEdge in new[] { false, true })
        {
            var f = new ExceptionPrefixFixture(PrefixBranchKind.Cbz, selfEdge: selfEdge,
                duplicateEdges: !selfEdge);
            Check(f.Plan(), "native " + (selfEdge ? "self edge" : "duplicate edges") + " plans");
            PrefixGraph(f);
            Block prefix = f.At[ExceptionPrefixFixture.Prefix], branch = f.At[f.BranchPc];
            Check(prefix.Succs.Count == 1 && ReferenceEquals(prefix.Succs[0], branch) &&
                  branch.Preds.Count == 1 && ReferenceEquals(branch.Preds[0], prefix),
                "split prefix executes once before its exact original conditional");
            if (selfEdge)
                Check(branch.Succs.Contains(prefix) && prefix.Preds.Contains(branch) && !prefix.Succs.Contains(prefix),
                    "native backedge now comes from the terminator without losing its prefix target");
            else
                Check(branch.Succs.Count == 2 && ReferenceEquals(branch.Succs[0], branch.Succs[1]) &&
                      branch.Succs[0].Preds.Count(p => ReferenceEquals(p, branch)) == 2,
                    "duplicate native successor/predecessor multiplicities survive splitting");
            Function full = f.Lift(withTable: true) ?? throw new InvalidOperationException("edge fixture full lift refused");
            Check(full.Problems.Count == 0 && full.TryGates().Count() == 1,
                "real full lifter retains the region after split-edge SSA construction");
            PrefixGraph(full); boundaries++; lifts++;
        }

        var plain = new ExceptionPrefixFixture(PrefixBranchKind.Cbz);
        Function ordinary = plain.Lift(withTable: false) ?? throw new InvalidOperationException("plain full lift refused");
        Check(ordinary.Problems.Count == 0 && ordinary.TryRegions.Count == 0 && !ordinary.TryGates().Any() &&
              !ordinary.Blocks.Any(b => b.Start == plain.BranchPc),
            "no-EH lifting keeps its original unsplit producer/conditional block");
        boundaries++; lifts++;
        // Main also runs its existing ambiguous LSDA, nested gates, native selector
        // and selector spill fixtures; do not reproduce those independent cases here.
        Console.WriteLine($"EXCEPTION_BRANCH_PREFIX_PASS positive={positive} boundary={boundaries} full_lifts={lifts} checks={_checks - before}");
    }

    private static void PrefixLift(ExceptionPrefixFixture f, bool producerProtected, bool lost19, bool exactProducer)
    {
        Function full = f.Lift(withTable: true) ?? throw new InvalidOperationException("full prefix fixture lift refused");
        Check(full.Problems.Count == 0 && full.TryRegions.Count == 1 && full.TryGates().Count() == 1,
            "actual LiftCore preserves one complete original exception region");
        PrefixGraph(full);
        Node producer = PrefixCall(full, ExceptionPrefixFixture.Prefix);
        Node work = PrefixCall(full, ExceptionPrefixFixture.WorkCall);
        Node cold = PrefixCall(full, ExceptionPrefixFixture.Cold);
        Node sink = PrefixCall(full, ExceptionPrefixFixture.SinkCall);
        Check(producer.Block!.Scope == (producerProtected ? 0 : -1),
            "producer failure has exactly its original LSDA catch ownership");
        Check(work.Block!.Scope == 0 && cold.Block!.Scope == 0 && sink.Block!.Scope == 1,
            "ordinary protected failure and cold throw enter the original handler");
        Check(full.TryGates().Single().Gate.Start ==
              (producerProtected ? ExceptionPrefixFixture.Prefix : f.BranchPc),
            "real lifter installs the gate at the planner's exact native boundary");
        Node[] lost = full.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.Idiom &&
            n.Imm == (long)IdiomKind.LostRegister && n.Aux is int register && register == 19).ToArray();
        Check(lost.Length == (lost19 ? 1 : 0),
            "only a genuine write within the protected body loses callee-saved x19");
        var info = (CallInfo)sink.Aux!;
        int argument = info.Slots.FindIndex(s => s.Kind == ArgSlotKind.IntReg && s.Index == 0);
        Check(argument >= 0 && argument < sink.In.Length, "handler sink has the original physical x0 input");
        if (exactProducer)
            Check(sink.In[argument] is { Op: Op.Proj, Imm: 0, Type: VT.I64, In.Length: 1 } result &&
                  ReferenceEquals(result.In[0], producer),
                "handler observes the exact producer result saved in x19, not Undef or a replacement value");
        if (lost19)
            Check(ReferenceEquals(sink.In[argument], lost[0]),
                "handler really consumes the retained LostRegister instead of borrowing the outside producer");
        Check(!full.Blocks.Any(b => b.Start == ExceptionPrefixFixture.BadSelector),
            "original same-block CMP/B.NE selector pruning survives prefix refinement");
    }

    private static Node PrefixCall(Function function, ulong pc) => function.Blocks.SelectMany(b => b.Nodes)
        .Single(n => !n.Dead && n.Op == Op.Call && n.Addr == pc);

    private static void PrefixGraph(ExceptionPrefixFixture fixture)
    {
        PrefixGraph(fixture.Function);
        foreach (var (block, raw) in fixture.Raw)
        {
            Check(block.Start == raw.Start && block.End == raw.EndAddress,
                "planned IR block retains its exact decoded native range");
            foreach (A64Instruction instruction in raw.Instructions)
                Check(fixture.Image.U32(instruction.Address) == instruction.Word,
                    "prefix splitting does not rewrite or synthesize any native instruction");
        }
    }

    private static void PrefixGraph(Function function)
    {
        foreach (Block block in function.Blocks)
        {
            foreach (Block successor in block.Succs)
                Check(successor.Preds.Count(p => ReferenceEquals(p, block)) ==
                      block.Succs.Count(s => ReferenceEquals(s, successor)),
                    "actual graph has exact successor/predecessor multiplicities");
            foreach (Block predecessor in block.Preds)
                Check(predecessor.Succs.Contains(block), "actual graph has no stale predecessor");
        }
    }

    private enum PrefixBranchKind { Cbz, Cbnz, Tbz, Tbnz, BCond }

    private static uint PrefixConditional(PrefixBranchKind kind, ulong pc, ulong target)
    {
        uint displacement = (uint)(((long)target - (long)pc) >> 2);
        return kind switch
        {
            PrefixBranchKind.Cbz => 0xB4000000u | (displacement & 0x7FFFFu) << 5,
            PrefixBranchKind.Cbnz => 0xB5000000u | (displacement & 0x7FFFFu) << 5,
            // Bit 33 exercises the x-register TBZ/TBNZ encoding, not just w0 bit zero.
            PrefixBranchKind.Tbz => 0xB6080000u | (displacement & 0x3FFFu) << 5,
            PrefixBranchKind.Tbnz => 0xB7080000u | (displacement & 0x3FFFu) << 5,
            PrefixBranchKind.BCond => 0x54000000u | (displacement & 0x7FFFFu) << 5,
            _ => throw new ArgumentOutOfRangeException(nameof(kind)),
        };
    }

    private sealed class ExceptionPrefixFixture
    {
        internal const ulong Root = 0x1000, Prefix = 0x1010, Body = 0x1100,
            WorkCall = Body + 4, Cold = 0x1300, Exit = 0x1700,
            Pad = 0x1800, SinkCall = Pad + 16, BadSelector = 0x1840;
        private const ulong BeginCatch = 0x3000, EndCatch = 0x3010, Work = 0x3020,
            Producer = 0x3040, Sink = 0x3060, NullThrow = 0x3070, BadThrow = 0x3080;
        internal readonly ProbeImage Image = new();
        internal readonly ItaniumExceptionTable Table = new();
        internal readonly ulong BranchPc;
        internal Function Function = null!;
        internal Dictionary<ulong, Block> At = [];
        internal Dictionary<Block, A64Block> Raw = [];
        internal Dictionary<Block, int> Gates = [];
        internal string? Failure;

        internal ExceptionPrefixFixture(PrefixBranchKind kind, bool indirect = true,
            bool protectProducer = false, bool writeInside = false, bool selfEdge = false, bool duplicateEdges = false)
        {
            Image.Put(Root, 0xD503201Fu); Image.Put(Root + 4, B(Root + 4, Prefix));
            Image.Put(Prefix, indirect ? 0xD63F0100u : Bl(Prefix, Producer)); // blr x8 / bl Producer
            Image.Put(Prefix + 4, 0xAA0003F3u); // mov x19, x0
            BranchPc = Prefix + (kind == PrefixBranchKind.BCond ? 12UL : 8UL);
            if (kind == PrefixBranchKind.BCond) Image.Put(Prefix + 8, 0xF100001Fu); // cmp x0, #0
            ulong target = selfEdge ? Prefix : duplicateEdges ? BranchPc + 4 : Cold;
            Image.Put(BranchPc, PrefixConditional(kind, BranchPc, target));
            Image.Put(BranchPc + 4, B(BranchPc + 4, Body));
            Image.Put(Body, writeInside ? 0xAA1403F3u : 0xAA1303E0u); // mov x19,x20 / mov x0,x19
            Image.Put(WorkCall, Bl(WorkCall, Work));
            Image.Put(WorkCall + 4, B(WorkCall + 4, Exit));
            Image.Put(Cold, Bl(Cold, NullThrow));
            Image.Put(Exit, 0xD65F03C0u);
            Image.Put(Pad, 0x7100043Fu); // cmp w1,#1, kept beside the original selector branch
            Image.Put(Pad + 4, 0x54000001u | (((uint)((BadSelector - (Pad + 4)) >> 2) & 0x7FFFFu) << 5));
            Image.Put(Pad + 8, Bl(Pad + 8, BeginCatch));
            Image.Put(Pad + 12, 0xAA1303E0u); // mov x0,x19
            Image.Put(SinkCall, Bl(SinkCall, Sink));
            Image.Put(Pad + 20, Bl(Pad + 20, EndCatch));
            Image.Put(Pad + 24, B(Pad + 24, Exit));
            Image.Put(BadSelector, Bl(BadSelector, BadThrow));
            if (protectProducer)
            {
                Table.CallSites.Add(new(Root, Prefix, 0, 0, 0));
                Table.CallSites.Add(new(Prefix, Prefix + 4, Pad, 1, 1));
                Table.CallSites.Add(new(Prefix + 4, WorkCall, 0, 0, 0));
            }
            else Table.CallSites.Add(new(Root, WorkCall, 0, 0, 0));
            Table.CallSites.Add(new(WorkCall, WorkCall + 4, Pad, 1, 1));
            Table.CallSites.Add(new(WorkCall + 4, Cold, 0, 0, 0));
            Table.CallSites.Add(new(Cold, Cold + 4, Pad, 1, 1));
            Table.CallSites.Add(new(Cold + 4, 0x1900, 0, 0, 0));
        }

        private A64Lifter Lifter()
        {
            var lifter = new A64Lifter(new PrefixContext(Image));
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            typeof(A64Lifter).GetField("_beginCatch", flags)!.SetValue(lifter, BeginCatch);
            typeof(A64Lifter).GetField("_endCatch", flags)!.SetValue(lifter, EndCatch);
            return lifter;
        }

        internal bool Plan()
        {
            var lifter = Lifter();
            A64Cfg cfg = A64Cfg.Build(new PrefixContext(Image), Root, [Pad],
                Table.CallSites.SelectMany(site => new[] { site.Start, site.End }).Append(Root + 4),
                target => target == EndCatch);
            Check(cfg.Problems.Count == 0, "native exception-prefix fixture decodes completely");
            Function = new Function { Address = Root, End = 0x1900, Regs = RegisterModel.Arm64 };
            At = []; Raw = [];
            foreach (A64Block raw in cfg.Blocks)
            {
                var block = new Block { Id = Function.Blocks.Count, Start = raw.Start, End = raw.EndAddress };
                Function.Blocks.Add(block); At.Add(block.Start, block); Raw.Add(block, raw);
            }
            foreach (var (block, raw) in Raw)
            foreach (ulong target in raw.Successors)
            { block.Succs.Add(At[target]); At[target].Preds.Add(block); }
            const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
            typeof(A64Lifter).GetField("_fn", flags)!.SetValue(lifter, Function);
            bool planned = (bool)typeof(A64Lifter).GetMethod("PlanRegions", flags)!
                .Invoke(lifter, [Table, new List<ulong> { Pad }, Raw, At])!;
            Gates = (Dictionary<Block, int>)typeof(A64Lifter).GetField("_gates", flags)!.GetValue(lifter)!;
            Failure = (string?)typeof(A64Lifter).GetField("_ehFailure", flags)!.GetValue(lifter);
            return planned;
        }

        internal Function? Lift(bool withTable) => (Function?)typeof(A64Lifter)
            .GetMethod("LiftCore", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(Lifter(), [Root, withTable ? Table : null]);

        private sealed class PrefixContext(ProbeImage image) : ILiftContext
        {
            public NativeImage Image => image;
            public bool IsFunctionStart(ulong address) => address == Root || address >= 0x3000;
            public ulong NextFunctionStart(ulong address) => 0x1900;
            public bool IsNoReturn(ulong target) => target is NullThrow or BadThrow;
            public CallShape? ShapeOf(ulong target) => null;
        }
    }
}
