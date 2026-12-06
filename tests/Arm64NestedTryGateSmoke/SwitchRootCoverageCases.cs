using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    private static void AllLsdaSwitchLayoutCoverage()
    {
        int before = _checks, positive = 0, negative = 0, fullLifts = 0;
        foreach (var (id, entries, copyFirst) in new (string, byte[], bool)[]
        {
            ("06001BF8", [0x00, 0x3f, 0x13, 0x1b, 0x0b], false),
            ("06002366", [0x00, 0x90, 0x48, 0x6c, 0x24], false),
            ("0600219C", [0x00, 0x68, 0x56, 0x5c, 0x50, 0x6e, 0x77, 0x62], false),
            ("duplicate-cases-copy-before-page", [0, 3, 3, 9], true),
        })
        {
            var s = new SwitchRootFixture(entries, copyFirst);
            Function? full = s.F.Lift(); fullLifts++;
            RootCoverageAccepted(s.F, full);
            Check(s.F.Managed.Blocks.Single(b => b.EndAddress == SwitchRootFixture.Jump + 4)
                      .Successors.SequenceEqual(s.Targets), id + ": original CFG reads exact ordered table entries");
            Node[] switches = full!.Blocks.SelectMany(b => b.Nodes)
                .Where(n => !n.Dead && n.Op == Op.Switch && n.Addr == SwitchRootFixture.Jump).ToArray();
            Check(switches.Length == 1 && switches[0].Block!.Succs.Select(b => b.Start).SequenceEqual(s.Targets),
                id + ": real LiftCore preserves switch order and duplicate native edges through the complete-root mapper");
            Check(full.Blocks.SelectMany(b => b.Nodes).Any(n => n.Addr == SwitchRootFixture.Compare + 4 && n.Op == Op.Store) &&
                  full.Blocks.SelectMany(b => b.Nodes).Any(n => n.Addr == SwitchRootFixture.Compare + 8 && n.Op == Op.Store),
                id + ": original flag-transparent stores between CMP and B.HI remain lifted effects");
            Check(s.Bytes().SequenceEqual(entries), id + ": original read-only table bytes are never rewritten");
            positive++;
        }

        // Exactly the former failure: every old block start is passed back for
        // subdivision. These cuts must not become exceptional/control entries.
        var partitioned = new SwitchRootFixture([0, 3, 3, 9]);
        ulong[] cuts = Enumerable.Range(1, (int)((SwitchRootFixture.Jump - SwitchRootFixture.Compare) / 4))
            .Select(i => SwitchRootFixture.Compare + (ulong)i * 4).ToArray();
        A64Cfg split = partitioned.LayoutCfg(cuts, managedRoots: true);
        Check(split.Problems.Count == 0 && split.Blocks.Single(b => b.EndAddress == SwitchRootFixture.Jump + 4)
                  .Successors.SequenceEqual(partitioned.Targets),
            "layout-only cuts at guard fall-through and every dispatch instruction keep the freshly proven switch");
        var subdivided = new SwitchRootGraph(partitioned, split);
        Check(subdivided.Current(out _), "all exact partitioned original raw/IR blocks are covered by the complete native graph");
        positive++;

        foreach (ulong entry in new[] { SwitchRootFixture.Guard, SwitchRootFixture.Guard + 4,
                     SwitchRootFixture.Jump - 8, SwitchRootFixture.Jump })
        {
            var s = new SwitchRootFixture([0, 3, 6, 9]);
            s.F.F.Table.CallSites.Add(new CallSite(s.F.CleanupRoots[0] + 4, s.F.CleanupRoots[0] + 8, entry, 0, 0));
            Function? full = s.F.Lift(); fullLifts++;
            Check(full == null && s.F.Failure!.Contains("subdivision-map", StringComparison.Ordinal),
                "a genuine LSDA entry inside CMP..BR still invalidates the copied-index bound at the real LiftCore preflight");
            Check(s.F.Decided.Count == 0 && s.F.Gates.Count == 0 && s.F.Actual.TryRegions.Count == 0 &&
                  s.F.Actual.Blocks.All(b => b.Nodes.Count == 0),
                "a missing compare proof refuses before projection, managed catch insertion or SSA");
            foreach (A64Block raw in s.F.Managed.Blocks)
            {
                Block actual = s.F.Actual.Blocks.Single(b => b.Start == raw.Start);
                Check(actual.End == raw.EndAddress && actual.Succs.Select(b => b.Start).SequenceEqual(raw.Successors),
                    "failed full lift leaves every original raw/IR edge and boundary intact");
            }
            s.F.CheckBytes(); negative++;

            // The old public API and genuine proof leaders retain their strict
            // meaning, even when the same address is also a layout-only cut.
            var boundary = new SwitchRootFixture([0, 3, 6, 9]);
            A64Cfg publicCfg = A64Cfg.Build(boundary.F.Context, Fixture.Root, boundary.Roots,
                boundary.ProofLeaders.Append(entry));
            A64Cfg mixed = boundary.LayoutCfg([entry], boundary.ProofLeaders.Append(entry));
            Check(!publicCfg.Blocks.Any(b => b.End == BlockEnd.Switch && b.EndAddress == SwitchRootFixture.Jump + 4) &&
                  !mixed.Blocks.Any(b => b.End == BlockEnd.Switch && b.EndAddress == SwitchRootFixture.Jump + 4),
                "a genuine external proof boundary is never downgraded to layout-only evidence");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<SwitchRootFixture, SwitchRootGraph>)[]
        {
            ("current table target changes", (s, _) => s.Byte(SwitchRootFixture.Data + 1, 9)),
            ("table becomes writable", (s, _) => s.F.F.Image.Sections[1] =
                new ImageSection(".rodata", 0x1C00, 0x40, SectionFlags.Read | SectionFlags.Write)),
            ("native function bound changes", (s, _) => s.F.F.Image.FunctionTable[0] =
                new FunctionRange(Fixture.Root, SwitchRootFixture.Jump, 0)),
            ("original native compare changes", (s, _) => s.F.Put(SwitchRootFixture.Compare, 0x7100091F)),
            ("future native predecessor bypasses compare", (s, _) => s.F.Put(0x16F0, B(0x16F0, SwitchRootFixture.Guard + 4))),
            ("second indirect branch has unproved incoming edges", (s, _) => s.F.Put(0x16F0, 0xD61F0180)),
            ("raw and IR switch edges are forged together", (_, g) =>
            {
                Block block = g.Function.Blocks.Single(b => b.End == SwitchRootFixture.Jump + 4);
                A64Block raw = g.Raw[block];
                (raw.Successors[0], raw.Successors[1]) = (raw.Successors[1], raw.Successors[0]);
                (block.Succs[0], block.Succs[1]) = (block.Succs[1], block.Succs[0]);
            }),
        })
        {
            var s = new SwitchRootFixture([0, 3, 6, 9]);
            var graph = new SwitchRootGraph(s, s.ManagedCfg());
            Check(graph.Current(out _), name + ": starts from a live current native/IR mapping proof");
            mutate(s, graph);
            var edges = graph.Function.Blocks.Select(b => b.Succs.ToArray()).ToArray();
            Check(!graph.Current(out string? reason) && reason != null,
                name + ": original bytes, exact table/bounds and native successors are re-proved, not borrowed from cached raw edges");
            Check(graph.Function.Blocks.Select((b, i) => b.Succs.SequenceEqual(edges[i])).All(value => value),
                name + ": a stale proof never mutates original IR edges");
            negative++;
        }
        Console.WriteLine($"ALL_LSDA_SWITCH_LAYOUT_PASS positive={positive} negative={negative} full_lifts={fullLifts} " +
            $"checks={_checks - before} original_model_loads=0 original_recoveries=0");
    }

    private sealed class SwitchRootFixture
    {
        internal const ulong Compare = 0x11D4, Guard = 0x11E0, Jump = 0x11FC,
            Basis = 0x1200, Default = 0x1600, Data = 0x1C01;
        internal readonly RootCoverageFixture F = new(21, true, 1);
        internal readonly byte[] Entries;
        internal ulong[] Targets => Entries.Select(offset => Basis + ((ulong)offset << 2)).ToArray();
        internal ulong[] Roots => F.F.Table.CallSites.Where(site => site.LandingPad != 0)
            .Select(site => site.LandingPad).Distinct().ToArray();
        internal ulong[] ProofLeaders => F.F.Table.CallSites.SelectMany(site => new[] { site.Start, site.End }).ToArray();

        internal SwitchRootFixture(byte[] entries, bool copyFirst = false)
        {
            Entries = entries;
            F.F.Image.Sections[0] = new ImageSection(".text", Fixture.Root, 0x900, SectionFlags.Read | SectionFlags.Execute);
            F.F.Image.Sections.Add(new ImageSection(".rodata", 0x1C00, 0x40, SectionFlags.Read));
            F.F.Image.FunctionTable.Add(new FunctionRange(Fixture.Root, 0x1900, 0));
            for (ulong pc = Fixture.Root; pc < 0x1900; pc += 4)
                if (F.F.Image.U32(pc) == 0) F.Put(pc, 0xD503201F); // explicit code padding for the complete-function proof
            byte source = copyFirst ? (byte)9 : (byte)8;
            F.Put(Fixture.Root, 0x2A0003E0u | source); // mov wSource,w0
            F.Put(Fixture.Root + 4, B(Fixture.Root + 4, Compare));
            F.Put(Compare, 0x7100001Fu | ((uint)(entries.Length - 1) << 10) | ((uint)source << 5));
            F.Put(Compare + 4, 0xA90253FF); // original stp xzr,x20,[sp,#32]
            F.Put(Compare + 8, 0xF9001BF3); // original str x19,[sp,#48]
            F.Put(Guard, FlowBranch(Guard, Default, 8));
            ulong page = copyFirst ? Jump - 20 : Jump - 24, copy = copyFirst ? Jump - 24 : Jump - 20;
            F.Put(page, Address(page, 9, Data & ~4095UL, true));
            F.Put(copy, 0x2A0003E8u | ((uint)source << 16));
            F.Put(Jump - 16, 0x91000000u | ((uint)(Data & 4095) << 10) | (9u << 5) | 9u);
            F.Put(Jump - 12, Address(Jump - 12, 10, Basis, false));
            F.Put(Jump - 8, 0x3868692B);
            F.Put(Jump - 4, 0x8B0B094A);
            F.Put(Jump, 0xD61F0140);
            for (int i = 0; i < entries.Length; i++) Byte(Data + (ulong)i, entries[i]);
            foreach (ulong target in Targets.Distinct()) F.Put(target, B(target, Fixture.Entry));
            F.Put(Default, B(Default, Fixture.Entry));
        }

        internal void Byte(ulong pc, byte value)
        {
            ulong aligned = pc & ~3UL; int shift = checked((int)((pc & 3) * 8));
            F.Put(aligned, (F.F.Image.U32(aligned) & ~(255u << shift)) | ((uint)value << shift));
        }
        internal byte[] Bytes() => Enumerable.Range(0, Entries.Length).Select(i => F.F.Image.U8(Data + (ulong)i)).ToArray();
        internal A64Cfg ManagedCfg() => A64Cfg.Build(F.Context, Fixture.Root,
            F.F.Table.CallSites.Where(site => site.Catches).Select(site => site.LandingPad).Distinct(),
            ProofLeaders, target => target == RootCoverageFixture.EndCatch);
        internal A64Cfg LayoutCfg(IEnumerable<ulong> layout, IEnumerable<ulong>? proof = null, bool managedRoots = false) =>
            (A64Cfg)typeof(A64Cfg).GetMethod("BuildWithLayoutLeaders", BindingFlags.Static | BindingFlags.NonPublic)!
                .Invoke(null, [F.Context, Fixture.Root,
                    managedRoots ? F.F.Table.CallSites.Where(site => site.Catches).Select(site => site.LandingPad).Distinct().ToArray() : Roots,
                    proof ?? ProofLeaders, layout])!;

        private static uint Address(ulong pc, byte register, ulong target, bool page)
        {
            long distance = page ? ((long)target - (long)(pc & ~4095UL)) >> 12 : (long)target - (long)pc;
            uint value = (uint)distance & 0x1FFFFFu;
            return (page ? 0x90000000u : 0x10000000u) | ((value & 3) << 29) | ((value >> 2) << 5) | register;
        }
    }

    private sealed class SwitchRootGraph
    {
        private readonly SwitchRootFixture _fixture;
        internal readonly Function Function = new() { Address = Fixture.Root, End = 0x1900, Regs = RegisterModel.Arm64 };
        internal readonly Dictionary<Block, A64Block> Raw = [];
        private readonly Dictionary<ulong, Block> _at = [];
        internal SwitchRootGraph(SwitchRootFixture fixture, A64Cfg cfg)
        {
            _fixture = fixture;
            Check(cfg.Problems.Count == 0 && cfg.Blocks.Any(b => b.End == BlockEnd.Switch), "initial exact native switch exists");
            foreach (A64Block raw in cfg.Blocks)
            {
                var block = new Block { Id = Function.Blocks.Count, Start = raw.Start, End = raw.EndAddress };
                Function.Blocks.Add(block); _at.Add(block.Start, block); Raw.Add(block, raw);
            }
            foreach (var (block, raw) in Raw)
                foreach (ulong successor in raw.Successors)
                { block.Succs.Add(_at[successor]); _at[successor].Preds.Add(block); }
        }
        internal bool Current(out string? failure)
        {
            MethodInfo method = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Arm64.Arm64LandingPadSelectorFlow", true)!
                .GetMethod("CanPlanCompleteRoots", BindingFlags.Static | BindingFlags.NonPublic)!;
            object?[] args = [_fixture.F.Context, Function, _fixture.F.F.Table, Raw, _at, null];
            bool result = (bool)method.Invoke(null, args)!;
            failure = (string?)args[^1];
            return result;
        }
    }
}
