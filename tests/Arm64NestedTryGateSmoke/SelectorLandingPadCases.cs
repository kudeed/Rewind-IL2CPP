using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    private static void SelectorLandingPadCases()
    {
        int before = _checks, positive = 0, negative = 0, planned = 0, vectors = 0;
        foreach (var (wide, firstFall, secondFall, exceptionFirst) in new[]
        { (true,false,false,false), (false,false,false,true), (true,true,false,false), (false,false,true,true) })
        {
            var f = new SelectorScenario(wide, firstFall, secondFall, exceptionFirst);
            Check(f.Proven(), "complete native selector prefixes agree before any planner mutation"); positive++;
            foreach (long selector in new[] { 1L, 7L, int.MaxValue })
            foreach (ulong exception in new[] { 0UL, 1UL, 0x8000000000000000UL, ulong.MaxValue })
            {
                Check(f.Proven(selector), "positive bounded LSDA selectors retain exact full-register identity");
                Check(f.Values(f.Primary, exception, selector).SequenceEqual(f.Values(f.Other, exception, selector)),
                    "independent canonical ARM64 copy oracle preserves exception bits and all GP outputs"); vectors++;
            }
            uint[] originalCalls = f.CallPcs.Select(pc => f.F.Image.U32(pc)).ToArray();
            Check(f.F.Plan(), "real A64Cfg and PlanRegions accept the complete equivalent prefixes: " + f.F.Failure);
            WellFormed(f.F); planned++;
            Check(f.F.Gates.Count == 1 && f.F.Function.TryRegions.Count == 1,
                "both original landing pads belong to one actual reconstructed region");
            Check(f.CallPcs.Select(pc => f.F.Image.U32(pc)).SequenceEqual(originalCalls) &&
                f.CallPcs.All(pc => f.F.Function.Blocks.Any(block => block.Start <= pc && pc < block.End)),
                "all original protected Work and shared Begin/EndCatch call PCs remain in the planned function");
            Check(f.F.Function.Entry.Succs.Any(), "ordinary entry remains connected to the native protected body");
        }
        var convergedStub = new SelectorScenario(stubPredecessor: true);
        Check(convergedStub.Proven(), "registered B-only LSDA landing-pad stubs may converge on the proven shared handler");
        positive++;

        foreach (long selector in new[] { long.MinValue, -1L, 0L, (long)int.MaxValue + 1, 0x100000001L, long.MaxValue })
        {
            var f = new SelectorScenario(); Check(f.Proven(), "selector policy negative has a valid native baseline");
            Check(!f.Proven(selector), "unknown, cleanup, negative or out-of-range selector is not a W/X equivalence witness"); negative++;
        }
        foreach (var (name, mutate) in SelectorMutations())
        {
            var f = new SelectorScenario(); Check(f.Proven(), name + ": unchanged complete native/CFG baseline passes");
            mutate(f); Check(!f.Proven(), name + ": exact native or definition closure is refused"); negative++;
        }
        foreach (var (name, mutate) in new (string, Action<SelectorScenario>)[]
        {
            ("ordinary code enters an exception prefix", f => f.F.Image.Put(Fixture.Root + 4, B(Fixture.Root + 4, f.Primary.Start))),
            ("ordinary code enters the middle of a prefix", f => f.F.Image.Put(Fixture.Root + 4, B(Fixture.Root + 4, f.Other.Start + 4))),
            ("one pad actually overwrites x1 before copying it", f => f.F.Image.Put(f.OtherExceptionPc, SelectorMove(1,0,true))),
            ("different real clause values remain incompatible", f => f.F.Table.CallSites[1] = f.F.Table.CallSites[1] with { Filter = 2 }),
        })
        {
            var f = new SelectorScenario(); Check(f.F.Plan(), name + ": real planner baseline accepts");
            mutate(f); Check(!f.F.Plan(), name + ": fresh full planner still rejects"); negative++;
        }
        Console.WriteLine($"LANDING_PAD_SELECTOR_PASS positive={positive} negative={negative} planned={planned} value_vectors={vectors} checks={_checks - before}");
    }

    private static uint SelectorMove(int destination, int source, bool wide) =>
        (wide ? 0xAA0003E0u : 0x2A0003E0u) | (uint)source << 16 | (uint)destination;

    private static IEnumerable<(string, Action<SelectorScenario>)> SelectorMutations()
    {
        yield return ("selector source is a real different GP value", f => f.Patch(f.OtherSelectorPc, SelectorMove(19,2,false)));
        yield return ("copy to x1 changes the selector seed", f => f.Patch(f.OtherExceptionPc, SelectorMove(1,0,true)));
        yield return ("truncated exception pointer is not an equivalent definition", f => f.Patch(f.OtherExceptionPc, SelectorMove(20,0,false)));
        yield return ("extra definition replaces the original exception copy", f => f.Patch(f.OtherExceptionPc, SelectorMove(21,0,true)));
        yield return ("different immutable source is still a different definition", f => f.Patch(f.OtherExceptionPc, SelectorMove(20,31,true)));
        yield return ("duplicate selector output overwrites its first definition", f => f.Patch(f.OtherExceptionPc, SelectorMove(19,1,false)));
        yield return ("shifted ORR is not a canonical move", f => f.Patch(f.OtherSelectorPc, 0x2A0107F3));
        yield return ("setting flags is outside pure selector copies", f => f.Patch(f.OtherExceptionPc, 0xEA0003F4));
        yield return ("memory load is retained outside this rule", f => f.Patch(f.OtherExceptionPc, 0xF9400014));
        yield return ("memory store is retained outside this rule", f => f.Patch(f.OtherExceptionPc, 0xF90007E0));
        yield return ("effectful call in a private prefix is never dropped", f => f.Patch(f.OtherExceptionPc, Bl(f.OtherExceptionPc, 0x3020)));
        yield return ("branch before the end of the prefix is not linear", f => f.Patch(f.OtherExceptionPc, B(f.OtherExceptionPc, f.Exit.Start)));
        yield return ("different physical branch target cannot borrow cached successors", f => f.Patch(f.Other.End - 4, B(f.Other.End - 4, Fixture.Exit)));
        yield return ("decoded Is64 cannot disagree with the original word", f =>
        {
            int at = f.Raw[f.Other].Instructions.FindIndex(i => i.Address == f.OtherSelectorPc);
            f.Raw[f.Other].Instructions[at] = f.Raw[f.Other].Instructions[at] with { Is64 = true };
        });
        yield return ("changed raw code cannot hide behind the earlier decode", f => f.Patch(f.OtherExceptionPc, 0xD503201F, refresh: false));
        yield return ("complete external native branch enters a prefix", f => f.Patch(Fixture.Root + 4, B(Fixture.Root + 4, f.Other.Start)));
        yield return ("complete external native branch enters a prefix middle", f => f.Patch(Fixture.Root + 4, B(Fixture.Root + 4, f.Other.Start + 4)));
        yield return ("external fallthrough cannot hide behind a cached B successor", f => f.Patch(Fixture.Root + 4, 0xD503201F));
        yield return ("raw successor can expose an otherwise omitted ordinary entry", f => f.Raw[f.Function.Entry].Successors.Add(f.Primary.Start));
        yield return ("ordinary predecessor enters the main prefix", f => f.Primary.Preds.Add(f.Function.Entry));
        yield return ("ordinary predecessor enters the other prefix", f => f.Other.Preds.Add(f.Function.Entry));
        yield return ("prefix itself cannot be ordinary function entry", f =>
        { f.Function.Blocks.Remove(f.Primary); f.Function.Blocks.Insert(0, f.Primary); });
        yield return ("empty function has no valid landing entry", f => f.Function.Blocks.Clear());
        yield return ("main private region contains another block", f => f.PrimaryOwn.Add(f.Exit));
        yield return ("other private region contains an additional block", f =>
        { f.OtherReach.Add(f.Function.Entry); f.PrimaryReach.Remove(f.Function.Entry); });
        yield return ("different actual CFG exit", f => f.Other.Succs[0] = f.At[Fixture.Exit]);
        yield return ("shared exit omits an incoming edge", f => f.Exit.Preds.Remove(f.Other));
        yield return ("loop does not establish a one-way prefix exit", f =>
        { f.Primary.Succs[0] = f.Primary; f.Other.Succs[0] = f.Primary; });
        yield return ("physical block end changes", f => f.Other.End += 4);
        yield return ("native function extent no longer contains the complete body", f => f.Function.End = f.Other.End - 4);
        yield return ("writable overlapping code does not establish a native witness", f =>
            f.F.Image.Sections.Add(new ImageSection("alias", Fixture.Root, 0x900, SectionFlags.Read | SectionFlags.Write)));
    }

    private sealed class SelectorScenario
    {
        internal readonly Fixture F = new(1, false);
        internal readonly Function Function = new() { Address = Fixture.Root, End = 0x1900, Regs = RegisterModel.Arm64 };
        internal readonly Dictionary<Block, A64Block> Raw = [];
        internal readonly Dictionary<ulong, Block> At = [];
        internal readonly Block Primary, Other, Exit;
        internal readonly HashSet<Block> PrimaryOwn, OtherReach, PrimaryReach;
        internal readonly ulong PrimarySelectorPc, OtherSelectorPc, OtherExceptionPc;
        internal readonly uint Expected;
        internal readonly A64Instruction Actual;
        internal readonly ulong[] CallPcs;

        internal SelectorScenario(bool primaryWide = true, bool primaryFall = false,
            bool otherFall = false, bool exceptionFirst = false, bool stackSpill = false,
            bool stubPredecessor = false)
        {
            const ulong first = 0x1800;
            ulong shared = primaryFall ? 0x1808UL : 0x1840UL, second = otherFall ? shared - 8 : 0x1820UL;
            F.Pads.Add(second); F.Table.CallSites[1] = F.Table.CallSites[1] with { LandingPad = second };
            PrimarySelectorPc = first + (exceptionFirst ? 4UL : 0UL);
            OtherSelectorPc = second + (exceptionFirst ? 0UL : 4UL);
            OtherExceptionPc = second + (exceptionFirst ? 4UL : 0UL);
            F.Image.Put(first + (exceptionFirst ? 0UL : 4UL), stackSpill ? 0xF90007E0u : SelectorMove(20,0,true));
            F.Image.Put(PrimarySelectorPc, SelectorMove(19,1,primaryWide));
            F.Image.Put(OtherExceptionPc, stackSpill ? 0xF90007E0u : SelectorMove(20,0,true));
            F.Image.Put(OtherSelectorPc, SelectorMove(19,1,!primaryWide));
            if (!primaryFall) F.Image.Put(first + 8, B(first + 8, shared));
            if (!otherFall) F.Image.Put(second + 8, B(second + 8, shared));
            F.Image.Put(shared, Bl(shared, 0x3000)); F.Image.Put(shared + 4, Bl(shared + 4, 0x3010));
            F.Image.Put(shared + 8, B(shared + 8, Fixture.Exit));
            CallPcs = [Fixture.Left(0), Fixture.Left(0) + 0x20, shared, shared + 4];
            var cfg = A64Cfg.Build(new ProbeContext(F.Image), Fixture.Root, F.Pads,
                F.Table.CallSites.SelectMany(site => new[] { site.Start, site.End }).Append(Fixture.Entry), target => target == 0x3010);
            Check(cfg.Problems.Count == 0, "complete selector fixture decodes its real native CFG");
            foreach (A64Block original in cfg.Blocks)
            {
                var block = new Block { Id = Function.Blocks.Count, Start = original.Start, End = original.EndAddress };
                Function.Blocks.Add(block); At.Add(block.Start, block); Raw.Add(block, original);
            }
            foreach (var (block, native) in Raw)
            foreach (ulong target in native.Successors)
            { block.Succs.Add(At[target]); At[target].Preds.Add(block); }
            Primary = At[first]; Other = At[second]; Exit = At[shared];
            if (stubPredecessor)
            {
                ulong stub = 0x17F0, outerStub = 0x17E0;
                F.Image.Put(stub, B(stub, Primary.Start));
                F.Image.Put(outerStub, B(outerStub, stub));
                F.Table.CallSites.Add(F.Table.CallSites[0] with { LandingPad = stub });
                F.Table.CallSites.Add(F.Table.CallSites[0] with { LandingPad = outerStub });
                var stubBlock = new Block { Id = Function.Blocks.Count, Start = stub, End = stub + 4 };
                var outerBlock = new Block { Id = Function.Blocks.Count + 1, Start = outerStub, End = outerStub + 4 };
                Function.Blocks.Add(stubBlock); At.Add(stub, stubBlock);
                Function.Blocks.Add(outerBlock); At.Add(outerStub, outerBlock);
                stubBlock.Succs.Add(Primary); Primary.Preds.Add(stubBlock);
                outerBlock.Succs.Add(stubBlock); stubBlock.Preds.Add(outerBlock);
                Raw.Add(stubBlock, new A64Block { Start = stub, Instructions = [A64Decoder.Decode(F.Image.U32(stub), stub)],
                    End = BlockEnd.Jump, Successors = [Primary.Start] });
                Raw.Add(outerBlock, new A64Block { Start = outerStub, Instructions = [A64Decoder.Decode(F.Image.U32(outerStub), outerStub)],
                    End = BlockEnd.Jump, Successors = [stub] });
            }
            PrimaryReach = Reach(Primary); OtherReach = Reach(Other);
            PrimaryOwn = PrimaryReach.Where(block => !OtherReach.Contains(block)).ToHashSet();
            Expected = Raw[Primary].Instructions.Single(i => i.Address == PrimarySelectorPc).Word;
            Actual = Raw[Other].Instructions.Single(i => i.Address == OtherSelectorPc);
        }
        internal bool Proven(long selector = 1)
        {
            Type proof = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Arm64.Arm64LandingPadSelectorSetup")!;
            return (bool)proof.GetMethod("Equivalent", BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null,
                [F.Image, Function, selector, 19, Expected, Actual, Primary, PrimaryOwn, Other, OtherReach, PrimaryReach,
                    F.Table.CallSites.Select(site => site.LandingPad).ToHashSet(), Raw])!;
        }
        internal void Patch(ulong pc, uint word, bool refresh = true)
        {
            F.Image.Put(pc, word);
            if (!refresh) return;
            foreach (A64Block block in Raw.Values)
            {
                int index = block.Instructions.FindIndex(instruction => instruction.Address == pc);
                if (index >= 0) block.Instructions[index] = A64Decoder.Decode(word, pc);
            }
        }
        internal ulong[] Values(Block block, ulong exception, long selector)
        {
            ulong[] gp = Enumerable.Range(0,32).Select(i => 0x9E3779B900000000UL + (uint)i).ToArray();
            gp[0] = exception; gp[1] = (ulong)selector; gp[31] = 0;
            foreach (A64Instruction instruction in Raw[block].Instructions)
            {
                if (instruction.Op != A64Op.Orr) continue;
                uint word = instruction.Word; int to = (int)(word & 31), from = (int)((word >> 16) & 31);
                gp[to] = (word & 0x80000000) != 0 ? gp[from] : (uint)gp[from];
            }
            return gp;
        }
        private static HashSet<Block> Reach(Block entry)
        {
            var result = new HashSet<Block>(); var stack = new Stack<Block>(); stack.Push(entry);
            while (stack.TryPop(out Block? block))
            { if (!result.Add(block)) continue; foreach (Block next in block.Succs) stack.Push(next); }
            return result;
        }
    }
}
