using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static partial class Program
{
    private static void SelectorFlowCases()
    {
        int before = _checks, positive = 0, negative = 0, planned = 0;
        foreach (bool wide in new[] { false, true })
        foreach (byte register in new byte[] { 19, 22, 28, 29 })
        {
            var sample = new SelectorFlowScenario(register, wide);
            Check(sample.Fold() == 1 && sample.At[sample.ComparePc].Succs.Single().Start == sample.Good,
                "known LSDA clause survives a call in its exact callee-saved register");
            Check(sample.F.Image.U32(sample.Cleanup) == Bl(sample.Cleanup, 0x3010) &&
                  sample.Function.Blocks.Any(b => b.Start <= sample.Cleanup && sample.Cleanup < b.End),
                "selector proof retains the preceding cleanup call and its original native bytes");
            Check(sample.F.Plan(), "real planner accepts distinct selector-pruned handlers: " + sample.F.Failure);
            Check(sample.F.Function.TryRegions.Count == 2 && sample.F.Gates.Count == 2 &&
                  sample.F.At[Fixture.Left(0)].Scope != sample.F.At[Fixture.Left(0) + 0x20].Scope,
                "original two protected calls keep separate catch owners instead of merging on the impossible branch");
            Check(sample.F.Function.Blocks.Any(b => b.Start <= sample.Cleanup && sample.Cleanup < b.End),
                "complete PlanRegions retains the cleanup prefix after partitioning");
            PrefixGraph(sample.F.Function);
            positive++; planned++;
        }
        foreach (long selector in new[] { 2L, 0xFFFFFFFFL, 0x100000001L })
        {
            var sample = new SelectorFlowScenario(selector: selector);
            Check(sample.Fold() == 1, $"positive clause 0x{selector:X} equality uses architectural W-register width");
            bool unequal = unchecked((uint)selector) != 1;
            Check(sample.At[sample.ComparePc].Succs.Single().Start == (unequal ? sample.Bad : sample.Good),
                "independent W-register equality oracle selects the exact original successor");
            positive++;
        }
        // An LSDA negative filter is an exception specification, not a known
        // catch selector. Exercise the W sign bit with a positive 0xFFFFFFFF
        // clause above; a real negative-filter root must remain unknown here.
        var negativeSpecification = new SelectorFlowScenario(selector: -1);
        Check(!negativeSpecification.F.Table.CallSites[1].Catches && negativeSpecification.Fold() == 0,
            "negative LSDA exception specification cannot seed a catch-selector proof");
        negative++;
        var wideClause = new SelectorFlowScenario(selector: 0x100000001L);
        Check(wideClause.F.Plan() && wideClause.F.At[wideClause.ComparePc].Succs.Single().Start == wideClause.Good &&
              wideClause.F.Function.TryRegions.Count == 2,
            "complete PlanRegions uses W-width equality rather than an earlier untruncated prefix guess");
        planned++;
        var ordinaryMerge = new SelectorFlowScenario();
        ordinaryMerge.Put(Fixture.Root + 4, B(Fixture.Root + 4, ordinaryMerge.ComparePc));
        CheckRetainedSelectorEntry(ordinaryMerge, "ordinary incoming edge");
        negative++;
        var handlerContinuation = new SelectorFlowScenario();
        handlerContinuation.Put(handlerContinuation.Bad + 8,
            B(handlerContinuation.Bad + 8, handlerContinuation.ComparePc));
        CheckRetainedSelectorEntry(handlerContinuation, "retained primary handler continuation");
        negative++;
        foreach (var (word, op) in new (uint, A64Op)[]
        {
            (0xC8B67C83u,A64Op.Cas), (0x48367C82u,A64Op.Casp),
            (0xC87F5883u,A64Op.Ldxp), (0xC87FD883u,A64Op.Ldaxp)
        })
        {
            var sample = new SelectorFlowScenario();
            A64Instruction decoded = A64Decoder.Decode(word,sample.ComparePc);
            Check(decoded.Op == op && decoded.Rn == 4 &&
                  (op is A64Op.Cas or A64Op.Casp ? decoded.Ra == 22 : decoded.Imm2 == 22),
                "real atomic decoder exposes the extra destination that can replace x22");
            sample.Put(sample.ComparePc,word);
            sample.Put(sample.ComparePc + 4,0x52800028);
            sample.Put(sample.ComparePc + 8,0x6B0802DF);
            sample.Put(sample.ComparePc + 12,FlowBranch(sample.ComparePc + 12,sample.Bad,1));
            Check(sample.Fold() == 0,"atomic or paired write cannot preserve a stale selector constant");
            negative++;
        }
        var conflictingCleanup = new SelectorFlowScenario(selector: 2);
        // Both pads enter the same clause so this reaches the cleanup-effect
        // guard, rather than the earlier different-clause grouping refusal.
        conflictingCleanup.F.Table.CallSites[0] = conflictingCleanup.F.Table.CallSites[0] with { Filter = 2 };
        Check(!conflictingCleanup.F.Plan() && conflictingCleanup.F.Failure!.Contains("unproved effects"),
            "a newly settled selector never authorizes dropping a different cleanup call into a shared handler");
        negative++;

        foreach (byte register in new byte[] { 8, 18, 30 })
        {
            var sample = new SelectorFlowScenario(register, constantRegister: 9);
            Check(sample.Fold() == 0, "a call really clobbers the volatile selector copy");
            negative++;
        }
        foreach (var (label, change) in new (string, Action<SelectorFlowScenario>)[]
        {
            ("unknown reload replaces saved selector", s => s.Put(s.ComparePc, 0xF94002F6)),
            ("shifted register compare is outside the proof", s => s.Put(s.ComparePc + 4, 0x6B0806DF)),
            ("unsupported branch condition", s => s.Put(s.Branch, FlowBranch(s.Branch, s.Bad, 12))),
            ("ordinary entry reaches the comparison", s => s.Put(Fixture.Root + 4, B(Fixture.Root + 4, s.ComparePc))),
            ("loop changes the selector before reentry", s =>
                { s.Put(s.Bad, 0xD2800041); s.Put(s.Bad + 4, B(s.Bad + 4, s.Other)); }),
            ("conflicting LSDA seeds", s =>
                s.F.Table.CallSites.Add(s.F.Table.CallSites[1] with { Filter = 2 })),
            ("cleanup-only landing input has no known selector", s =>
                s.F.Table.CallSites.Add(new CallSite(Fixture.Root, Fixture.Root + 4, s.Other, 0, 0))),
            ("a write to NZCV replaces the comparison flags", s =>
                { s.Put(s.Branch, 0xD51B4202); s.Put(s.Branch + 4, FlowBranch(s.Branch + 4, s.Bad, 1)); }),
            ("a call between comparison and branch kills flags", s =>
                { s.Put(s.Branch, Bl(s.Branch, 0x3020)); s.Put(s.Branch + 4, FlowBranch(s.Branch + 4, s.Bad, 1)); }),
        })
        {
            var sample = new SelectorFlowScenario();
            change(sample);
            Check(sample.Fold() == 0, label + ": no selector edge is removed");
            negative++;
        }
        foreach (var (label, change) in new (string, Action<SelectorFlowScenario>)[]
        {
            ("native bytes changed after decode", s => s.Put(s.Other, SelectorMove(22,2,true))),
            ("decoded register changed", s =>
                { var raw = s.Raw[s.At[s.Other]]; raw.Instructions[0] = raw.Instructions[0] with { Rm = 2 }; }),
            ("stale successor list", s => s.At[s.ComparePc].Succs.Reverse()),
            ("stale predecessor list", s => s.At[s.Good].Preds.Clear()),
            ("raw and IR both omit the same native alternative", s =>
            {
                Block block = s.At[s.ComparePc];
                foreach (Block old in block.Succs) old.Preds.Remove(block);
                block.Succs.Clear();
                block.Succs.Add(s.At[s.Good]);
                s.At[s.Good].Preds.Add(block);
                s.Raw[block].Successors = [s.Good];
                s.Raw[block].End = BlockEnd.Jump;
            }),
            ("raw and IR both redirect an original direct jump", s =>
            {
                Block block = s.At[Fixture.Root];
                foreach (Block old in block.Succs) old.Preds.Remove(block);
                block.Succs.Clear();
                block.Succs.Add(s.At[s.ComparePc]);
                s.At[s.ComparePc].Preds.Add(block);
                s.Raw[block].Successors = [s.ComparePc];
                s.Raw[block].End = BlockEnd.Jump;
            }),
            ("writable overlapping native section", s =>
                s.F.Image.Sections.Add(new ImageSection("alias", Fixture.Root, 0x900, SectionFlags.Read | SectionFlags.Write))),
        })
        {
            var sample = new SelectorFlowScenario();
            sample.Decode();
            change(sample);
            Check(sample.Fold(decode: false) == 0, label + ": exact code and CFG witness rejects staleness");
            negative++;
        }
        Console.WriteLine($"LANDING_PAD_SELECTOR_FLOW_PASS positive={positive} negative={negative} planned={planned} checks={_checks - before}");
    }

    private static void CheckRetainedSelectorEntry(SelectorFlowScenario sample, string label)
    {
        bool accepted = sample.F.Plan();
        Check(!accepted, label + ": PlanRegions must refuse secondary-prefix deletion; actual=" + sample.F.Failure);
        Check(sample.F.At[sample.ComparePc].Succs.Count == 2 &&
              sample.F.At[sample.ComparePc].Succs.Any(block => block.Start == sample.Good) &&
              sample.F.At[sample.ComparePc].Succs.Any(block => block.Start == sample.Bad),
            label + ": both original selector edges remain; actual=" + sample.F.Failure);
        Check(sample.F.Failure == "a secondary landing pad prefix is also reached by retained control flow",
            label + ": the complete retained-entry preflight must precede effect proof; actual=" + sample.F.Failure);
        Check(sample.F.Function.Blocks.Any(block => block.Start <= sample.Cleanup && sample.Cleanup < block.End) &&
              sample.F.Image.U32(sample.Cleanup) == Bl(sample.Cleanup, 0x3010) &&
              sample.F.Image.U32(sample.Branch) == FlowBranch(sample.Branch, sample.Bad, 1),
            label + ": the original cleanup call and conditional branch remain in the refused graph");
        PrefixGraph(sample.F.Function);
    }

    private static uint FlowBranch(ulong pc, ulong to, byte condition) =>
        0x54000000u | (((uint)(((long)to - (long)pc) >> 2) & 0x7FFFFu) << 5) | condition;

    private sealed class SelectorFlowScenario
    {
        internal readonly Fixture F = new(1, false);
        internal const ulong OtherPad = 0x1820;
        internal ulong Other => OtherPad;
        internal ulong Cleanup => OtherPad + 8;
        internal ulong ComparePc => OtherPad + 12;
        internal ulong Branch => OtherPad + 20;
        internal ulong Good => OtherPad + 24;
        internal ulong Bad => 0x1800;
        internal Function Function = null!;
        internal Dictionary<ulong, Block> At = [];
        internal Dictionary<Block, A64Block> Raw = [];

        internal SelectorFlowScenario(byte register = 22, bool wide = true,
            byte constantRegister = 8, long selector = 1)
        {
            F.Pads.Add(Other);
            F.Table.CallSites[1] = F.Table.CallSites[1] with { LandingPad = Other, Filter = selector };
            Put(Other, SelectorMove(register,1,wide));
            Put(Other + 4, SelectorMove(23,0,true));
            Put(Cleanup, Bl(Cleanup,0x3010));
            Put(ComparePc, 0x52800020u | constantRegister); // mov wN,#1
            Put(ComparePc + 4, 0x6B00001Fu | (uint)constantRegister << 16 | (uint)register << 5);
            Put(Branch, FlowBranch(Branch,Bad,1));
            Put(Good, SelectorMove(0,23,true));
            Put(Good + 4, Bl(Good + 4,0x3000));
            Put(Good + 8, 0xF9400015); // original wrapper read remains on the selected path
            Put(Good + 12, Bl(Good + 12,0x3010));
            Put(Good + 16, B(Good + 16,Fixture.Exit));
        }
        internal void Put(ulong pc, uint word) => F.Image.Put(pc,word);
        internal void Decode()
        {
            A64Cfg cfg = A64Cfg.Build(new ProbeContext(F.Image), Fixture.Root, F.Pads,
                F.Table.CallSites.SelectMany(s => new[] { s.Start,s.End }).Append(Fixture.Entry),
                target => target == 0x3010);
            Check(cfg.Problems.Count == 0, "complete native selector-flow fixture has no decode gap");
            Function = new Function { Address = Fixture.Root, End = 0x1900, Regs = RegisterModel.Arm64 };
            At = []; Raw = [];
            foreach (A64Block raw in cfg.Blocks)
            {
                var block = new Block { Id = Function.Blocks.Count, Start = raw.Start, End = raw.EndAddress };
                Function.Blocks.Add(block);At.Add(block.Start,block);Raw.Add(block,raw);
            }
            foreach (var (block,raw) in Raw)
            foreach (ulong target in raw.Successors)
                if (At.TryGetValue(target,out Block? next))
                { block.Succs.Add(next);next.Preds.Add(block); }
        }
        internal int Fold(bool decode = true)
        {
            if (decode) Decode();
            Type type = typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Arm64.Arm64LandingPadSelectorFlow")!;
            return (int)type.GetMethod("Apply",BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null,
                [new ProbeContext(F.Image),Function,F.Table,Raw,At,new HashSet<Block>()])!;
        }
    }
}
