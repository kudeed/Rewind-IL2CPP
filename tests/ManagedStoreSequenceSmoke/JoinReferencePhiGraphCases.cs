using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// A real TypeInfo SlotValue + object klass Load gives the original typed IsInst Select.
// No semantic dictionary or recovered HIR is injected into HirBuilder.
internal static class JoinReferencePhiGraphCases
{
    internal static (int Graphs, int Runtime) Run(Action<bool, string> check)
    {
        int graphs = 0, runtime = 0;
        foreach (string mutation in new[] { "", "unproved-helper", "third-definition", "missing-store" })
        {
            var fixture = new Fixture(mutation != "unproved-helper");
            var g = fixture.G;
            if (mutation == "third-definition")
            {
                var splitter = new Block { Id = 8, Start = 0x10A0, End = 0x10B0 };
                var third = new Block { Id = 9, Start = 0x10B0, End = 0x10C0 };
                g.Function.Blocks.AddRange([splitter, third]);
                fixture.Probe.Succs[1] = splitter; splitter.Preds.Add(fixture.Probe);
                splitter.Succs.AddRange([fixture.NullFrom, third]);
                fixture.NullFrom.Preds.Clear(); fixture.NullFrom.Preds.Add(splitter); third.Preds.Add(splitter);
                g.Add(splitter, Op.Branch, VT.None, 0x10A4, fixture.Condition);
                third.Succs.Add(g.Reference); g.Reference.Preds.Add(third);
                fixture.Phi.In = [.. fixture.Phi.In, g.Constant(0)];
                g.Add(third, Op.Jump, VT.None, 0x10B4);
            }
            if (mutation == "missing-store") g.Null.Nodes.Remove(g.NullStore);
            HMethod body = fixture.Build(trace: mutation.Length == 0); string text = HirPrinter.Canonical(body);
            Console.WriteLine("Phi source graph " + (mutation.Length == 0 ? "original" : mutation) + "\n" + text);
            bool marked = text.Contains("WriteBarrier", StringComparison.Ordinal);
            check(marked == (mutation.Length != 0), "source Phi original marker policy " + mutation);
            check(ReferenceEquals(g.ReferenceStore.In[1], fixture.Phi) &&
                fixture.Phi.In.Length >= 2 && ReferenceEquals(fixture.Phi.In[1], fixture.Selection),
                "source Phi and its original typed Select remain in native IR " + mutation);
            if (mutation.Length == 0)
            {
                check(body.Problems.Count == 0, "complete source Phi graph has no problems: " + string.Join("; ", body.Problems));
                HAssign[] stores = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Where(a => a.Target is HField field && ReferenceEquals(field.Field, g.Target)).ToArray();
                check(stores.Length == 2 && stores.Any(a => a.Address == g.NullStore.Addr && a.Value is HConst { Value: null }) &&
                    stores.Any(a => a.Address == g.ReferenceStore.Addr && a.Value is HLocal),
                    "both original null and live-Phi field stores stay at their original PCs");
                HAssign[] definitions = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Where(a =>
                    a.Address == fixture.Selection.Addr && a.Value is HTypeExpr { Op: HTypeOp.IsInst }).ToArray();
                HLocal storedPhi = (HLocal)stores.Single(a => a.Address == g.ReferenceStore.Addr).Value;
                check(definitions.Length == 1 && definitions[0].Target is HLocal definedPhi &&
                    ReferenceEquals(definedPhi.Variable, storedPhi.Variable) && fixture.Selection.Addr < fixture.CastFrom.Terminator!.Addr,
                    "the original typed producer stays once at its original Select PC while targeting the original Phi variable");
                runtime += JoinBarrierRuntimeCases.Run(g, body, check, selectedString: true);
            }
            graphs++;
        }
        return (graphs, runtime);
    }

    internal sealed class Fixture
    {
        internal readonly JoinReferenceStoreGraphCases.Fixture G;
        internal readonly Block Probe = new() { Id = 4, Start = 0x1030, End = 0x1050 };
        internal readonly Block NullFrom = new() { Id = 5, Start = 0x1050, End = 0x1060 };
        internal readonly Block CastFrom = new() { Id = 6, Start = 0x1060, End = 0x1070 };
        internal readonly Node Phi, Selection, Condition;
        internal TypeSig Type => G.Target.Type;
        internal HMethod Build(bool trace = false)
        {
            var lifted = new LiftedMethod { Method = G.Caller, Abi = G.Program.Abi.For(G.Caller, [], []),
                Function = G.Function, Normalization = new NormalizeResult() };
            var builder = new HirBuilder(G.Program, lifted);
            using IDisposable? observation = trace ? JoinReferencePhiGraphDiagnostics.Install(() => builder, this) : null;
            HMethod result = builder.Build();
            // Match MethodPipeline.BuildRounds: only types actually learned by a prior complete build.
            for (int round = 0; round < 4 && (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
            {
                builder = new HirBuilder(G.Program, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
                result = builder.Build();
            }
            if (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined)
                throw new InvalidOperationException("source Phi fixture types did not settle");
            return result;
        }
        internal Fixture(bool proved = true, Rewind.Binary.NativeImage? image = null)
        {
            G = new(proved, image, stringTarget: true);
            static void Move(Block block, ulong start, ulong end, Func<ulong, ulong> pc)
            { block.Start = start; block.End = end; foreach (Node n in block.Nodes) n.Addr = pc(n.Addr); }
            Move(G.Null, 0x1020, 0x1030, pc => pc == 0x1030 ? 0x1024UL : 0x1028UL);
            Move(G.Reference, 0x1070, 0x1080, pc => pc + 0x20);
            Move(G.Join, 0x1080, 0x10A0, pc => pc + 0x10);
            G.Function.Blocks.Clear(); G.Function.Blocks.AddRange([G.Entry, G.Null, Probe, NullFrom, CastFrom, G.Reference, G.Join]);
            G.Entry.Succs[1] = Probe; Probe.Preds.Add(G.Entry);
            Probe.Succs.AddRange([CastFrom, NullFrom]); CastFrom.Preds.Add(Probe); NullFrom.Preds.Add(Probe);
            NullFrom.Succs.Add(G.Reference); CastFrom.Succs.Add(G.Reference);
            G.Reference.Preds.Clear(); G.Reference.Preds.AddRange([NullFrom, CastFrom]);
            var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(G.Model)!;
            usages[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 0) { Type = Type };
            Node klass = G.Add(Probe, Op.Load, VT.I64, 0x1030, G.Source);
            Node slot = G.Add(Probe, Op.SlotValue, VT.I64, 0x1034); slot.Imm = 0x6000;
            Condition = G.Add(Probe, Op.CmpEq, VT.I1, 0x1038, klass, slot);
            G.Add(Probe, Op.Branch, VT.None, 0x103C, Condition);
            G.Add(NullFrom, Op.Jump, VT.None, 0x1054);
            Selection = G.Add(CastFrom, Op.Select, VT.I64, 0x1064, Condition, G.Source, G.Constant(0));
            G.Add(CastFrom, Op.Jump, VT.None, 0x1068);
            Phi = G.Function.NewNode(Op.Phi, VT.I64, G.Reference, [G.Constant(0), Selection]);
            G.Reference.Phis.Add(Phi); G.ReferenceStore.In[1] = Phi;
        }
    }
}
