using System.Buffers.Binary;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Model;

internal static class JoinPhiFallthroughCases
{
    private const uint OriginalSelect = 0x9A9F010B; // csel x11,x8,xzr,eq
    private static int _checks, _positive, _negative, _graphs, _lifts, _runtime;
    private static void Check(bool value, string label)
    { _checks++; if (!value) throw new InvalidOperationException("join Phi fallthrough: " + label); }

    internal static void Run()
    {
        // Saved 060010C9: the other source path branches into 0x20BED0C,
        // immediately after CSEL at 0x20BED08. B164 therefore has a physical
        // fallthrough edge. The old coalescence fixture instead used a later PC.
        Check(A64Decoder.Decode(0x14000345, 0x20BDFF8).Target == 0x20BED0C,
            "original alternate source enters immediately after CSEL");
        Check(A64Decoder.Decode(OriginalSelect, 0x20BED08)
            is { Op: A64Op.Csel, Is64: true, Rd: 11, Rn: 8, Rm: 31, Cond: 0 },
            "original cast source is the saved full-width CSEL");

        foreach (var (pc, destination, source) in new (ulong, int, int)[]
        { (0x20BED08, 11, 8), (0x213B89C, 11, 8), (0x1064, 15, 22), (0x2164, 3, 7) })
            LiftBoundary(pc, destination, source);

        void Accept(string label, int scope = -1, bool renamed = false)
        {
            var f = new Fixture(scope); if (renamed) f.Rename();
            f.Capture();
            Check(f.Proof.Material != null && f.Proof.Observation != null &&
                f.Proof.Base.SourceProof != null && f.Proof.Base.Match(), label);
            Check(ReferenceEquals(f.Proof.Retained.Value, f.Proof.Producer.Value) &&
                f.Proof.Retained.Address == f.Proof.Input.Addr &&
                f.Proof.Retained.Address == f.Proof.From.Terminator!.Addr,
                label + " retains the actual typed expression and original equal PC");
            _positive++;
        }
        void Before(string label, Action<Fixture> change)
        {
            var f = new Fixture(0); change(f);
            f.Proof.Materialize(); f.Proof.Replace(); f.Proof.Bind();
            Check(f.Proof.Observation == null, label); _negative++;
        }
        void After(string label, Action<Fixture> change)
        {
            var f = new Fixture(0); f.Capture();
            Check(f.Proof.Base.Match() && f.Proof.Observation != null, label + " baseline");
            change(f);
            Check(!f.Proof.Observation!.Current() || !f.Proof.Base.Match(), label); _negative++;
        }
        Accept("unprotected original equal-PC definition");
        Accept("one original protected scope", 0);
        Accept("nested protected scope", 2);
        Accept("renamed variables and permuted block order", 0, renamed: true);
        var castClass = new Fixture(0); castClass.Proof.Base.Cast.Op = HTypeOp.CastClass; castClass.Capture();
        Check(castClass.Proof.Base.Match() && castClass.Proof.Retained.Value is HTypeExpr { Op: HTypeOp.CastClass },
            "an existing throwing cast is retained without changing its kind"); _positive++;

        foreach (var (label, word) in new (string, uint)[]
        {
            ("explicit unconditional branch", 0x14000001), ("native call", 0x94000001),
            ("conditional branch", 0x54000020), ("native return", 0xD65F03C0),
            ("nop", 0xD503201F), ("32-bit select", 0x1A9F010B),
            ("conditional increment", 0x9A9F050B), ("load", 0xF940010B),
        }) Before("equal-PC word is " + label, f => f.Word(word));
        Before("physical gap before the Phi owner", f => f.Proof.Base.G.Reference.Start += 4);
        Before("overlap before the Phi owner", f => f.Proof.Base.G.Reference.Start -= 4);
        Before("CSEL is not the final physical instruction", f => f.Proof.From.End += 4);
        Before("successor lacks a physical extent", f => f.Proof.Base.G.Reference.End = f.Proof.Base.G.Reference.Start);
        Before("original section is not executable", f => f.NonExecutable());
        foreach (SectionFlags forbidden in new[] { SectionFlags.Write, SectionFlags.ZeroFill })
        {
            Before("original executable section has " + forbidden, f => f.SectionFlag(forbidden));
            Before("an overlapping executable section has " + forbidden, f => f.Overlap(forbidden));
            After("original executable section gains " + forbidden, f => f.SectionFlag(forbidden));
            After("an overlapping executable section gains " + forbidden, f => f.Overlap(forbidden));
        }
        Before("overlapping code mapping is not readable", f => f.Image.Sections.Add(
            new ImageSection("unreadable", 0x1066, 1, SectionFlags.Execute)));
        Before("original section lacks the complete word", f => f.Image.Sections[0] =
            new ImageSection(".text", 0x1000, 0x66, SectionFlags.Read | SectionFlags.Execute));
        Before("an additional successor is not a fallthrough", f => f.Proof.From.Succs.Add(f.Proof.Base.G.Entry));
        Before("an uncached predecessor bypasses the definition", f => f.Proof.Base.G.Entry.Succs.Add(f.Proof.Base.G.Reference));
        Before("other predecessor has an uncached duplicate edge", f =>
            f.Proof.Base.Shape.NullFrom.Succs.Add(f.Proof.Base.G.Reference));
        var duplicateEdge = new Fixture(0);
        Func<bool>? edgeEpoch = ManagedJoinReferenceSelectFallthrough.Capture(duplicateEdge.Proof.Input,
            duplicateEdge.Proof.Base.G.Function, duplicateEdge.Image);
        Check(edgeEpoch?.Invoke() == true, "standalone physical-edge proof baseline");
        duplicateEdge.Proof.Base.Shape.NullFrom.Succs.Add(duplicateEdge.Proof.Base.G.Reference);
        Check(edgeEpoch != null && !edgeEpoch(), "standalone Current rejects other predecessor edge multiplicity change");
        _negative++;
        Before("same-PC jump has a native operand", f => f.Proof.From.Terminator!.In = [f.Proof.Input]);
        foreach (Op effect in new[] { Op.Load, Op.Call, Op.Store })
            Before("original effect after Select: " + effect, f => f.Effect(effect));
        Before("definition and store cross exception scopes", f =>
        { f.Proof.From.Scope = 1; f.Proof.Hir.Scope = 1; });

        After("original CSEL word changes to another CSEL", f => f.Word(Select(15, 8)));
        After("original CSEL word changes to an explicit branch", f => f.Word(0x14000001));
        After("adjacent block start changes", f => f.Proof.Base.G.Reference.Start += 4);
        After("successor extent changes", f => f.Proof.Base.G.Reference.End += 4);
        After("the native edge becomes conditional", f => f.Proof.From.Terminator!.Op = Op.Branch);
        After("Phi input changes", f => f.Proof.Base.Shape.Phi.In[1] = f.Proof.Base.G.Constant(0));
        After("materialization binding becomes stale", f => f.Proof.MaterialBound = false);
        After("coalescence identity becomes stale", f => f.Proof.CoalescedBound = false);
        After("source local escapes by address", f => f.Proof.Temporary.AddressTaken = true);
        After("frozen region identity changes", f => f.Proof.Base.G.Function.TryRegions[0].Funclet += 4);
        After("definition scope changes together with HIR", f =>
        { f.Proof.From.Scope = 1; f.Proof.Hir.Scope = 1; });
        After("a later call enters the definition block", f => f.Effect(Op.Call));
        After("the actual retained cast expression is replaced", f =>
            f.Proof.Retained.Value = new HConst(null, f.Proof.Type));
        After("the retained definition is moved past an effect", f =>
            f.Proof.Hir.Statements.Insert(0, new HEval(new HOpaque("original side effect"))));
        After("an original throwing cast is changed", f => f.Proof.Base.Cast.Op = HTypeOp.CastClass);

        foreach (var (valueThis, protectedScope, permuted, mutation) in new (bool, bool, bool, string)[]
        {
            (false, false, false, ""), (false, false, true, ""),
            (true, true, false, ""), (true, true, true, ""),
            (false, false, false, "branch-word"), (false, false, false, "gap"),
            (false, false, false, "unproved-helper"), (false, false, false, "missing-store"),
        })
        {
            byte[] bytes = new byte[0x100]; var image = new ClosedAggregateCopyImage(bytes, 0x1000);
            var shape = new JoinReferencePhiGraphCases.Fixture(mutation != "unproved-helper", image);
            Boundary(shape);
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(0x64), OriginalSelect);
            if (valueThis) JoinProtectedPhiCases.ValueThis(shape.G);
            MethodDef? caught = protectedScope ? JoinProtectedPhiCases.Protect(shape.G) : null;
            if (permuted)
            {
                Block first = shape.G.Function.Entry;
                Block[] rest = shape.G.Function.Blocks.Skip(1).Reverse().ToArray();
                shape.G.Function.Blocks.Clear(); shape.G.Function.Blocks.Add(first); shape.G.Function.Blocks.AddRange(rest);
                foreach (Block block in shape.G.Function.Blocks) block.Id += 50;
                shape.G.Target.Name = "DifferentOriginalField";
            }
            if (mutation == "branch-word") BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(0x64), 0x14000001);
            if (mutation == "gap") shape.G.Reference.Start += 4;
            if (mutation == "missing-store") shape.G.Null.Nodes.Remove(shape.G.NullStore);
            HMethod body = shape.Build(); _graphs++;
            string shown = HirPrinter.Canonical(body);
            Console.WriteLine("JOIN_PHI_FALLTHROUGH_GRAPH " + valueThis + "/" + protectedScope + "/" + permuted + "/" + mutation);
            Console.WriteLine(shown);
            bool accepted = mutation.Length == 0;
            Check(shown.Contains("WriteBarrier", StringComparison.Ordinal) != accepted,
                "complete production builder marker policy " + mutation);
            if (!accepted) { _negative++; continue; }
            Check(body.Problems.Count == 0, "complete graph retains no hidden diagnostics: " + string.Join("; ", body.Problems));
            HAssign[] writes = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HField field && ReferenceEquals(field.Field, shape.G.Target)).ToArray();
            Check(writes.Length == 2 && writes.Any(a => a.Address == shape.G.NullStore.Addr && a.Value is HConst { Value: null }) &&
                writes.Any(a => a.Address == shape.G.ReferenceStore.Addr && a.Value is HLocal),
                "both original field stores remain at their original PCs");
            HAssign[] casts = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Address == shape.Selection.Addr && a.Value is HTypeExpr { Op: HTypeOp.IsInst }).ToArray();
            HLocal stored = (HLocal)writes.Single(a => a.Address == shape.G.ReferenceStore.Addr).Value;
            Check(casts.Length == 1 && casts[0].Target is HLocal defined &&
                ReferenceEquals(defined.Variable, stored.Variable),
                "the original cast defines the stored Phi once at the unchanged Select PC");
            Check(body.Blocks.Single(b => b.Statements.Contains(casts[0])).Scope == (protectedScope ? 0 : -1),
                "the original cast remains in its original exception scope");
            Check(shape.Selection.Addr == shape.CastFrom.Terminator!.Addr &&
                shape.CastFrom.End == shape.G.Reference.Start &&
                shape.G.Reference.Phis.Contains(shape.Phi),
                "the real equal-PC native edge and source Phi are retained");
            int produce = 0, observe = 0, handlers = 0;
            foreach (HBlock block in body.Blocks)
            foreach (HStmt statement in block.Statements)
                FinallyFolding.Visit(statement, expr =>
                {
                    if (expr is not HCall call) return;
                    if (ReferenceEquals(call.Method, shape.G.Produce)) produce++;
                    if (ReferenceEquals(call.Method, shape.G.Observe)) observe++;
                    if (caught != null && ReferenceEquals(call.Method, caught))
                    { Check(block.Scope == 1, "original handler call remains in its scope"); handlers++; }
                });
            Check(produce == 1 && observe == 1 && handlers == (caught == null ? 0 : 1),
                "producer, observer and handler effects are retained once");
            if (!protectedScope) _runtime += JoinBarrierRuntimeCases.Run(shape.G, body, Check, selectedString: true);
            _positive++;
        }
        Console.WriteLine($"JOIN_PHI_FALLTHROUGH_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} native_lifts={_lifts} clr={_runtime} checks={_checks}");
    }

    private static uint Select(int destination, int source) => 0x9A9F0000u | (uint)(source << 5) | (uint)destination;

    private static void Boundary(JoinReferencePhiGraphCases.Fixture shape)
    {
        shape.CastFrom.Terminator!.Addr = shape.Selection.Addr;
        shape.CastFrom.End = shape.Selection.Addr + 4;
        shape.G.Reference.Start = shape.CastFrom.End;
    }

    private static void LiftBoundary(ulong pc, int destination, int source)
    {
        // The surrounding code is synthetic. The saved CSEL is lifted by the
        // production A64Lifter, with an explicit other path into pc+4. No model
        // is loaded and no original method is recovered here.
        uint[] words = [0xAA0103E0u | (uint)source, 0xB5000062, 0xAA1F03E0u | (uint)destination, 0x14000003,
            0xEB04007F, Select(destination, source), 0xAA0003E0u | (uint)(destination << 16), 0xD65F03C0];
        byte[] bytes = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++)
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
        var image = new ClosedAggregateCopyImage(bytes, pc - 20);
        var lifter = new A64Lifter(new Context(image)); Function function = lifter.Lift(image.MemoryStart); _lifts++;
        Check(lifter.UnsupportedCounts.Count == 0 && function.Problems.Count == 0,
            "synthetic native boundary lifts without unsupported operations");
        Node select = function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Select && n.Addr == pc);
        Block from = select.Block!;
        Check(from.Terminator is { Op: Op.Jump } jump && jump.Addr == select.Addr &&
            from.End == pc + 4 && from.Succs.Count == 1 && from.Succs[0].Start == pc + 4 &&
            from.Succs[0].Preds.Count == 2,
            "real A64Lifter emits the equal-PC fallthrough into the two-input Phi owner");
        Func<bool>? proof = ManagedJoinReferenceSelectFallthrough.Capture(select, function, image);
        Check(proof?.Invoke() == true, "physical proof accepts the actual lifted boundary"); _positive++;
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(20), 0x14000001);
        Check(proof != null && !proof(), "saved native boundary cannot become an explicit branch"); _negative++;
    }

    private sealed class Fixture
    {
        internal readonly byte[] Bytes = new byte[0x100];
        internal readonly ClosedAggregateCopyImage Image;
        internal readonly JoinReferencePhiCoalescenceCases.Fixture Proof;
        internal Fixture(int scope)
        {
            Image = new(Bytes, 0x1000); Proof = new(Image);
            Boundary(Proof.Base.Shape); Word(OriginalSelect);
            if (scope != -1)
            {
                Proof.Base.G.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = 0x9000 });
                if (scope == 2) Proof.Base.G.Function.TryRegions.Add(new TryRegionInfo { Index = 1, Outer = 0, Funclet = 0xA000 });
                foreach (Block block in Proof.Base.G.Function.Blocks) block.Scope = scope;
                foreach (HBlock block in Proof.Base.Hir.Values) block.Scope = scope;
            }
        }
        internal void Word(uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Bytes.AsSpan(0x64), word);
        internal void SectionFlag(SectionFlags flag)
        {
            ImageSection section = Image.Sections[0];
            Image.Sections[0] = section with { Flags = section.Flags | flag };
        }
        internal void Overlap(SectionFlags flag) => Image.Sections.Add(
            new ImageSection("overlapping-code", 0x1066, 1, SectionFlags.Read | SectionFlags.Execute | flag));
        internal void NonExecutable()
        {
            Image.Sections.Clear();
            Image.Sections.Add(new ImageSection(".text", 0x1000, (ulong)Bytes.Length, SectionFlags.Read));
        }
        internal void Effect(Op op)
        {
            var node = new Node { Op = op, Type = op == Op.Load ? VT.I64 : VT.None,
                Addr = Proof.Input.Addr, Block = Proof.From,
                In = op == Op.Load ? [Proof.Base.G.Receiver] : [] };
            if (op == Op.Call) node.Aux = new CallInfo { Target = 0x7777 };
            Proof.From.Nodes.Insert(Proof.From.Nodes.Count - 1, node);
        }
        internal void Rename()
        {
            Proof.Temporary.Name = "differentOriginalSelect"; Proof.Temporary.Index += 100;
            Proof.Base.Variable.Name = "differentOriginalPhi"; Proof.Base.Variable.Index += 200;
            Block first = Proof.Base.G.Function.Entry;
            Block[] rest = Proof.Base.G.Function.Blocks.Skip(1).Reverse().ToArray();
            Proof.Base.G.Function.Blocks.Clear(); Proof.Base.G.Function.Blocks.Add(first); Proof.Base.G.Function.Blocks.AddRange(rest);
            foreach (Block block in Proof.Base.G.Function.Blocks) block.Id += 70;
        }
        internal void Capture()
        {
            Proof.Materialize(); Check(Proof.Material != null, "actual original materialization is captured");
            Proof.Replace(); Proof.Bind(); Check(Proof.Observation != null, "exact existing coalesced replacement is captured");
            Proof.Complete();
        }
    }

    private sealed class Context(NativeImage image) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong address) => address == image.MemoryStart;
        public ulong NextFunctionStart(ulong address) => image.MemoryEnd;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => null;
        public CallReturn ReturnOf(ulong target) => CallReturn.Void;
    }
}
