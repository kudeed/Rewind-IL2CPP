using Rewind.Analysis;
using Rewind.Analysis.Runtime;
using Rewind.Runtime;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Proof = Rewind.Analysis.Recover.ManagedJoinReferenceStoreBarrierProof;

internal static class JoinProtectedPhiCases
{
    private static int _checks, _positive, _negative, _graphs;
    private static void Check(bool okay, string label)
    { _checks++; if (!okay) throw new InvalidOperationException("protected source Phi: " + label); }

    internal static void Run()
    {
        // Original 060010C9, field <st>5__2: raw field offset 48, value-this
        // offset 32. The saved normalized graph has B59/null and B165/Phi
        // stores into B166/mark, all in protected Scope 0. Original BCond
        // 0x20BED20 also sets up the helper's discarded x1; it is not treated
        // as an arbitrary jump or permission to ignore an intervening call.
        Check(A64Decoder.Decode(0xF8020C1F, 0x20BE2B0)
            is { Op: A64Op.Str, Size: 8, Rd: 31, Rn: 0, Imm: 32 }, "original null store at 0x20BE2B0");
        Check(A64Decoder.Decode(0x9A9F010B, 0x20BED08)
            is { Op: A64Op.Csel, Rd: 11 }, "original typed-select source at 0x20BED08");
        Check(A64Decoder.Decode(0xF8020C0B, 0x20BED10)
            is { Op: A64Op.Str, Size: 8, Rd: 11, Rn: 0, Imm: 32 }, "original selected-reference store at 0x20BED10");
        Check(A64Decoder.Decode(0x97F9BA6E, 0x20BED40)
            is { Op: A64Op.Bl, Target: 0x1F2D6F8 }, "original mark-only target at 0x20BED40");

        void Accept(string label, int scope = 0, Action<JoinReferencePhiCases.Fixture>? change = null)
        {
            var f = Make(scope); change?.Invoke(f); f.Capture();
            Check(f.Observations.Count == 2 && f.SourceProof != null && f.Match(), label); _positive++;
        }
        void Reject(string label, Action<JoinReferencePhiCases.Fixture> change)
        { var f = Make(); change(f); f.Capture(); Check(!f.Match(), label); _negative++; }
        void Stale(string label, Action<JoinReferencePhiCases.Fixture> change,
            Action<JoinReferencePhiCases.Fixture>? prepare = null)
        {
            var f = Make(); prepare?.Invoke(f); f.Capture();
            Check(f.SourceProof != null && f.Match(), label + " baseline");
            change(f); Check(!f.Match(), label); _negative++;
        }
        Accept("original null and IsInst definitions stay in one protected scope");
        Accept("original CastClass is kept in its protected scope", change: f => f.Cast.Op = HTypeOp.CastClass);
        Accept("nested protected scope retains its outer region", scope: 2);
        Accept("same handler scope is preserved without moving definitions", scope: 1);
        Accept("unprotected definitions can coexist with an unrelated existing region", scope: -1);
        Accept("block order, IDs and local spelling are not pattern keys", change: f =>
        {
            Block[] tail = f.G.Function.Blocks.Skip(1).Reverse().ToArray();
            f.G.Function.Blocks.RemoveRange(1, f.G.Function.Blocks.Count - 1); f.G.Function.Blocks.AddRange(tail);
            foreach (Block block in f.G.Function.Blocks) block.Id += 80;
            f.Variable.Name = "different_original_phi"; f.Variable.Index = 905;
        });

        Reject("native definition cannot cross from handler to protected scope", f => f.Shape.CastFrom.Scope = 1);
        Reject("null definition cannot cross the protected boundary", f => f.Shape.NullFrom.Scope = -1);
        Reject("source owner must retain its HIR scope", f => f.Hir[f.G.Reference].Scope = 1);
        Reject("definition HIR cannot claim a different scope", f => f.Hir[f.Shape.CastFrom].Scope = 1);
        Reject("scope without its region table is invalid", f => f.G.Function.TryRegions.Clear());
        Reject("region index must agree with its table entry", f => f.G.Function.TryRegions[0].Index = 1);
        Reject("self-referential outer scope is invalid", f => f.G.Function.TryRegions[0].Outer = 0);
        Reject("missing outer region is invalid", f => f.G.Function.TryRegions[0].Outer = 2);
        Reject("invalid negative scope is not unprotected code", f =>
        { foreach (Block block in f.G.Function.Blocks) block.Scope = -2; foreach (HBlock block in f.Hir.Values) block.Scope = -2; });
        Reject("three incoming mark paths remain unsupported", f =>
        { f.G.Entry.Succs.Add(f.G.Join); f.G.Join.Preds.Add(f.G.Entry); });
        Reject("extra native effect after retained field store", f => Insert(f, f.G.Reference,
            new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7777 }, Addr = 0x1072 }));
        Reject("end-catch is not a redundant write-barrier helper", f => Insert(f, f.G.Reference,
            new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x49CF870 }, Addr = 0x1072 }));
        Reject("third source-Phi input is not authorized by EH support", f => f.Shape.Phi.In = [.. f.Shape.Phi.In, f.G.Constant(0)]);
        Reject("missing original cast definition remains rejected", f => f.Hir[f.Shape.CastFrom].Statements.Remove(f.CastCopy));
        Reject("another native Phi user remains rejected", f => f.G.Add(f.G.Entry, Op.CmpEq, VT.I1,
            0x1014, f.Shape.Phi, f.G.Constant(0)));

        Stale("region object replacement invalidates the observation", f =>
            f.G.Function.TryRegions[0] = new TryRegionInfo { Index = 0, Outer = -1, Funclet = 0x9000 });
        Stale("handler funclet change invalidates the observation", f => f.G.Function.TryRegions[0].Funclet += 4);
        Stale("outer scope change invalidates the observation", f => f.G.Function.TryRegions[0].Outer = 0);
        Stale("region removal invalidates the observation", f => f.G.Function.TryRegions.Clear());
        Stale("region insertion invalidates the observation", f =>
            f.G.Function.TryRegions.Add(new TryRegionInfo { Index = 1, Outer = -1, Funclet = 0xA000 }));
        Stale("native and HIR cannot migrate together to another scope", f =>
        { f.Shape.CastFrom.Scope = 1; f.Hir[f.Shape.CastFrom].Scope = 1; });
        Stale("a different block scope changes the frozen region relation", f => f.G.Entry.Scope = -1);
        Stale("a new CFG edge cannot bypass a definition", f => f.G.Entry.Succs.Add(f.G.Reference));
        Stale("changed native Phi operand is stale SSA", f => f.Shape.Phi.In[1] = f.G.Constant(0));
        Stale("changed original Select input is stale SSA", f => f.Shape.Selection.In[1] = f.G.Input);
        Stale("reordered native definitions invalidate the snapshot", f => f.Shape.CastFrom.Nodes.Reverse());
        Stale("new native effect cannot enter a captured definition", f => Insert(f, f.Shape.CastFrom,
            new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo { Target = 0x7777 }, Addr = 0x1066 }));
        Stale("an existing pure node cannot become an effect", f => f.Shape.CastFrom.Nodes[0].Op = Op.Store,
            f => Insert(f, f.Shape.CastFrom, new Node { Op = Op.Add, Type = VT.I64,
                In = [f.G.Constant(1), f.G.Constant(2)], Addr = 0x1060 }, first: true));
        Stale("original source-copy effect order stays fixed", f =>
            f.Hir[f.Shape.CastFrom].Statements.Insert(1, new HEval(new HOpaque("extra effect"))));
        Stale("scope support cannot loosen the original semantic binding", f => f.Bound = false);

        foreach (int scope in new[] { 0, 2 })
        {
            var f = new JoinReferencePhiCoalescenceCases.Fixture(); Scope(f.Base, scope);
            f.Materialize(); Check(f.Material != null, "protected original materialization is captured");
            f.Replace(); f.Bind(); Check(f.Observation != null, "existing protected coalescence is captured");
            f.Complete(); Check(f.Base.SourceProof != null && f.Base.Match(), "protected coalesced Phi stays complete");
            Check(ReferenceEquals(f.Retained.Value, f.Producer.Value) && f.Retained.Address == f.Input.Addr,
                "coalescence preserves original cast identity and PC"); _positive++;
        }
        foreach (string change in new[] { "funclet", "scope", "ssa", "effect" })
        {
            var f = new JoinReferencePhiCoalescenceCases.Fixture(); Scope(f.Base, 0);
            f.Materialize(); Check(f.Material != null, "coalescence mutation baseline " + change);
            f.Replace();
            if (change == "funclet") f.Base.G.Function.TryRegions[0].Funclet++;
            if (change == "scope") { f.From.Scope = 1; f.Hir.Scope = 1; }
            if (change == "ssa") f.Input.In[1] = f.Base.G.Input;
            if (change == "effect") Insert(f.Base, f.From,
                new Node { Op = Op.Call, Type = VT.None, Addr = 0x1066, Aux = new CallInfo { Target = 0x7777 } });
            f.Bind(); Check(f.Observation == null, "coalescence rejects changed " + change); _negative++;
        }

        foreach (bool valueThis in new[] { false, true })
        foreach (bool reordered in new[] { false, true })
        {
            var shape = new JoinReferencePhiGraphCases.Fixture();
            if (valueThis) ValueThis(shape.G);
            MethodDef caught = Protect(shape.G);
            if (reordered)
            {
                Block entry = shape.G.Function.Entry;
                Block[] tail = shape.G.Function.Blocks.Skip(1).Reverse().ToArray();
                shape.G.Function.Blocks.Clear(); shape.G.Function.Blocks.Add(entry); shape.G.Function.Blocks.AddRange(tail);
                foreach (Block block in shape.G.Function.Blocks) block.Id += 40;
            }
            HMethod body = shape.Build(); _graphs++;
            if (body.Problems.Count != 0) Console.Error.WriteLine(HirPrinter.Canonical(body));
            Check(body.Problems.Count == 0, "complete protected graph: " + string.Join("; ", body.Problems));
            Check(body.TryRegions.Count == 1 && HirCleanup.CheckTryRegions(body) == null, "original protected region remains complete");
            Check(!HirPrinter.Canonical(body).Contains("WriteBarrier", StringComparison.Ordinal), "only proved mark is consumed");
            HAssign[] writes = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Where(a =>
                a.Target is HField field && ReferenceEquals(field.Field, shape.G.Target)).ToArray();
            Check(writes.Length == 2 && writes.Any(a => a.Address == shape.G.NullStore.Addr && a.Value is HConst { Value: null }) &&
                writes.Any(a => a.Address == shape.G.ReferenceStore.Addr && a.Value is HLocal),
                "both original managed writes retain their PCs");
            var definitions = body.Blocks.SelectMany(b => b.Statements.Select(s => (Block: b, Statement: s)))
                .Where(pair => pair.Statement is HAssign { Value: HTypeExpr { Op: HTypeOp.IsInst } } assignment &&
                    assignment.Address == shape.Selection.Addr).ToArray();
            Check(definitions.Length == 1 && definitions[0].Block.Scope == 0, "original cast stays once inside protected scope");
            int catches = 0, produce = 0, observe = 0;
            foreach (HBlock block in body.Blocks)
            foreach (HStmt statement in block.Statements)
                FinallyFolding.Visit(statement, e =>
                {
                    if (e is not HCall call) return;
                    if (ReferenceEquals(call.Method, caught)) { Check(block.Scope == 1, "caught call remains in its handler"); catches++; }
                    if (ReferenceEquals(call.Method, shape.G.Produce)) produce++;
                    if (ReferenceEquals(call.Method, shape.G.Observe)) observe++;
                });
            Check(catches == 1 && produce == 1 && observe == 1, "handler and original observable calls remain once");
            _positive++;
        }
        foreach (string mutation in new[] { "unproved-helper", "missing-store" })
        {
            var shape = new JoinReferencePhiGraphCases.Fixture(mutation != "unproved-helper");
            Protect(shape.G);
            if (mutation == "missing-store") shape.G.Null.Nodes.Remove(shape.G.NullStore);
            HMethod body = shape.Build(); _graphs++;
            Check(body.Problems.Any(p => p.Contains("WriteBarrier", StringComparison.Ordinal)),
                "protected graph retains original diagnostic for " + mutation); _negative++;
        }
        Console.WriteLine($"JOIN_PROTECTED_PHI_PASS positive={_positive} negative={_negative} hir_graphs={_graphs} checks={_checks}");
    }

    private static JoinReferencePhiCases.Fixture Make(int scope = 0)
    { var f = new JoinReferencePhiCases.Fixture(); Scope(f, scope); return f; }

    private static void Scope(JoinReferencePhiCases.Fixture f, int scope)
    {
        f.G.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = 0x9000 });
        if (scope == 2) f.G.Function.TryRegions.Add(new TryRegionInfo { Index = 1, Outer = 0, Funclet = 0xA000 });
        foreach (Block block in f.G.Function.Blocks) block.Scope = scope;
        foreach (HBlock block in f.Hir.Values) block.Scope = scope;
    }

    private static void Insert(JoinReferencePhiCases.Fixture f, Block block, Node node, bool first = false)
    { node.Block = block; block.Nodes.Insert(first ? 0 : block.Nodes.Count - 1, node); }

    internal static void ValueThis(JoinReferenceStoreGraphCases.Fixture g)
    {
        g.Owner.IsValueType = true;
        g.Owner.Flags = (g.Owner.Flags & ~TypeDef.LayoutMask) | TypeDef.SequentialLayout;
        g.Owner.BaseType = g.Model.Types.Single(t => t.ReflectionName == "System.ValueType").Sig;
        g.Owner.Sizes = new RawTypeSizes(56, -1, 0, 0);
        FieldDef[] prefix = Enumerable.Range(0, 4).Select(i => new FieldDef
        { Index = g.Model.Fields.Length + i, Name = "OriginalScalar" + i, DeclaringType = g.Owner,
            Type = g.Model.Sigs.Primitive(Il2CppTypeEnum.I8), Offset = 16 + i * 8, Attrs = 1 }).ToArray();
        g.Owner.Fields = [.. prefix, g.Target]; g.Model.Fields = [.. g.Model.Fields, .. prefix]; g.Target.Offset = 48;
        foreach (Node node in g.Function.Blocks.SelectMany(block => block.Nodes))
            if (node.Op == Op.Add && node.In.Length == 2 && ReferenceEquals(node.In[0], g.Receiver) &&
                node.In[1].IsConstValue(16)) node.In[1].Imm = 32;
    }

    internal static MethodDef Protect(JoinReferenceStoreGraphCases.Fixture g)
    {
        TypeSig exception = g.Model.Types.Single(t => t.ReflectionName == "System.Exception").Sig;
        var caught = new MethodDef { Index = g.Model.Methods.Length, Name = "Caught", DeclaringType = g.Owner,
            Flags = MethodDef.Static | 6, Address = 0x7000, ReturnType = g.Caller.ReturnType,
            Parameters = [new ParamDef { Position = 0, Name = "exception", Type = exception }] };
        g.Model.Methods = [.. g.Model.Methods, caught]; g.Owner.Methods = [.. g.Owner.Methods, caught];
        g.Model.MethodsByAddress[caught.Address] = [caught];
        foreach (Block block in g.Function.Blocks) block.Scope = 0;
        Block entry = g.Function.Entry; int id = g.Function.Blocks.Max(block => block.Id) + 1;
        var gate = new Block { Id = id, Start = entry.Start, End = entry.Start };
        var handler = new Block { Id = id + 1, Start = 0x1100, End = 0x1120, Scope = 1 };
        g.Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start });
        g.Function.Blocks.Insert(0, gate); g.Function.Blocks.Add(handler); g.Function.End = handler.End;
        Node enter = g.Add(gate, Op.Idiom, VT.I1, gate.Start); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
        g.Add(gate, Op.Branch, VT.None, gate.Start, enter);
        gate.Succs.AddRange([handler, entry]); handler.Preds.Add(gate); entry.Preds.Add(gate);
        Node wrapper = g.Add(handler, Op.Idiom, VT.I64, 0x1100); wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 0;
        Node error = g.Add(handler, Op.Load, VT.I64, 0x1104, wrapper);
        Node call = g.Add(handler, Op.Call, VT.None, 0x1108, error);
        call.Aux = new CallInfo { Target = caught.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = g.Add(handler, Op.Proj, VT.I64, 0x1108, call); result.Imm = CallResult.IntReturn;
        g.Add(handler, Op.Return, VT.None, 0x110C, result);
        return caught;
    }
}
