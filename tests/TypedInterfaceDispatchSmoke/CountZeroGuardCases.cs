using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;

// The existing complete search/typed-call fixture exercises Find, real Builder
// capture and the existing whole-search consumer. The separate public-reader
// native fixture keeps both original W9 and X9 instruction streams; these MIR
// variants do not claim to execute native bytes or recover original methods.
internal static class CountZeroGuardCases
{
    private sealed record Shape(Fixture F, Block Preheader, Node Initial, Node Guard, Node Leaf, Node Zero);
    private static int _positive, _negative, _freshness, _graphs;

    internal static void Run()
    {
        _positive = _negative = _freshness = _graphs = 0;
        int checks = Program.Checks;
        foreach (var (name, guard, initial, split, duplicate, reverse) in new[]
        {
            ("original-identical-node", VT.I32, VT.I32, true, false, false),
            ("split-two-word-extensions", VT.I32, VT.I32, true, true, false),
            ("split-two-wide-extensions", VT.I64, VT.I64, true, true, false),
            ("wide-guard-word-loop", VT.I64, VT.I32, true, true, false),
            ("word-guard-wide-loop", VT.I32, VT.I64, true, true, false),
            ("same-block-two-extensions", VT.I32, VT.I32, false, true, false),
            ("same-block-reversed-guard", VT.I64, VT.I32, false, true, true),
            ("split-reordered-blocks", VT.I32, VT.I64, true, true, true)
        })
        {
            Shape shape = Make(guard, initial, split, duplicate, reverse);
            Fixture f = shape.F; string original = f.IrSnapshot();
            var first = Find(shape);
            Program.Check(first != null && ReferenceEquals(first.CountLoad, shape.Leaf) &&
                ReferenceEquals(first.Preheader, shape.Preheader) && first == Find(shape),
                name + ": complete Find binds the same original halfword load on repeated checks");
            HirBuilder builder = Build(f, out HMethod retained);
            Program.Check(original == f.IrSnapshot(), name + ": proof and Builder preserve the original search graph");
            Program.Check(Program.Expressions(retained).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Invoke)) == 1 &&
                builder.TypedInterfaceSearchCollapses.Count == 1 && CapturedEpoch(builder).Unchanged(f.Function),
                name + ": actual typed invocation reaches one current whole-search consumer");
            Program.Check(Fold(f, builder) == 1, name + ": the final existing consumer accepts the proved count guard");
            DeadCode.Run(f.Function);
            HMethod final = f.Build(); _graphs++;
            Program.Check(final.Problems.Count == 0 && final.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(final).OfType<HOpaque>().Any() &&
                Program.Expressions(final).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Invoke) && c.Virtual) == 1 &&
                Program.Expressions(final).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1 &&
                f.Dispatch.Addr == Fixture.DispatchAddress && Fold(f, builder) == 0,
                name + ": fresh final HIR retains the one original producer and virtual invocation, with no gap");
            _positive++;
        }

        Reject("same address is a different load", s =>
        {
            Node other = s.F.Insert(s.Guard, Op.Load, VT.I16, s.Leaf.In[0]);
            other.Addr = s.Leaf.Addr; s.Guard.In[0] = other;
        }, build: true);
        Reject("signed guard conversion", s => s.Guard.Op = Op.SExt, build: true);
        Reject("truncating guard conversion", s => s.Guard.Op = Op.Trunc);
        Reject("unknown conversion", s => s.Guard.Op = Op.Undef);
        Reject("narrow guard result", s => { s.Guard.Type = VT.I16; s.Zero.Type = VT.I16; });
        Reject("non-halfword original load", s => s.Leaf.Type = VT.I32);
        Reject("wrong zero operand type", s => s.Zero.Type = VT.I64);
        Reject("nonzero comparison constant", s => s.Zero.Imm = 1);
        Reject("dead guard conversion", s => s.Guard.Dead = true);
        Reject("opaque guard conversion", s => s.Guard.Aux = new object());
        Reject("cyclic conversion input", s => s.Guard.In[0] = s.Guard);
        Reject("count defined in loop instead of preheader", s => s.Initial.Block = s.F.Header);
        Reject("cross-scope preheader", s => s.Preheader.Scope = 0);
        Reject("additional preheader entry", s => s.Preheader.Preds.Add(s.F.Fast));
        Reject("duplicate guard ownership", s => s.F.Start.Nodes.Insert(s.F.Start.Nodes.IndexOf(s.Guard), s.Guard));
        Reject("load after guard conversion", s =>
        {
            s.F.Start.Nodes.Remove(s.Leaf);
            s.F.Start.Nodes.Insert(s.F.Start.Nodes.IndexOf(s.Guard) + 1, s.Leaf);
        });
        Reject("effect after original load", s => s.F.Insert(s.Guard, Op.Store, VT.None, s.F.ReceiverNode, s.Leaf));

        // These use the actual epoch stored by the successful Builder capture,
        // not a parallel test-only snapshot. Revalidation is deliberately still
        // true for semantically equivalent array/type/PC changes: the original
        // epoch must nevertheless reject an unrecorded mutation before Fold.
        Stale("guard input container replaced", s =>
        { Node[] old = s.Guard.In; s.Guard.In = [.. old]; return () => s.Guard.In = old; }, findStillValid: true);
        Stale("same leaf but original guard width changed", s =>
        {
            VT old = s.Guard.Type, zero = s.Zero.Type; s.Guard.Type = s.Zero.Type = VT.I64;
            return () => { s.Guard.Type = old; s.Zero.Type = zero; };
        }, findStillValid: true);
        Stale("original native IR PC changed", s =>
        { ulong old = s.Guard.Addr; s.Guard.Addr += 4; return () => s.Guard.Addr = old; }, findStillValid: true);
        Stale("original load input container replaced", s =>
        { Node[] old = s.Leaf.In; s.Leaf.In = [.. old]; return () => s.Leaf.In = old; }, findStillValid: true);
        Stale("captured guard operand changed", s =>
        { Node old = s.Guard.In[0]; s.Guard.In[0] = s.F.Offset; return () => s.Guard.In[0] = old; });
        Stale("captured signed conversion", s =>
        { Op old = s.Guard.Op; s.Guard.Op = Op.SExt; return () => s.Guard.Op = old; });
        Stale("captured preheader scope changed", s =>
        { int old = s.Preheader.Scope; s.Preheader.Scope = 0; return () => s.Preheader.Scope = old; });
        Stale("captured preheader gained an edge", s =>
        { s.Preheader.Preds.Add(s.F.Fast); return () => s.Preheader.Preds.RemoveAt(s.Preheader.Preds.Count - 1); });
        Stale("captured guard moved before the load", s =>
        {
            List<Node> nodes = s.F.Start.Nodes; int old = nodes.IndexOf(s.Guard);
            nodes.RemoveAt(old); nodes.Insert(nodes.IndexOf(s.Leaf), s.Guard);
            return () => { nodes.Remove(s.Guard); nodes.Insert(old, s.Guard); };
        });
        Stale("captured count moved behind its terminator", s =>
        {
            List<Node> nodes = s.Preheader.Nodes; int old = nodes.IndexOf(s.Initial);
            nodes.RemoveAt(old); nodes.Add(s.Initial);
            return () => { nodes.Remove(s.Initial); nodes.Insert(old, s.Initial); };
        });
        Console.WriteLine($"COUNT_ZERO_GUARD_PASS positive={_positive} negative={_negative} freshness={_freshness} " +
            $"hir_builds={_graphs} checks={Program.Checks - checks}; original_methods=0; native_image_mutations_not_observed_by_ir_epoch");
    }

    private static void Reject(string name, Action<Shape> change, bool build = false)
    {
        Shape shape = Make(); change(shape); Fixture f = shape.F; string before = f.IrSnapshot();
        Program.Check(Find(shape) == null && before == f.IrSnapshot(), name + ": Find refuses without rewriting any input");
        if (build)
        {
            Build(f, out HMethod body);
            Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
                Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect") && body.Problems.Count > 0 &&
                before == f.IrSnapshot(), name + ": real Builder preserves the original indirect-call gap");
        }
        _negative++;
    }

    private static void Stale(string name, Func<Shape, Action> change, bool findStillValid = false)
    {
        Shape shape = Make(); Fixture f = shape.F;
        HirBuilder builder = Build(f, out _);
        Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1 && Find(shape) != null,
            name + ": real Builder captured the complete original search before mutation");
        TypedInterfaceIntegerSnapshot.Epoch epoch = CapturedEpoch(builder);
        Program.Check(epoch.Unchanged(f.Function), name + ": the actual consumer epoch is current");
        Action restore = change(shape);
        try
        {
            Program.Check((Find(shape) != null) == findStillValid, name + ": actual Find revalidation has the expected result");
            Program.Check(!epoch.Unchanged(f.Function), name + ": original count/CFG/native-node evidence is stale");
            string changed = f.IrSnapshot();
            Program.Check(Fold(f, builder) == 0 && changed == f.IrSnapshot(), name + ": final consumer refuses without losing an effect");
        }
        finally { restore(); }
        Program.Check(epoch.Unchanged(f.Function) && Find(shape) != null && Fold(f, builder) == 1,
            name + ": restoring the exact original evidence restores the existing consumer");
        _freshness++;
    }

    private static Shape Make(VT guardType = VT.I32, VT initialType = VT.I32, bool split = true,
        bool duplicate = true, bool reverse = false)
    {
        var f = new Fixture(reversePhi: reverse);
        Node zero = f.Start.Terminator!.In[0].In[1];
        f.Count.Type = zero.Type = guardType;
        f.Remaining.Type = f.Step.Type = f.Step.In[1].Type = f.Latch.Terminator!.In[0].In[1].Type = initialType;
        Block preheader = f.Start;
        if (split)
        {
            preheader = new Block { Id = 6, Start = 0x10300, End = 0x10380, Scope = f.Start.Scope };
            f.Function.End = preheader.End; f.Function.Blocks.Insert(1, preheader);
            Node[] move = f.Start.Nodes.Where(n => ReferenceEquals(n, f.Table.In[0]) || ReferenceEquals(n, f.Table) ||
                n.Op == Op.Add && n.Type == VT.I64 && n.In.Length == 2 && ReferenceEquals(n.In[0], f.Table)).ToArray();
            foreach (Node node in move)
            {
                f.Start.Nodes.Remove(node); preheader.Nodes.Add(node); node.Block = preheader;
                node.Addr = preheader.Start + (ulong)(4 * (preheader.Nodes.Count - 1));
            }
            f.Add(preheader, Op.Jump, VT.None);
            preheader.Preds.Add(f.Start); preheader.Succs.Add(f.Header);
            f.Start.Succs[f.Start.Succs.IndexOf(f.Header)] = preheader;
            f.Header.Preds[f.Header.Preds.IndexOf(f.Start)] = preheader;
        }
        Node initial = f.Count;
        if (duplicate)
        {
            initial = f.Insert(preheader.Terminator!, Op.ZExt, initialType, f.Count.In[0]);
            initial.Addr = preheader.Terminator!.Addr;
            f.Remaining.In[f.Header.Preds.IndexOf(preheader)] = initial;
        }
        if (reverse)
        {
            Node condition = f.Start.Terminator!.In[0];
            condition.Op = Op.CmpEq; condition.In = [zero, f.Count]; f.Start.Succs.Reverse();
            f.Function.Blocks.Reverse(1, f.Function.Blocks.Count - 1);
        }
        for (int i = 0; i < f.Function.Blocks.Count; i++) f.Function.Blocks[i].Id = i;
        return new(f, preheader, initial, f.Count, f.Count.In[0], zero);
    }

    private static RetainedInterfaceSearchProof.Match? Find(Shape s) =>
        RetainedInterfaceSearchProof.Find(s.F.Dispatch, s.F.Analysis.Klass, s.F.Analysis.Helpers.KindAt, s.F.Function);
    private static HirBuilder Build(Fixture f, out HMethod body)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        body = builder.Build(); _graphs++; return builder;
    }
    private static TypedInterfaceIntegerSnapshot.Epoch CapturedEpoch(HirBuilder builder) =>
        (TypedInterfaceIntegerSnapshot.Epoch)typeof(TypedInterfaceSearchCollapse).GetField("_epoch", Fixture.Private)!
            .GetValue(builder.TypedInterfaceSearchCollapses.Single())!;
    private static int Fold(Fixture f, HirBuilder builder) => TypedInterfaceSearchCollapse.Fold(
        f.Function, builder.TypedInterfaceSearchCollapses, f.Analysis.Klass, f.Analysis.Helpers.KindAt);
}
