using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

internal static class SplitSearchCases
{
    private static void Check(bool condition, string message)
    { Program.Check(condition, message); }

    internal static void Run()
    {
        int positive = 0, negative = 0, runtime = 0;
        foreach (var (name, split, indexed, innerBias, wideCount, wideIndex, reverse, multiply) in new[]
        {
            ("retained-six-pointer", false, false, false, false, false, false, false),
            ("retained-six-indexed", false, true, false, false, false, false, false),
            ("six-associated-bias", false, true, true, false, false, false, false),
            ("split-pointer", true, false, false, false, false, false, false),
            ("split-indexed", true, true, false, false, false, false, false),
            ("split-associated-bias", true, true, true, false, false, false, false),
            ("split-wide-count", true, true, true, true, false, false, true),
            ("split-wide-index", true, true, true, true, true, false, true),
            ("split-reversed-entry", true, true, true, true, false, true, true)
        })
        {
            var shape = Make(split, indexed, innerBias, wideCount, wideIndex, reverse, multiply);
            HMethod body = Accepted(shape, name); positive++;
            if (name == "split-associated-bias" || name == "split-wide-count")
                runtime += EmittedFragment.Verify(shape.Fixture, body);
        }
        var splitLatch = Make(splitLoopLatch: true);
        Accepted(splitLatch, "split-loop-check-and-backedge-body"); positive++;

        var commuted = Make();
        (commuted.Fixture.Cursor.In[0], commuted.Fixture.Cursor.In[1]) =
            (commuted.Fixture.Cursor.In[1], commuted.Fixture.Cursor.In[0]);
        Accepted(commuted, "split-commuted-sum"); positive++;

        // Changed topology is checked at the matcher boundary. Invalid IR is never
        // passed off as a general HirBuilder acceptance test.
        foreach (var (name, mutate) in new (string, Action<Shape>)[]
        {
            ("extra-preheader-predecessor", s => s.Preheader.Preds.Add(s.Fixture.Fast)),
            ("extra-preheader-successor", s => s.Preheader.Succs.Add(s.Fixture.Slow)),
            ("preheader-not-unconditional", s => s.Preheader.Terminator!.Op = Op.Branch),
            ("preheader-wrong-successor", s => s.Preheader.Succs[0] = s.Fixture.Slow),
            ("bypass-count-guard", s => s.Fixture.Start.Succs[0] = s.Fixture.Header),
            ("reversed-zero-count-edge", s => s.Fixture.Start.Succs.Reverse()),
            ("extra-miss-predecessor", s => s.Fixture.Slow.Preds.Add(s.Preheader)),
            ("duplicate-header-predecessor", s => s.Fixture.Header.Preds[0] = s.Fixture.Latch),
            ("scope-crossing-preheader", s => s.Preheader.Scope = 0),
            ("class-load-after-count-guard", s => s.Fixture.Klass.Block = s.Preheader),
            ("count-load-after-count-guard", s => s.Fixture.Count.In[0].Block = s.Preheader),
            ("table-load-before-count-guard", s => s.Fixture.Table.Block = s.Fixture.Start),
            ("different-table-class", s => s.Fixture.Table.In[0].In[0] = s.Fixture.ReceiverNode),
            ("different-count-class", s => s.Fixture.Count.In[0].In[0].In[0] = s.Fixture.ReceiverNode),
            ("wrong-count-width", s => s.Fixture.Count.In[0].Type = VT.I32),
            ("signed-count", s => s.Fixture.Count.Op = Op.SExt),
            ("narrow-remaining-count", s => s.Fixture.Count.Type = s.Fixture.Remaining.Type = s.Fixture.Step.Type = VT.I16),
            ("count-offset", s => s.Fixture.Count.In[0].In[0].In[1].Imm = 0x12C),
            ("count-step", s => s.Fixture.Step.In[1].Imm = 2),
            ("count-step-in-preheader", s => s.Fixture.Step.Block = s.Preheader),
            ("cursor-bias", s => s.BaseWithBias!.In[1].Imm = 16),
            ("cursor-stride", s => s.Scale!.In[1].Imm = 32),
            ("cursor-narrow-multiply", s => s.Scale!.Type = VT.I32),
            ("cursor-narrow-base", s => s.BaseWithBias!.Type = VT.I32),
            ("signed-index-extension", s => s.Scale!.In[0].Op = Op.SExt),
            ("missing-index-extension", s => s.Scale!.In[0] = s.Index!),
            ("index-initial-one", s => s.Index!.In[0].Imm = 1),
            ("index-initial-width", s => s.Index!.In[0].Type = VT.I64),
            ("index-step-two", s => s.Fixture.Advance.In[1].Imm = 2),
            ("index-step-in-preheader", s => s.Fixture.Advance.Block = s.Preheader),
            ("effect-in-preheader", s => Effect(s, s.Preheader, false)),
            ("store-in-preheader", s => Effect(s, s.Preheader, true)),
            ("effect-after-class-read", s => Effect(s, s.Fixture.Start, false)),
            ("store-after-class-read", s => Effect(s, s.Fixture.Start, true)),
            ("dead-miss-helper", s => s.Fixture.Lookup.Dead = true),
            ("unused-miss-result", s => s.Fixture.Entry.In[1] = s.Fixture.FastEntry),
            ("ambiguous-join", s => { s.Fixture.Join.Preds.Add(s.Preheader); s.Fixture.Entry.In = s.Fixture.Entry.In.Append(s.Fixture.FastEntry).ToArray(); }),
            ("unknown-miss-helper", s => ((CallInfo)s.Fixture.Lookup.Aux!).Target = 0xDEAD),
            ("changed-interface-key", s => s.Fixture.Header.Terminator!.In[0].In[1] = s.Fixture.Klass),
            ("changed-dispatch-receiver", s => s.Fixture.Dispatch.In[1] = s.Fixture.PayloadNode),
            ("wrong-slot", s => s.Fixture.Lookup.In[2].Imm = 1),
            ("dead-entry", s => s.Fixture.Entry.Dead = true),
            ("dead-dispatch", s => s.Fixture.Dispatch.Dead = true)
        })
        {
            Shape s = Make(); mutate(s); Fixture f = s.Fixture; string before = f.IrSnapshot();
            Check(RetainedInterfaceSearchProof.Find(f.Dispatch, f.Analysis.Klass, f.Analysis.Helpers.KindAt) == null, name);
            Check(before == f.IrSnapshot(), name + ": refusal leaves every edge, node and input unchanged");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Shape>)[]
        {
            ("split-loop-body-extra-successor", s => s.LoopBody!.Succs.Add(s.Fixture.Slow)),
            ("split-loop-body-extra-predecessor", s => s.LoopBody!.Preds.Add(s.Fixture.Start)),
            ("split-loop-body-not-unconditional", s => s.LoopBody!.Terminator!.Op = Op.Branch)
        })
        {
            Shape s = Make(splitLoopLatch: true); mutate(s); Fixture f = s.Fixture; string before = f.IrSnapshot();
            Check(RetainedInterfaceSearchProof.Find(f.Dispatch, f.Analysis.Klass, f.Analysis.Helpers.KindAt) == null, name);
            Check(before == f.IrSnapshot(), name + ": refusal leaves every edge, node and input unchanged");
            negative++;
        }

        // A successful search-shape proof is not sufficient to bind a typed call.
        // Keep the exact receiver, full return-layout and live-lane gates unchanged.
        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("object-only-receiver", f => f.Caller.Parameters[0].Type = f.Object.Sig),
            ("padded-return-word", f => f.PairFields[1].Type = f.Model.Sigs.Primitive(Rewind.Runtime.Il2CppTypeEnum.U2)),
            ("wrong-descriptor", f => f.Descriptor.In[0].In[1].Imm = 16),
            ("unbound-floating-argument", f => ((CallInfo)f.Dispatch.Aux!).Slots[2] = new(ArgSlotKind.FloatReg, 0))
        })
        {
            Shape s = Make(); Fixture f = s.Fixture; mutate(f);
            Check(RetainedInterfaceSearchProof.Find(f.Dispatch, f.Analysis.Klass, f.Analysis.Helpers.KindAt) != null,
                name + ": independent structural proof still holds");
            string before = f.IrSnapshot(); HMethod body = f.Build();
            Check(before == f.IrSnapshot(), name + ": rejected typing does not rewrite the search");
            Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)),
                name + ": no guessed typed invocation");
            Check(Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect") && body.Problems.Count > 0,
                name + ": explicit indirect-call gap remains");
            negative++;
        }
        Console.WriteLine($"SPLIT_INTERFACE_SEARCH_PASS checks={Program.Checks} positive={positive} negative={negative} runtime_cases={runtime}; retained_search_and_slow_effect_not_executable_claims");
    }

    private static HMethod Accepted(Shape s, string name)
    {
        Fixture f = s.Fixture; string before = f.IrSnapshot();
        var proof = RetainedInterfaceSearchProof.Find(f.Dispatch, f.Analysis.Klass, f.Analysis.Helpers.KindAt);
        Check(proof != null && ReferenceEquals(proof.Start, f.Start) && ReferenceEquals(proof.Header, f.Header) &&
            ReferenceEquals(proof.Receiver, f.ReceiverNode) && ReferenceEquals(proof.Lookup, f.Lookup),
            name + ": exact class/count guard, original receiver and miss call are bound");
        Check(before == f.IrSnapshot(), name + ": search proof never rewrites input IR");
        HMethod body = f.Build();
        Check(before == f.IrSnapshot(), name + ": building preserves every predecessor, node and input");
        HCall[] calls = Program.Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Check(calls.Length == 1 && calls[0].Virtual && calls[0].Arguments.Length == 2 &&
            calls[0].This?.Type?.Key == f.Receiver.Sig.Key, name + ": one typed invocation uses proven receiver and ABI");
        Check(!Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text is "call_indirect" or "unknown_call_return_x1"),
            name + ": fully described fixture return lanes are recovered");
        Check(body.UnidentifiedNativeCalls.Count == 1 && body.UnidentifiedNativeCalls[0].TargetAddress == Fixture.Helper &&
            body.Problems.Count > 0 && Program.Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1,
            name + ": native miss-helper effect and observation remain once, with its gap");
        Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1,
            name + ": original producer remains once");
        Check(body.Notes.Count(n => n.StartsWith("typed interface invocation at ", StringComparison.Ordinal)) == 1,
            name + ": only complete typed proof is recorded");
        HBlock join = body.Blocks.Single(b => b.Id == f.Join.Id);
        int invoked = join.Statements.FindIndex(st => Program.Expressions(st).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)));
        Check(invoked >= 0 && join.Statements[invoked].Address == Fixture.DispatchAddress,
            name + ": invocation retains its native join and origin");
        int prior = -1;
        foreach (Node read in new[] { f.Pointer, f.Descriptor }.OrderBy(n => f.Join.Nodes.IndexOf(n)))
        {
            int[] at = join.Statements.Select((st, index) => (st, index))
                .Where(x => x.st.Address == read.Addr && Program.Expressions(x.st).OfType<HOpaque>().Any(o => o.Text == "load8"))
                .Select(x => x.index).ToArray();
            Check(at.Length == 1 && at[0] > prior && at[0] < invoked,
                name + ": original function/descriptor reads occur once before invocation in original order");
            prior = at[0];
        }
        return body;
    }

    private static Shape Make(bool split = true, bool indexed = true, bool innerBias = true,
        bool wideCount = true, bool wideIndex = false, bool reverse = false, bool multiply = true,
        bool splitLoopLatch = false)
    {
        var f = new Fixture(indexed: indexed, reversePhi: reverse);
        if (wideCount)
        {
            f.Count.Type = f.Remaining.Type = f.Step.Type = VT.I64;
            f.Step.In[1].Type = VT.I64;
            f.Start.Terminator!.In[0].In[1].Type = VT.I64;
            f.Latch.Terminator!.In[0].In[1].Type = VT.I64;
        }
        Node? scale = null, index = null, bias = null;
        if (indexed)
        {
            Node sum = f.Cursor.In[0];
            scale = sum.In[1]; index = scale.In[0].In[0];
            if (multiply) { scale.Op = Op.Mul; scale.In[1].Imm = 16; }
            if (wideIndex)
            {
                index.Type = f.Advance.Type = f.Advance.In[1].Type = index.In[0].Type = VT.I64;
                scale.In[0] = index;
            }
            if (innerBias)
            {
                sum.In = [f.Table, f.Cursor.In[1]];
                f.Cursor.In = [sum, scale]; bias = sum;
            }
        }
        Block preheader = f.Start;
        if (split)
        {
            preheader = new Block { Id = 6, Start = 0x10300, End = 0x10380, Scope = f.Start.Scope };
            f.Function.End = preheader.End;
            f.Function.Blocks.Insert(1, preheader);
            // Move only the original table-address/load and initial cursor address.
            // Their constants and already-proved class read remain dominated by Start.
            Node[] move = f.Start.Nodes.Where(n => ReferenceEquals(n, f.Table.In[0]) || ReferenceEquals(n, f.Table) ||
                n.Op == Op.Add && n.Type == VT.I64 && n.In.Length == 2 && ReferenceEquals(n.In[0], f.Table)).ToArray();
            foreach (Node n in move)
            {
                f.Start.Nodes.Remove(n); preheader.Nodes.Add(n); n.Block = preheader;
                n.Addr = preheader.Start + (ulong)(4 * (preheader.Nodes.Count - 1));
            }
            f.Add(preheader, Op.Jump, VT.None);
            preheader.Preds.Add(f.Start); preheader.Succs.Add(f.Header);
            f.Start.Succs[f.Start.Succs.IndexOf(f.Header)] = preheader;
            f.Header.Preds[f.Header.Preds.IndexOf(f.Start)] = preheader;
            // HirBuilder numbers HIR blocks in Function.Blocks order. Keep this new
            // fixture's MIR IDs aligned so both the origin and emitted-fragment checks
            // inspect the real join, without changing any CFG object reference.
            for (int i = 0; i < f.Function.Blocks.Count; i++) f.Function.Blocks[i].Id = i;
        }
        Block? loopBody = null;
        if (splitLoopLatch)
        {
            loopBody = new Block { Id = f.Function.Blocks.Count, Start = 0x10300, End = 0x10380, Scope = f.Latch.Scope };
            f.Function.End = loopBody.End;
            f.Function.Blocks.Add(loopBody);
            foreach (Node node in new[] { f.Step, f.Advance })
            {
                f.Latch.Nodes.Remove(node); loopBody.Nodes.Add(node); node.Block = loopBody;
                node.Addr = loopBody.Start + (ulong)(4 * (loopBody.Nodes.Count - 1));
            }
            Node compare = f.Latch.Terminator!.In[0];
            compare.In = [f.Remaining, f.Constant(f.Latch, 1, VT.I32)];
            f.Latch.Succs[0] = loopBody;
            f.Header.Preds[f.Header.Preds.IndexOf(f.Latch)] = loopBody;
            loopBody.Preds.Add(f.Latch); loopBody.Succs.Add(f.Header);
            f.Add(loopBody, Op.Jump, VT.None);
        }
        return new Shape(f, preheader, index, scale, bias, loopBody);
    }

    private static void Effect(Shape s, Block block, bool store)
    {
        Fixture f = s.Fixture;
        Node n = f.Insert(block.Terminator!, store ? Op.Store : Op.Call, VT.None, f.ReceiverNode, f.Argument);
        if (!store) n.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
    }

    private sealed record Shape(Fixture Fixture, Block Preheader, Node? Index, Node? Scale, Node? BaseWithBias, Block? LoopBody);
}
