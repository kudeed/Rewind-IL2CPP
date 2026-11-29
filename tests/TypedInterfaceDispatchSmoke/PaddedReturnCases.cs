using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

internal static class PaddedReturnCases
{
    internal static void Run()
    {
        int start = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (string flow in new[] { "direct", "phi", "phi-chain", "diamond" })
        {
            Fixture f = Create(flow);
            string before = f.IrSnapshot();
            HMethod body = f.Build();
            Program.Check(before == f.IrSnapshot(), flow + ": return proof never mutates MIR");
            HCall[] calls = Program.Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
            Program.Check(calls.Length == 1 && calls[0].Virtual && calls[0].Type?.Key == f.Pair.Sig.Key,
                flow + ": the padded aggregate has one real typed interface invocation");
            Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text is "call_indirect" or "unknown_call_return_x1"),
                flow + ": both physical lanes have typed meanings");
            Program.Check(body.UnidentifiedNativeCalls.Count == 1 &&
                body.UnidentifiedNativeCalls[0].TargetAddress == Fixture.Helper &&
                Program.Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1,
                flow + ": unresolved native lookup effects and diagnostics remain");
            Program.Check(body.Notes.Count(n => n.StartsWith("typed interface invocation at ", StringComparison.Ordinal)) == 1,
                flow + ": only the invocation is proved");
            HStmt invocation = body.Blocks.SelectMany(b => b.Statements)
                .Single(s => Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)));
            Program.Check(invocation.Address == Fixture.DispatchAddress, flow + ": invocation stays at its original address");
            runtime += PaddedReturnRuntime.Verify(f, body, flow == "diamond");
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("different-caller-return-type", f => f.Caller.ReturnType = f.Long),
            ("swapped-return-lanes", f => Return(f).In = [f.Second, f.First]),
            ("duplicate-return-lane", f => Return(f).In = [f.First, f.First]),
            ("arithmetic-on-padded-lane", f =>
            {
                Node ret = Return(f), one = f.Constant(f.Join, 1);
                ret.In[1] = f.Insert(ret, Op.Add, VT.I64, f.Second, one);
            }),
            ("arithmetic-even-when-otherwise-returned", f =>
            {
                Node ret = Return(f);
                Node raw = f.Insert(ret, Op.Call, VT.None, f.Second);
                raw.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("stored-padding", f =>
            {
                Node ret = Return(f);
                f.Insert(ret, Op.Store, VT.None, f.PayloadNode, f.Second);
            }),
            ("truncated-and-extended-lane", f =>
            {
                Node ret = Return(f);
                Node low = f.Insert(ret, Op.Trunc, VT.I16, f.Second);
                ret.In[1] = f.Insert(ret, Op.ZExt, VT.I64, low);
            }),
            ("interior-padding", f => f.PairFields[0].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.U4)),
            ("overlapping-fields", f => f.PairFields[1].Offset = 20),
            ("open-field-layout", f => f.PairFields[1].Type = new OpaqueSig(SigKind.Unknown, "unknown-padded-field")),
            ("interface-only-receiver", f => f.Caller.Parameters[0].Type = f.Interface.Sig)
        })
        {
            Fixture f = Create("direct"); change(f); Rejected(f, name); negative++;
        }

        Fixture rawBaseline = new();
        rawBaseline.PairFields[1].Type = rawBaseline.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        Rejected(rawBaseline, "original-padded-secondary-word-raw-math"); negative++;

        Fixture phiRaw = Create("phi");
        Block end = phiRaw.Function.Blocks[^1];
        Node phiReturn = end.Nodes.Single(n => n.Op == Op.Return);
        Node add = phiRaw.Insert(phiReturn, Op.Add, VT.I64, phiReturn.In[1], phiRaw.Constant(end, 1));
        phiReturn.In[1] = add;
        Rejected(phiRaw, "raw-observation-after-phi"); negative++;

        Fixture crossed = Create("diamond");
        Block crossedEnd = crossed.Function.Blocks[^1];
        crossedEnd.Phis[0].In[1] = crossed.Second;
        Rejected(crossed, "crossed-phi-return-lanes"); negative++;

        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "typed-interface-padded-return", positive, negative,
            checks = Program.Checks - start, runtime_cases = runtime,
            scope = "typed-invocation-and-return-only; native lookup remains explicit",
            actual_game_hits_claimed = 0
        }));
    }

    internal static Fixture Create(string flow)
    {
        var f = new Fixture();
        f.PairFields[0].Type = f.Payload.Sig;
        f.PairFields[1].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        f.Caller.ReturnType = f.Pair.Sig;
        int end = f.Join.Nodes.IndexOf(f.Second) + 1;
        foreach (Node removed in f.Join.Nodes.Skip(end)) removed.Dead = true;
        f.Join.Nodes.RemoveRange(end, f.Join.Nodes.Count - end);
        if (flow == "direct")
        {
            f.Add(f.Join, Op.Return, VT.None, f.First, f.Second);
            return f;
        }
        if (flow is "phi" or "phi-chain")
        {
            Block first = Block(f);
            f.Add(f.Join, Op.Jump, VT.None); Link(f.Join, first);
            Node lo = Phi(f, first, f.First), hi = Phi(f, first, f.Second);
            if (flow == "phi-chain")
            {
                Block next = Block(f); f.Add(first, Op.Jump, VT.None); Link(first, next);
                lo = Phi(f, next, lo); hi = Phi(f, next, hi); first = next;
            }
            f.Add(first, Op.Return, VT.None, lo, hi);
            return f;
        }
        if (flow != "diamond") throw new ArgumentOutOfRangeException(nameof(flow));
        Block yes = Block(f), no = Block(f), join = Block(f);
        Node condition = f.Add(f.Join, Op.CmpNe, VT.I1, f.Function.Params[1], f.Constant(f.Join, 0));
        f.Add(f.Join, Op.Branch, VT.None, condition); Link(f.Join, yes); Link(f.Join, no);
        f.Add(yes, Op.Jump, VT.None); Link(yes, join);
        Node fallback = f.Constant(no, -12345);
        f.Add(no, Op.Jump, VT.None); Link(no, join);
        Node firstPhi = Phi(f, join, f.First, f.PayloadNode), secondPhi = Phi(f, join, f.Second, fallback);
        f.Add(join, Op.Return, VT.None, firstPhi, secondPhi);
        return f;
    }

    private static void Rejected(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": rejection leaves MIR unchanged");
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)),
            name + ": no guessed typed dispatch");
        Program.Check(Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            name + ": original indirect-call diagnostic remains");
    }

    private static Node Return(Fixture f) => f.Join.Nodes.Single(n => n.Op == Op.Return);
    private static Block Block(Fixture f)
    {
        int id = f.Function.Blocks.Count;
        var block = new Block { Id = id, Start = 0x20000UL + (ulong)id * 0x80, End = 0x20080UL + (ulong)id * 0x80 };
        f.Function.Blocks.Add(block); f.Function.End = block.End; return block;
    }
    private static Node Phi(Fixture f, Block block, params Node[] inputs)
    {
        Node phi = f.Function.NewNode(Op.Phi, VT.I64, block, inputs); block.Phis.Add(phi); return phi;
    }
    private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
}
