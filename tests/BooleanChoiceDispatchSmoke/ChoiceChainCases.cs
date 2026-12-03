using System.Collections;
using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// The first complete lookup records the shared graph epoch before a later
// native Boolean choice is lowered. A single-call fixture cannot expose this.
internal static class ChoiceChainCases
{
    internal static (int Positive, int Negative, int Builders, int Runtime) Run()
    {
        int positive = 0, negative = 0, builders = 0, runtime = 0;
        foreach (bool reverse in new[] { false, true })
        {
            var chain = new ChoiceChainFixture(reverse);
            HMethod built = chain.Choice.Build(); builders += chain.Choice.BuildRounds;
            Program.Check(chain.Choice.Settled && Program.Expressions(built).OfType<HCall>().Count(
                c => ReferenceEquals(c.Method, chain.Choice.F.Invoke)) == 2,
                "both earlier constant and later choice are actual typed calls in the same builder");
            chain.CheckEpochs();
            Program.Check(chain.TrimInteger() == 10,
                "the actual integer-snapshot consumer removes five unused registers at each call");
            DeadCode.Run(chain.Choice.F.Function);
            chain.Choice.Build(); builders += chain.Choice.BuildRounds;
            chain.CheckEpochs(integerExpected: 0);
            Program.Check(chain.Fold() == 2, "both old and new lookup regions fold after the real trim/rebuild");
            DeadCode.Run(chain.Choice.F.Function);
            HMethod complete = chain.Choice.F.Build(); builders++;
            Program.Check(complete.Problems.Count == 0 && complete.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(complete).OfType<HOpaque>().Any(),
                "the complete two-call body has no retained lookup placeholder: " + string.Join("; ", complete.Problems));
            runtime += ChoiceRuntime.Verify(chain.Choice, complete, invocationCount: 2);
            positive++;
        }
        // Keep the production epoch strict, including a detached allocation.
        // This is the precise operation the old general bool narrowing performed.
        {
            var chain = new ChoiceChainFixture(); chain.Choice.Build(); builders += chain.Choice.BuildRounds;
            chain.CheckEpochs();
            chain.Choice.F.Function.NewNode(Op.Trunc, VT.I8, new Block(), chain.Choice.Phi);
            Program.Check(chain.TrimInteger() == 0 && chain.Fold() == 0,
                "an allocation after capture still invalidates both original epoch consumers");
            negative++;
        }
        foreach (var (name, mutate) in new (string, Action<ChoiceFixture>)[] {
            ("zero-or-two", c => c.One.Imm = 2),
            ("changed-zero", c => c.Zero.Imm = 1),
            ("foreign-incoming-edge", c => ChoiceFixture.Link(c.Entry, c.F.Join)),
            ("changed-native-copy", c => c.Image.Put(c.Physical.Addr, 0x2A1403E1u)),
            ("different-physical-snapshot", c => c.PhysicalMeaning(new HLocal(new HVar { Type = c.F.Long }) { Type = c.F.Long })),
            ("materialized-physical", c => c.MaterializePhysical()),
            ("changed-phi-type", c => c.Meaning.Type = c.F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean))
        })
        {
            var c = new ChoiceFixture(); c.Build(); builders += c.BuildRounds;
            Program.Check(ReferenceEquals(Value(c), c.Meaning), name + ": current accepted choice is the exact original HLocal");
            mutate(c);
            Program.Check(Value(c) == null && !c.Accepted(), name + ": stale acceptance cannot bypass the original refusal");
            negative++;
        }
        {
            var c = new ChoiceFixture(); c.Build(); builders += c.BuildRounds;
            int clock = c.F.Function.NextId;
            Program.Check(ReferenceEquals(Value(c), c.Meaning) && c.F.Function.NextId == clock,
                "consuming the accepted Boolean local allocates no scratch MIR");
            Program.Check(Value(c, current: c.F.Lookup) == null,
                "a different actual call cannot borrow this call's Boolean acceptance"); negative++;
            Program.Check(Value(c, physical: c.Phi) == null,
                "the original Phi is not an interchangeable physical argument key"); negative++;
            Program.Check(Value(c, expected: c.F.Long) == null,
                "non-Boolean consumers keep their existing conversion"); negative++;
            Program.Check(Value(c, peeking: true) == null,
                "speculative inspection cannot use an actual invocation acceptance"); negative++;
            ((IDictionary)typeof(HirBuilder).GetField("_booleanChoiceDispatchLocals", Fixture.Private)!
                .GetValue(c.LastBuilder)!).Clear();
            Program.Check(Value(c) == null,
                "even a valid shape needs an acceptance at this exact invocation first"); negative++;
        }
        return (positive, negative, builders, runtime);
    }

    private static HExpr? Value(ChoiceFixture c, Node? current = null, Node? physical = null,
        TypeSig? expected = null, bool peeking = false)
    {
        FieldInfo building = typeof(HirBuilder).GetField("_building", Fixture.Private)!;
        FieldInfo node = typeof(HirBuilder).GetField("_node", Fixture.Private)!;
        FieldInfo peek = typeof(HirBuilder).GetField("_peeking", Fixture.Private)!;
        object? oldBuilding = building.GetValue(c.LastBuilder), oldNode = node.GetValue(c.LastBuilder), oldPeek = peek.GetValue(c.LastBuilder);
        try
        {
            building.SetValue(c.LastBuilder, true); node.SetValue(c.LastBuilder, current ?? c.F.Dispatch);
            peek.SetValue(c.LastBuilder, peeking ? 1 : 0);
            return (HExpr?)typeof(HirBuilder).GetMethod("BooleanChoiceDispatchValue", Fixture.Private)!
                .Invoke(c.LastBuilder, [physical ?? c.Physical, expected ?? c.F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)]);
        }
        finally { building.SetValue(c.LastBuilder, oldBuilding); node.SetValue(c.LastBuilder, oldNode); peek.SetValue(c.LastBuilder, oldPeek); }
    }
}

internal sealed class ChoiceChainFixture
{
    internal readonly ChoiceFixture Choice;
    internal readonly Node EarlierCall;
    private static readonly Type Collapse = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.TypedInterfaceSearchCollapse", true)!;
    private static readonly Type Integer = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.TypedInterfaceIntegerSnapshot", true)!;

    internal ChoiceChainFixture(bool reverse = false)
    {
        Choice = new ChoiceFixture(reverse: reverse);
        Fixture f = Choice.F;
        Block[] originals = [f.Start, f.Header, f.Latch, f.Slow, f.Fast, f.Join];
        const ulong shift = 0xC00;
        var blocks = originals.ToDictionary(b => b, b => new Block { Start = b.Start - shift, End = b.End - shift, Scope = b.Scope });
        var nodes = new Dictionary<Node, Node>();
        Node after = f.Join.Nodes.Single(n => n.Aux is CallInfo ci && ci.Target == Choice.After.Address);
        bool Kept(Node n) => !ReferenceEquals(n, Choice.Phi) && !ReferenceEquals(n, after) &&
            !(n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], after)) && n.Op != Op.Return;
        foreach (Block old in originals)
        {
            Block fresh = blocks[old];
            foreach (Node n in old.Phis.Concat(old.Nodes).Where(Kept))
            {
                Node copy = f.Function.NewNode(n.Op, n.Type, fresh);
                copy.Imm = n.Imm; copy.Addr = n.Addr == 0 ? 0 : n.Addr - shift;
                copy.Aux = n.Aux is CallInfo ci ? new CallInfo { Target = ci.Target, Indirect = ci.Indirect,
                    NoReturn = ci.NoReturn, Intrinsic = ci.Intrinsic, Slots = [.. ci.Slots] } : n.Aux;
                nodes.Add(n, copy);
                if (old.Phis.Contains(n)) fresh.Phis.Add(copy); else fresh.Nodes.Add(copy);
            }
            foreach (Block successor in old.Succs) if (blocks.TryGetValue(successor, out Block? mapped)) fresh.Succs.Add(mapped);
            foreach (Block predecessor in old.Preds) if (blocks.TryGetValue(predecessor, out Block? mapped)) fresh.Preds.Add(mapped);
            for (ulong pc = old.Start; pc < old.End; pc += 4) Choice.Image.Put(pc - shift, Choice.Image.U32(pc));
        }
        foreach ((Node original, Node copy) in nodes)
        {
            if (ReferenceEquals(original, Choice.Physical))
            { copy.Op = Op.Const; copy.Type = VT.I64; copy.Imm = 1; copy.In = []; }
            else copy.In = original.In.Select(n => nodes.GetValueOrDefault(n, n)).ToArray();
        }
        EarlierCall = nodes[f.Dispatch];
        f.Add(blocks[f.Join], Op.Jump, VT.None).Addr = blocks[f.Join].End - 4;
        ChoiceFixture.Link(blocks[f.Join], Choice.Entry);
        Choice.Image.Put(blocks[f.Join].End - 4, ChoiceImage.Branch(blocks[f.Join].End - 4, Choice.Entry.Start));
        Choice.Image.Put(nodes[Choice.Physical].Addr, 0x52800021u); // actual early MOV W1,#1
        Choice.Image.Put(blocks[f.Start].End - 4, ChoiceImage.Conditional(blocks[f.Start].End - 4, blocks[f.Slow].Start));
        Choice.Image.Put(blocks[f.Header].End - 4, ChoiceImage.Conditional(blocks[f.Header].End - 4, blocks[f.Fast].Start));
        Choice.Image.Put(blocks[f.Latch].End - 4, ChoiceImage.Conditional(blocks[f.Latch].End - 4, blocks[f.Header].Start));
        foreach (Block old in new[] { f.Fast, f.Slow })
            Choice.Image.Put(blocks[old].End - 4, ChoiceImage.Branch(blocks[old].End - 4, blocks[f.Join].Start));
        f.Function.Blocks.InsertRange(0, originals.Select(b => blocks[b]));
        for (int i = 0; i < f.Function.Blocks.Count; i++) f.Function.Blocks[i].Id = i;
        f.Model.MethodsByAddress.Remove(f.Function.Address);
        f.Function.Address = f.Caller.Address = blocks[f.Start].Start;
        f.Model.MethodsByAddress[f.Function.Address] = [f.Caller];
        foreach (Node call in new[] { EarlierCall, f.Dispatch })
        {
            var inputs = call.In.Take(5).ToList();
            for (int i = 4; i <= 8; i++)
            { Node extra = f.Function.NewNode(Op.Const, VT.I64, null); extra.Imm = 100 + i; inputs.Add(extra); }
            call.In = inputs.ToArray();
            ((CallInfo)call.Aux!).Slots = [new(ArgSlotKind.Target, 0), .. Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i))];
        }
        Program.Check(Choice.Proven(), "later native 0/1 argument remains fully proved in the complete two-call CFG");
    }

    private object Captures(string property) => typeof(HirBuilder).GetProperty(property, Fixture.Private)!.GetValue(Choice.LastBuilder)!;
    internal void CheckEpochs(int integerExpected = 2)
    {
        object[] searches = ((IEnumerable)Captures("TypedInterfaceSearchCollapses")).Cast<object>().ToArray();
        object[] integers = ((IEnumerable)Captures("TypedInterfaceIntegerSnapshots")).Cast<object>().ToArray();
        Program.Check(searches.Length == 2 && integers.Length == integerExpected,
            "both invocations actually recorded their successful-invocation witnesses");
        foreach (object proof in searches.Concat(integers))
        {
            object epoch = proof.GetType().GetField("_epoch", Fixture.Private)!.GetValue(proof)!;
            int captured = (int)epoch.GetType().GetField("_nextId", Fixture.Private)!.GetValue(epoch)!;
            Program.Check(captured == Choice.F.Function.NextId,
                "a later canonical Boolean lowering leaves the earlier capture's exact NextId unchanged");
        }
        Program.Check(searches.Select(p => (Node)p.GetType().GetField("_call", Fixture.Private)!.GetValue(p)!)
            .ToHashSet().SetEquals([EarlierCall, Choice.F.Dispatch]), "witnesses belong to the two exact original calls");
    }
    internal int TrimInteger() => (int)Integer.GetMethod("Trim", BindingFlags.Static | BindingFlags.NonPublic)!
        .Invoke(null, [Choice.F.Function, Captures("TypedInterfaceIntegerSnapshots")])!;
    internal int Fold()
    {
        MethodInfo method = Collapse.GetMethod("Fold", BindingFlags.Static | BindingFlags.NonPublic)!;
        Delegate kind = Delegate.CreateDelegate(method.GetParameters()[3].ParameterType, Choice.F.Analysis.Helpers,
            Choice.F.Analysis.Helpers.GetType().GetMethod("KindAt", BindingFlags.Instance | BindingFlags.Public)!);
        return (int)method.Invoke(null, [Choice.F.Function, Captures("TypedInterfaceSearchCollapses"), Choice.F.Analysis.Klass, kind, null])!;
    }
}
