using System.Collections.Concurrent;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    internal static int Checks;
    internal static void Check(bool condition, string message)
    {
        Checks++;
        if (!condition) throw new InvalidOperationException(message);
    }

    private static void Main(string[] args)
    {
        if (args is ["--v17-untaken-aggregate-stack-only"])
        {
            UntakenAggregateStackCases.Run();
            return;
        }
        if (args is ["--v17-cross-block-paired-frames-only"])
        {
            CrossBlockPairedFrameCases.Run();
            return;
        }
        if (args is ["--v17-scalar-frame-lifetimes-only"])
        {
            ScalarFrameLifetimeCases.Run();
            return;
        }
        if (args is ["--v14-paired-frames-only"])
        {
            PairedFrameLifetimeCases.Run();
            PairedObjectBoundaryCases.Run();
            MixedFrameRegressionCases.Run();
            return;
        }
        if (args.Length != 0) throw new ArgumentException("Unknown paired return test selection");
        int positive = 0, negative = 0, runtime = 0;
        var g = new ThreeWayGraph();
        string before = g.F.IrSnapshot();
        HMethod body = g.F.Build();
        Check(before == g.F.IrSnapshot(), "whole-value forwarding leaves native SSA and CFG unchanged");
        Check(body.Notes.Count(IsPairNote) == 1, "three real incoming pairs become one whole managed return; notes=" + string.Join("; ", body.Notes) + "\n" + HirPrinter.Canonical(body));
        Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, g.F.Invoke)) == 1,
            "interface producer remains exactly once");
        Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, g.FromFailure)) == 1,
            "exception producer remains exactly once");
        Check(!Expressions(body).OfType<HField>().Any(f => g.F.PairFields.Contains(f.Field)),
            "completed aggregate forwarding has no private readonly payload field access");
        Check(body.Blocks.SelectMany(b => b.Statements).OfType<HReturn>() is { } returns &&
            returns.Count() == 1 && returns.Single().Value is HLocal returned && returned.Type?.Key == g.F.Pair.Sig.Key,
            "return uses the whole managed aggregate");
        Check(Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1,
            "the original unresolved miss helper is not erased by a return proof");
        runtime += RuntimeChecks.Verify(g, body);
        positive++;

        foreach (var (name, mutation) in new (string, Action<ThreeWayGraph>)[]
        {
            ("cross-call-token", x => x.High.In[0] = x.FailureHigh),
            ("duplicate-low-lane", x => x.High.In[0] = x.F.First),
            ("missing-secondary-lane", x => x.High.In[1] = x.F.Insert(x.Failure.Terminator!, Op.Undef, VT.I64)),
            ("mutable-static-value", x => x.Completed.Attrs &= unchecked((ushort)~FieldDef.InitOnly)),
            ("different-native-read-pcs", x => x.StaticHigh.Addr += 4),
            ("interior-padding", x => x.F.PairFields[1].Offset = 26),
            ("incorrect-first-field-width", x => x.F.PairFields[0].Type = x.F.Model.Sigs.Primitive(Il2CppTypeEnum.U4)),
            ("raw-token-arithmetic", x =>
            {
                Node ret = x.Return.Terminator!;
                ret.In[1] = x.F.Insert(ret, Op.Add, VT.I64, x.High, x.F.Constant(x.Return, 1));
            }),
            ("different-return-shape", x => x.F.Caller.ReturnType = x.F.Long)
        })
        {
            var rejected = new ThreeWayGraph(); mutation(rejected);
            string original = rejected.F.IrSnapshot(); HMethod h = rejected.F.Build();
            Check(original == rejected.F.IrSnapshot(), name + ": rejection does not alter MIR");
            Check(!h.Notes.Any(IsPairNote), name + ": incomplete provenance is not a whole aggregate proof");
            Check(Expressions(h).OfType<HCall>().Count(c => ReferenceEquals(c.Method, rejected.FromFailure)) == 1,
                name + ": a rejected return proof retains its real producer");
            negative++;
        }
        StaticPairSnapshotCases.Run();
        PairedFrameLifetimeCases.Run();
        PairedObjectBoundaryCases.Run();
        MixedFrameRegressionCases.Run();
        ScalarFrameLifetimeCases.Run();
        CrossBlockPairedFrameCases.Run();
        UntakenAggregateStackCases.Run();
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "paired-aggregate-return", pass = true, positive, negative, runtime_cases = runtime, checks = Checks,
            scope = "production-HirBuilder-MIR-and-emitted-managed-return-fragment; original-native-search-remains-OPEN",
            actual_game_hits_claimed = 0
        }));
        Console.WriteLine("PAIRED_AGGREGATE_RETURN_SMOKE_PASS");
    }

    private static bool IsPairNote(string note) => note.StartsWith("preserved complete paired aggregate return at ", StringComparison.Ordinal);
    internal static IEnumerable<HExpr> Expressions(HMethod body) => body.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions);
    internal static IEnumerable<HExpr> Expressions(HStmt statement) => statement switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } value } => Walk(value), HBranch b => Walk(b.Condition),
        HThrow { Exception: { } value } => Walk(value), HSwitch s => Walk(s.Value), _ => []
    };
    private static IEnumerable<HExpr> Walk(HExpr expression)
    {
        yield return expression;
        IEnumerable<HExpr> children = expression switch
        {
            HCall c => (c.This is { } receiver ? new[] { receiver } : []).Concat(c.Arguments),
            HField { Object: { } owner } => [owner], HConv c => [c.Operand], HUnary u => [u.Operand],
            HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right], HOpaque o => o.Operands,
            HAddressOf a => [a.Target], HTypeExpr { Operand: { } value } => [value], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr item in Walk(child)) yield return item;
    }
}

internal sealed class ThreeWayGraph
{
    internal readonly Fixture F = new();
    internal readonly TypeDef Provider;
    internal readonly MethodDef FromFailure;
    internal readonly FieldDef Completed;
    internal readonly Block Entry, Choose, Failure, Static, Return;
    internal readonly Node Low, High, FailureHigh, StaticHigh;
    internal const ulong FailureAddress = 0x7200;

    internal ThreeWayGraph()
    {
        // Build the real production MIR pipeline. The paired HIR is not supplied
        // by this fixture: its fields and whole-call witnesses must be recovered.
        F.PairFields[0].Type = F.Payload.Sig;
        F.PairFields[1].Type = F.Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        F.PairFields[0].Attrs = F.PairFields[1].Attrs = 1 | FieldDef.InitOnly;
        F.Caller.ReturnType = F.Pair.Sig;
        Provider = new TypeDef { Index = 6, Namespace = "Fixture", Name = "Provider", Assembly = F.Host.Assembly,
            Flags = 1 | TypeDef.Sealed, BaseType = F.Object.Sig };
        Provider.Sig = F.Model.Sigs.TypeDef(Provider); Provider.Assembly.Types.Add(Provider);
        FromFailure = new MethodDef { Index = 4, DeclaringType = Provider, Name = "FromFailure", Flags = 6 | MethodDef.Static,
            Slot = MethodDef.InvalidSlot, ReturnType = F.Pair.Sig, Address = FailureAddress, Parameters =
            [new() { Position = 0, Name = "number", Type = F.Long }, new() { Position = 1, Name = "payload", Type = F.Payload.Sig }] };
        Completed = new FieldDef { Index = 2, DeclaringType = Provider, Name = "Completed", Type = F.Pair.Sig,
            Offset = 0, Attrs = 6 | FieldDef.Static | FieldDef.InitOnly };
        Provider.Methods = [FromFailure]; Provider.Fields = [Completed];
        F.Model.Types = [.. F.Model.Types, Provider]; F.Model.Methods = [.. F.Model.Methods, FromFailure];
        F.Model.Fields = [.. F.Model.Fields, Completed]; F.Model.MethodsByAddress[FailureAddress] = [FromFailure];
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Fixture.Private)!.GetValue(F.Model)!;
        usages[0x6100] = new MetadataUsage(UsageKind.TypeInfo, Provider.Index) { Type = Provider.Sig };

        int cut = F.Join.Nodes.IndexOf(F.Second) + 1;
        foreach (Node removed in F.Join.Nodes.Skip(cut)) removed.Dead = true;
        F.Join.Nodes.RemoveRange(cut, F.Join.Nodes.Count - cut);
        Entry = Block(6); Choose = Block(7); Failure = Block(8); Static = Block(9); Return = Block(10);
        F.Function.Blocks.Remove(Entry); F.Function.Blocks.Insert(0, Entry);
        F.Function.Address = Entry.Start; F.Function.End = Return.End;
        Node selector = F.Function.Params[1];
        F.Add(Entry, Op.Branch, VT.None, F.Add(Entry, Op.CmpEq, VT.I1, selector, F.Constant(Entry, 0)));
        Link(Entry, F.Start); Link(Entry, Choose);
        F.Add(Choose, Op.Branch, VT.None, F.Add(Choose, Op.CmpEq, VT.I1, selector, F.Constant(Choose, 1)));
        Link(Choose, Failure); Link(Choose, Static);
        F.Add(F.Join, Op.Jump, VT.None); Link(F.Join, Return);

        Node produced = F.Add(Failure, Op.Call, VT.None, selector, F.PayloadNode);
        produced.Aux = new CallInfo { Target = FailureAddress, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node failureLow = Projection(Failure, produced, CallResult.IntReturn);
        FailureHigh = Projection(Failure, produced, CallResult.IntReturn2);
        F.Add(Failure, Op.Jump, VT.None); Link(Failure, Return);

        // A preceding effect stays before the original same-PC pair read. This
        // stand-in tests order, not the actual game's unresolved class initializer.
        Node stage = F.Add(Static, Op.Call, VT.None, selector);
        stage.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node klass = F.Add(Static, Op.SlotValue, VT.I64); klass.Imm = 0x6100;
        Node data = Load(Static, klass, 0xB8);
        Node staticLow = Load(Static, data, 0), high = Load(Static, data, 8);
        high.Addr = staticLow.Addr; StaticHigh = high;
        F.Add(Static, Op.Jump, VT.None); Link(Static, Return);
        Low = Phi(Return, F.First, failureLow, staticLow);
        High = Phi(Return, F.Second, FailureHigh, StaticHigh);
        F.Add(Return, Op.Return, VT.None, Low, High);
    }

    private Block Block(int id)
    {
        var b = new Block { Id = id, Start = 0x20000UL + (ulong)id * 0x100, End = 0x20100UL + (ulong)id * 0x100 };
        F.Function.Blocks.Add(b); return b;
    }
    private Node Load(Block block, Node owner, long offset) => F.Add(block, Op.Load, VT.I64,
        F.Add(block, Op.Add, VT.I64, owner, F.Constant(block, offset)));
    private Node Projection(Block block, Node call, int lane)
    { Node n = F.Add(block, Op.Proj, VT.I64, call); n.Imm = lane; n.Addr = call.Addr; return n; }
    private Node Phi(Block block, params Node[] inputs)
    { Node n = F.Function.NewNode(Op.Phi, VT.I64, block, inputs); block.Phis.Add(n); return n; }
    private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
}
