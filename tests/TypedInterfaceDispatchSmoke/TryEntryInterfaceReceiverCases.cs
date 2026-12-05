using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class TryEntryInterfaceReceiverCases
{
    internal sealed record Case(RetainedPhysicalInterfaceSnapshotCases.Chain Chain, MethodDef Caught,
        Block Gate, Block Handler, TryRegionInfo Region)
    {
        internal Fixture Fixture => Chain.Fixture;
        internal Block Normal => Gate.Succs[1];
    }

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, runtime = 0;
        foreach (bool splitEntry in new[] { false, true })
        {
            Case c = splitEntry ? TryEntryInterfaceReceiverSplitGateCases.Split(Create()) : Create();
            Fixture f = c.Fixture;
            Block producerBlock = f.Dispatch.Block!;
            HirBuilder builder = PreparePhysicalCaptures(c, out HMethod typed);
            Node[] gateNodes = [.. c.Gate.Nodes], handlerNodes = [.. c.Handler.Nodes];
            Node[] producerInputs = [.. f.Dispatch.In]; object? producerInfo = f.Dispatch.Aux;
            Program.Check(TryEntryInterfaceReceiverWitness.ProvesEntry(f.Function, f.Dispatch, f.First, c.Normal),
                "the original call result is produced before this exact gate's protected normal entry");
            Program.Check(builder.ChosenCalls.ContainsKey(f.Dispatch) && builder.ChosenCalls.ContainsKey(c.Chain.NextCall) &&
                Program.Expressions(typed).OfType<HCall>().Count(h =>
                    ReferenceEquals(h.Method, f.Invoke) || ReferenceEquals(h.Method, c.Chain.Next)) == 2,
                "the unchanged source/type/ABI proofs type the producer and protected consumer");
            Program.Check(c.Gate.Nodes.SequenceEqual(gateNodes) && c.Handler.Nodes.SequenceEqual(handlerNodes) &&
                f.Dispatch.In.SequenceEqual(producerInputs) && ReferenceEquals(f.Dispatch.Aux, producerInfo) &&
                typed.TryRegions.Count == 1,
                "the new receiver proof only reads the existing snapshot; it moves no producer or exception entry");

            int folded = 0;
            for (int round = 0; round < 3; round++)
            {
                int changed = TypedInterfaceSearchCollapse.Fold(f.Function, builder.TypedInterfaceSearchCollapses,
                    f.Analysis.Klass, f.Analysis.Helpers.KindAt);
                if (changed == 0) break;
                folded += changed; DeadCode.Run(f.Function); builder = Build(c, out _);
            }
            HMethod body = f.Build();
            Program.Check(folded == 2 && body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(body).OfType<HOpaque>().Any(),
                "only subsequent ordinary collapse/rebuild proofs remove both searches: " + string.Join("; ", body.Problems));
            Program.Check(f.Function.TryRegions.Count == 1 && ReferenceEquals(f.Function.TryRegions[0], c.Region) &&
                f.Function.TryGates().Single() == (c.Gate, 0) && c.Gate.Scope == -1 && c.Normal.Scope == 0 &&
                c.Handler.Scope == 1 && c.Handler.Nodes.SequenceEqual(handlerNodes) &&
                !f.Dispatch.Dead && f.Dispatch.Block == producerBlock && f.Dispatch.Addr == Fixture.DispatchAddress &&
                !f.First.Dead && f.First.Block == producerBlock && body.TryRegions.Count == 1 &&
                HirCleanup.CheckTryRegions(body) == null,
                "the original producer remains before the same real catch; only the consumer is protected");
            runtime += TryEntryInterfaceReceiverRuntime.Verify(c, body); positive++;
        }
        int negative = TryEntryInterfaceReceiverBoundaryCases.Run() + TryEntryInterfaceReceiverSplitGateCases.Run();
        Console.WriteLine($"TRY_ENTRY_INTERFACE_RECEIVER_PASS positive={positive} negative={negative} " +
            $"whole_emitted_body_runtime={runtime} checks={Program.Checks - before}; original_eh_order_preserved; actual_game_hits_not_claimed");
    }

    internal static Case Create()
    {
        RetainedPhysicalInterfaceSnapshotCases.Chain chain = RetainedPhysicalInterfaceSnapshotCases.CreateChain();
        Fixture f = chain.Fixture;
        Block gate = f.Join, normal = gate.Succs.Single();
        foreach (Block block in f.Function.Blocks.Where(b => b.Id >= 6)) block.Scope = 0;
        var exception = new TypeDef { Index = f.Model.Types.Length, Namespace = "System", Name = "Exception",
            Assembly = f.Object.Assembly, Flags = 1, BaseType = f.Object.Sig };
        exception.Sig = f.Model.Sigs.TypeDef(exception); exception.Assembly.Types.Add(exception);
        f.Model.Types = [.. f.Model.Types, exception];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Fixture.Private)!.GetValue(f.Model)!;
        names.Add(exception.FullName, exception);
        var caught = new MethodDef { Index = f.Model.Methods.Length, Name = "Caught", DeclaringType = f.Host,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = f.Caller.ReturnType, Address = 0x7400,
            Parameters = [new ParamDef { Position = 0, Name = "exception", Type = exception.Sig }] };
        f.Model.Methods = [.. f.Model.Methods, caught]; f.Model.MethodsByAddress[caught.Address] = [caught];
        f.Host.Methods = [.. f.Host.Methods, caught];
        var handler = new Block { Id = f.Function.Blocks.Max(b => b.Id) + 1,
            Start = 0x11800, End = 0x11880, Scope = 1 };
        var region = new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start };
        f.Function.TryRegions.Add(region); f.Function.Blocks.Add(handler); f.Function.End = handler.End;
        Node branch = gate.Terminator!;
        Node enter = f.Insert(branch, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
        enter.Addr = Fixture.DispatchAddress + 8;
        branch.Op = Op.Branch; branch.In = [enter]; branch.Addr = enter.Addr;
        gate.Succs.Clear(); gate.Succs.Add(handler); gate.Succs.Add(normal); handler.Preds.Add(gate);
        Node wrapper = f.Add(handler, Op.Idiom, VT.I64); wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 0;
        Node error = f.Add(handler, Op.Load, VT.I64, wrapper);
        Node call = f.Add(handler, Op.Call, VT.None, error);
        call.Aux = new CallInfo { Target = caught.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = f.Add(handler, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn; result.Addr = call.Addr;
        f.Add(handler, Op.Return, VT.None, result);
        return new(chain, caught, gate, handler, region);
    }

    internal static HirBuilder Build(Case c, out HMethod body)
    {
        Fixture f = c.Fixture;
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        body = builder.Build(); return builder;
    }

    // Boundary and whole-body cases use one actual preparation route. The first
    // call may already carry a typed snapshot witness; restricting preparation
    // to only the retained planner silently drops that independently proved set.
    private static HirBuilder PreparePhysicalCaptures(Case c, out HMethod typed)
    {
        Fixture f = c.Fixture;
        HirBuilder builder = Build(c, out typed);
        int fpInputs = 0;
        // Keep the pipeline order: actual saved physical/typed witnesses, ordinary
        // DCE and fresh HIR rounds. Never delete a fixture input by hand.
        for (int round = 0; round < 3; round++)
        {
            int trimmed = TypedInterfaceFloatingSnapshot.Trim(f.Function,
                builder.TypedInterfaceFloatingSnapshots.Concat(builder.PlanRetainedInterfaceFloatingSnapshots()));
            if (trimmed == 0) break;
            fpInputs += trimmed; DeadCode.Run(f.Function); builder = Build(c, out typed);
        }
        Program.Check(fpInputs == 32,
            $"both original FP capture sets become removable through the real rebuild sequence: expected 32, actual {fpInputs}");
        for (int round = 0; round < 3; round++)
        {
            int trimmed = TypedInterfaceStackSnapshot.Trim(f.Function, builder.TypedInterfaceStackSnapshots);
            if (trimmed == 0) break;
            DeadCode.Run(f.Function); builder = Build(c, out typed);
        }
        for (int round = 0; round < 3; round++)
        {
            int trimmed = TypedInterfaceIntegerSnapshot.Trim(f.Function, builder.TypedInterfaceIntegerSnapshots);
            if (trimmed == 0) break;
            DeadCode.Run(f.Function); builder = Build(c, out typed);
        }
        return builder;
    }

    internal static void ClearPhysicalCaptures(Case c) => PreparePhysicalCaptures(c, out _);

    internal static string Snapshot(Case c) => c.Fixture.IrSnapshot() + ";" + c.Fixture.Function.NextId + ";" +
        string.Join(';', c.Fixture.Function.Blocks.Select(b => b.Id + ":" + b.Scope)) + ";" +
        string.Join(';', c.Fixture.Function.TryRegions.Select(r => r.Index + ":" + r.Outer + ":" + r.Funclet)) + ";" +
        string.Join(';', c.Fixture.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Aux is CallInfo)
            .Select(n => n.Id + ":" + string.Join(',', ((CallInfo)n.Aux!).Slots)));
}
