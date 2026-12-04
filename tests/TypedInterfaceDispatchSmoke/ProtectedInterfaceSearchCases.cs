using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class ProtectedInterfaceSearchCases
{
    internal static (int Positive, int Runtime) Run()
    {
        int runtime = 0;
        foreach (bool producerInsideTry in new[] { true, false })
        {
            var f = new Fixture();
            f.Caller.Parameters[0].Type = f.Interface.Sig;
            f.Receiver.Flags &= ~TypeDef.Sealed;
            f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
            var (caught, gate, handler, region) = Protect(f, producerInsideTry);
            var builder = new HirBuilder(f.Analysis, new LiftedMethod
            {
                Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []),
                Normalization = new NormalizeResult(),
            });
            builder.Build();
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                "real protected lookup has a complete caller witness");
            Program.Check(TypedInterfaceSearchCollapse.Fold(f.Function, builder.TypedInterfaceSearchCollapses,
                f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1,
                "whole lookup folds within one real protected region");
            Program.Check(f.Function.Blocks.Count == 4 && f.Function.TryRegions.Count == 1 &&
                ReferenceEquals(f.Function.TryRegions[0], region) &&
                f.Function.TryGates().Single() == (gate, 0) &&
                gate.Succs.SequenceEqual(new[] { handler, f.Start }) &&
                f.Start.Scope == 0 && f.Join.Scope == 0 && handler.Scope == 1,
                "real gate, protected entry, handler entry and region identity survive removal");
            DeadCode.Run(f.Function);
            HMethod after = f.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                after.TryRegions.Count == 1 && HirCleanup.CheckTryRegions(after) == null &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "fresh complete HIR retains its catch region without a native gap: " + string.Join("; ", after.Problems));
            runtime += DeclaredInterfaceRuntime.Verify(f, after, wholeBody: true,
                catchMethod: caught, producerInsideTry: producerInsideTry);
        }
        return (2, runtime);
    }

    internal static (MethodDef Caught, Block Gate, Block Handler, TryRegionInfo Region) Protect(
        Fixture f, bool producerInsideTry)
    {
        // Create the same IR contract as A64Lifter.Exceptions: a real TryEntry branch with
        // [handler, protected entry], a recorded funclet and a caught-wrapper load in the handler.
        var exception = new TypeDef { Index = f.Model.Types.Length, Namespace = "System", Name = "Exception",
            Assembly = f.Object.Assembly, Flags = 1, BaseType = f.Object.Sig };
        exception.Sig = f.Model.Sigs.TypeDef(exception);
        exception.Assembly.Types.Add(exception);
        f.Model.Types = [.. f.Model.Types, exception];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Fixture.Private)!.GetValue(f.Model)!;
        names.Add(exception.FullName, exception);
        var caught = new MethodDef { Index = f.Model.Methods.Length, Name = "Caught", DeclaringType = f.Host,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = f.Long, Address = 0x7400,
            Parameters = [new() { Position = 0, Name = "exception", Type = exception.Sig }] };
        f.Model.Methods = [.. f.Model.Methods, caught];
        f.Model.MethodsByAddress[caught.Address] = [caught];
        f.Host.Methods = [.. f.Host.Methods, caught];

        foreach (Block block in f.Function.Blocks) block.Scope = 0;
        Block entry = f.Function.Entry; int nextId = f.Function.Blocks.Max(b => b.Id) + 1;
        var gate = new Block { Id = nextId, Start = entry.Start, End = entry.Start };
        var handler = new Block { Id = nextId + 1, Start = 0x10800, End = 0x10880, Scope = 1 };
        var region = new TryRegionInfo { Index = 0, Outer = -1, Funclet = handler.Start };
        f.Function.TryRegions.Add(region);
        f.Function.Blocks.Insert(0, gate); f.Function.Blocks.Add(handler);
        if (!producerInsideTry)
        {
            Node stage = f.Argument.In[0];
            f.Start.Nodes.Remove(stage); f.Start.Nodes.Remove(f.Argument);
            stage.Block = gate; f.Argument.Block = gate;
            gate.Nodes.Add(stage); gate.Nodes.Add(f.Argument);
        }
        Node enter = f.Add(gate, Op.Idiom, VT.I1); enter.Imm = (long)IdiomKind.TryEntry; enter.Aux = 0;
        f.Add(gate, Op.Branch, VT.None, enter);
        gate.Succs.Add(handler); gate.Succs.Add(entry);
        handler.Preds.Add(gate); entry.Preds.Add(gate);
        Node wrapper = f.Add(handler, Op.Idiom, VT.I64); wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 0;
        Node error = f.Add(handler, Op.Load, VT.I64, wrapper);
        Node call = f.Add(handler, Op.Call, VT.None, error);
        call.Aux = new CallInfo { Target = caught.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = f.Add(handler, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        f.Add(handler, Op.Return, VT.None, result);
        return (caught, gate, handler, region);
    }
}
