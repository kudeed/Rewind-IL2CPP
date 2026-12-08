using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int _checks;
    internal static int Checks => _checks;
    internal static void Check(bool value, string message)
    { _checks++; if (!value) throw new InvalidOperationException(message); }

    private static void Main(string[] args)
    {
        if (args is ["--direct-interface-invoke-data-only"]) { DirectInterfaceInvokeDataCases.Run(); return; }
        if (args is ["--v18-dispatch-refusal-only"]) { DispatchRefusalDiagnosticCases.Run(); return; }
        if (args is ["--count-zero-guard-only"]) { CountZeroGuardCases.Run(); return; }
        if (args is ["--class-init-provenance-only"]) { FrameReceiverInterfaceCases.RunClassInitializationProvenance(); return; }
        if (args is ["--forwarded-byref-interface-only"]) { ForwardedByRefInterfaceCases.Run(); return; }
        if (args is ["--mixed-register-interface-only"]) { MixedRegisterInterfaceCases.Run(); return; }
        if (args is ["--scalar-fp-physical-interface-only"]) { ScalarFloatingPhysicalInterfaceCases.Run(); return; }
        if (args is ["--v15-static-array-central"]) { ArrayGetterReceiverCases.Run(); ArrayGetterReceiverCases.RunStatic(); return; }
        if (args is ["--v15-interface-primary-bridge-only"]) { DeclaredInterfacePrimaryInputCases.Run(); return; }
        if (args is ["--v15-interface-hfa-central"])
        {
            RetainedPhysicalInterfaceSnapshotCases.RunCriticalInteger();
            UnusedMethodInfoPairCases.Run();
            UnusedMethodInfoHfaCases.Run();
            return;
        }
        if (args is ["--v15-retained-physical-snapshots-only"]) { RetainedPhysicalInterfaceSnapshotCases.RunCriticalInteger(); return; }
        if (args is ["--v15-runtime-cast-interface-receiver-only"]) { RuntimeCastInterfaceReceiverCases.Run(); return; }
        if (args is ["--try-entry-interface-receiver-only"]) { TryEntryInterfaceReceiverCases.Run(); return; }
        if (args is ["--retained-physical-interface-snapshots-only"]) { RetainedPhysicalInterfaceSnapshotCases.Run(); return; }
        if (args is ["--whole-interface-search-only"]) { WholeInterfaceSearchCases.Run(); return; }
        if (args is ["--whole-tail-interface-search-only"]) { WholeTailInterfaceSearchCases.Run(); return; }
        if (args is ["--unused-stack-snapshots-only"]) { UnusedStackSnapshotCases.Run(); return; }
        if (args is ["--narrow-arguments-only"]) { NarrowIntegerArgumentCases.Run(); return; }
        if (args is ["--constant-arguments-only"]) { ConstantIntegerArgumentCases.Run(); return; }
        if (args is ["--enum-arguments-only"]) { TypedEnumArgumentCases.Run(); return; }
        if (args is ["--promoted-stack-pack-only"]) { SpeculativeStackCaptureCases.RunPromotedPacksOnly(); return; }
        if (args is ["--split-only"]) { SplitSearchCases.Run(); return; }
        if (args is ["--tail-interface-only"]) { TailInterfaceCases.Run(); return; }
        if (args is ["--padded-return-only"]) { PaddedReturnCases.Run(); return; }
        if (args is ["--speculative-stack-only"]) { SpeculativeStackCaptureCases.Run(); return; }
        if (args is ["--declared-interface-only"]) { DeclaredInterfaceReceiverCases.Run(); return; }
        if (args is ["--closed-interface-only"]) { ClosedInterfaceCases.Run(); return; }
        if (args is ["--closed-producer-interface-only"]) { ClosedProducerInterfaceCases.Run(); return; }
        if (args is ["--frame-interface-arguments-only"]) { FrameArgumentInterfaceCases.Run(); return; }
        if (args is ["--frame-interface-receivers-only"]) { FrameReceiverInterfaceCases.Run(); return; }
        if (args is ["--array-element-interface-receivers-only"]) { ArrayElementReceiverInterfaceCases.Run(); return; }
        if (args is ["--unused-methodinfo-interface-inputs-only"]) { UnusedMethodInfoInterfaceCases.Run(); return; }
        if (args is ["--single-argument-methodinfo-only"]) { SingleArgumentMethodInfoCases.Run(); return; }
        if (args is ["--unused-native-cleanup-gp-input-only"]) { UnusedNativeCleanupInputCases.Run(); NativeRuntimeGp1InputCases.Run(); return; }
if (args is ["--unused-methodinfo-chain-only"]) { UnusedMethodInfoChainCases.Run(); return; }
if (args is ["--unused-methodinfo-acyclic-only"]) { UnusedMethodInfoAcyclicCases.Run(); return; }
        if (args is ["--unused-methodinfo-pair-only"]) { UnusedMethodInfoPairCases.Run(); return; }
        if (args is ["--retained-methodinfo-store-only"]) { RetainedMethodInfoStoreCases.Run(); return; }
        if (args is ["--unary-runtime-methodinfo-only"]) { UnaryRuntimeMethodInfoCases.Run(); return; }
        if (args is ["--cleanup-only-runtime-methodinfo-only"]) { CleanupOnlyRuntimeMethodInfoCases.Run(); return; }
        if (args is ["--scalar-fp-return-only"]) { ScalarFloatingReturnCases.Run(); return; }
        if (args is ["--float-aggregate-interface-return-only"]) { FloatAggregateInterfaceReturnCases.Run(); return; }
        if (args is ["--out-string-only"]) { OutStringInterfaceCases.Run(); return; }
        if (args is ["--out-class-only"]) { OutClassInterfaceCases.Run(); return; }
        if (args is ["--constrained-rgctx-only"]) { ConstrainedRgctxCases.Run(); return; }
        if (args is ["--runtime-constrained-only"]) { RuntimeConstrainedCallCases.Run(); return; }
        DispatchRefusalDiagnosticCases.Run();
        DirectInterfaceInvokeDataCases.Run();
        ForwardedByRefInterfaceCases.Run();
        ScalarFloatingPhysicalInterfaceCases.Run();
        MixedRegisterInterfaceCases.Run();
        WholeInterfaceSearchCases.Run();
        FrameArgumentInterfaceCases.Run();
        FrameReceiverInterfaceCases.RunClassInitializationProvenance();
        FrameReceiverInterfaceCases.Run();
        ArrayElementReceiverInterfaceCases.Run();
        UnusedMethodInfoInterfaceCases.Run();
        SingleArgumentMethodInfoCases.Run();
        UnusedNativeCleanupInputCases.Run(); NativeRuntimeGp1InputCases.Run();
UnusedMethodInfoChainCases.Run();
UnusedMethodInfoAcyclicCases.Run();
        UnusedMethodInfoPairCases.Run();
        RetainedMethodInfoStoreCases.Run();
        UnaryRuntimeMethodInfoCases.Run();
        CleanupOnlyRuntimeMethodInfoCases.Run();
        ConstrainedRgctxCases.Run();
        RuntimeConstrainedCallCases.Run();
        ClosedInterfaceCases.Run();
        ClosedIncomingInterfaceArgumentCases.Run();
        ClosedProducerInterfaceCases.Run();
        RetainedPhysicalInterfaceSnapshotCases.Run();
        TryEntryInterfaceReceiverCases.Run();
        RuntimeCastInterfaceReceiverCases.Run();
        ArrayGetterReceiverCases.Run();
        ScalarFloatingReturnCases.Run();
        FloatAggregateInterfaceReturnCases.Run();
        TailInterfaceCases.Run();
        WholeTailInterfaceSearchCases.Run();
        OutStringInterfaceCases.Run();
        OutClassInterfaceCases.Run();
        ConstantIntegerArgumentCases.Run();
        TypedEnumArgumentCases.Run();
        int positive = 0, negative = 0, structure = 0, runtime = 0;
        var pair = new Fixture();
        HMethod pairBody = Accepted(pair, "pair"); positive++;
        runtime += EmittedFragment.Verify(pair, pairBody);
        foreach (var (name, f) in new[]
        {
            ("slot-one", new Fixture(slot: 1)), ("indexed", new Fixture(indexed: true)),
            ("reversed-entry-arms", new Fixture(reversePhi: true)),
            ("scalar", new Fixture(Result.Scalar)), ("void", new Fixture(Result.Void))
        }) { Accepted(f, name); positive++; }
        var orderedScalar = new Fixture(Result.Scalar);
        Node scalarReturn = orderedScalar.Join.Nodes.Single(n => n.Op == Op.Return);
        Node afterDispatch = orderedScalar.Insert(scalarReturn, Op.Call, VT.None, orderedScalar.Function.Params[1]);
        afterDispatch.Addr = Fixture.DispatchAddress + 4;
        afterDispatch.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
        HMethod orderedBody = Accepted(orderedScalar, "scalar-before-observable-effect"); positive++;
        HBlock orderedJoin = orderedBody.Blocks.Single(b => b.Id == orderedScalar.Join.Id);
        int invoked = orderedJoin.Statements.FindIndex(s => Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, orderedScalar.Invoke)));
        int laterEffect = orderedJoin.Statements.FindIndex(s => Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, orderedScalar.Stage)));
        Check(invoked >= 0 && laterEffect > invoked && orderedJoin.Statements[invoked].Address == Fixture.DispatchAddress,
            "scalar call must be materialized before a later observable effect, never folded past it into return");
        runtime += EmittedFragment.Verify(orderedScalar, orderedBody);
        var snapshot = new Fixture(); snapshot.AddSnapshotProducer(materialized: true);
        HMethod snapshotBody = Accepted(snapshot, "materialized-extra-snapshot"); positive++;
        Check(Expressions(snapshotBody).OfType<HCall>().Count(c => ReferenceEquals(c.Method, snapshot.Stage)) == 2,
            "extra physical snapshot is not an ABI argument, but its materialized producer remains once");

        var cases = new (string Name, Action<Fixture> Change)[]
        {
            ("different-receiver", f => f.Dispatch.In[1] = f.PayloadNode),
            ("different-descriptor-entry", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("descriptor-offset", f => f.Descriptor.In[0].In[1].Imm = 16),
            ("descriptor-width", f => f.Descriptor.Type = VT.I32),
            ("function-width", f => f.Pointer.Type = VT.I32),
            ("helper-slot-mismatch", f => f.Lookup.In[2].Imm = 1),
            ("helper-slot-range", f => f.Lookup.In[2].Imm = 65536),
            ("interface-compare", f => f.Key.Block!.Terminator!.In[0].In[1] = f.Klass),
            ("table-offset", f => f.Table.In[0].In[1].Imm = 0xB8),
            ("count-width", f => f.Count.In[0].Type = VT.I32),
            ("signed-count", f => f.Count.Op = Op.SExt),
            ("count-step", f => f.Step.In[1].Imm = 2),
            ("cursor-stride", f => f.Advance.In[1].Imm = 8),
            ("vtable-base", f => f.FastEntry.In[1].Imm = 0x140),
            ("offset-width", f => f.Offset.Type = VT.I64),
            ("unknown-helper", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD),
            ("missing-interface-offset", f => f.Receiver.InterfaceOffsets = []),
            ("ambiguous-interface-offset", f => f.Receiver.InterfaceOffsets = [(f.Interface.Sig, 3), (f.Interface.Sig, 3)]),
            ("bad-vtable-entry", f => f.Receiver.VTable[3] = uint.MaxValue),
            ("signature-return", f => f.Implementation.ReturnType = f.Long),
            ("nonvirtual-implementation", f => f.Implementation.Flags &= unchecked((ushort)~MethodDef.Virtual)),
            ("abstract-receiver", f => f.Receiver.Flags |= TypeDef.Abstract),
            ("padded-secondary-word", f => f.PairFields[1].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.U2)),
            ("overlapping-return-fields", f => f.PairFields[1].Offset = 20),
            ("unsealed-receiver", f => f.Receiver.Flags &= ~TypeDef.Sealed),
            ("imported-receiver", f => f.Receiver.Flags |= 0x1000),
            ("winrt-parent", f => f.Object.Flags |= 0x4000),
            ("object-only-receiver", f => f.Caller.Parameters[0].Type = f.Object.Sig),
            ("missing-hidden-info", f => ((CallInfo)f.Dispatch.Aux!).Slots[4] = new(ArgSlotKind.IntReg, 7)),
            ("wrong-argument-type", f => f.Dispatch.In[2] = f.PayloadNode),
            ("intervening-store", f => f.Insert(f.Dispatch, Op.Store, VT.None, f.Entry, f.Argument)),
            ("intervening-call", f => f.AddSnapshotProducer(materialized: false)),
            ("duplicate-receiver-register", f =>
            { f.Dispatch.In = f.Dispatch.In.Append(f.ReceiverNode).ToArray(); ((CallInfo)f.Dispatch.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 0)); })
        };
        foreach (var (name, change) in cases)
        { var f = new Fixture(); change(f); Rejected(f, name, expectLane: true); negative++; }
        foreach (Result result in new[] { Result.Scalar, Result.Void })
        { var f = new Fixture(result); f.ConsumeSecond(); Rejected(f, result + "-live-secondary", expectLane: true); negative++; }
        Rejected(new Fixture(Result.Floating), "unbound-fp-return", expectLane: false); negative++;
        var separatedLane = new Fixture();
        separatedLane.Insert(separatedLane.Second, Op.Const, VT.I64);
        // This is valid SSA, but the existing call binder accepts only adjacent Proj nodes.
        // Refuse typed recovery; the original unknown-call gap remains authoritative.
        Rejected(separatedLane, "used-secondary-outside-projection-window", expectLane: false); negative++;

        // These malformed/changed CFG cases are matcher-only tests, not claims that invalid IR
        // or a missing EH region is accepted by the general HIR builder.
        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("scope-mismatch", f => f.Fast.Scope = 0),
            ("duplicate-header-predecessor", f => f.Header.Preds[0] = f.Latch),
            ("extra-slow-predecessor", f => f.Slow.Preds.Add(f.Fast)),
            ("wrong-header-edge", f => f.Header.Succs[0] = f.Slow),
            ("step-in-wrong-block", f => f.Step.Block = f.Start),
            ("cursor-step-in-wrong-block", f => f.Advance.Block = f.Start)
        })
        {
            var f = new Fixture(); change(f); string before = f.IrSnapshot();
            Check(RetainedInterfaceSearchProof.Find(f.Dispatch, f.Analysis.Klass, f.Analysis.Helpers.KindAt) == null, name);
            Check(before == f.IrSnapshot(), name + ": refusal must not change a predecessor or node"); structure++;
        }
        Console.WriteLine($"TYPED_INTERFACE_DISPATCH_SMOKE_PASS scope=retained-search-typed-invocation positive={positive} negative={negative} structure={structure} emitted_fragment_runtime={runtime} checks={_checks}; native_search_effects_remain_explicit; actual_game_hits_not_claimed");
    }

    private static HMethod Accepted(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Check(before == f.IrSnapshot(), name + ": CFG, helper and original nodes stay immutable");
        HCall[] calls = Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Check(calls.Length == 1 && calls[0].Virtual && calls[0].Arguments.Length == 2 &&
            calls[0].This?.Type?.Key == f.Receiver.Sig.Key, name + ": exact typed receiver and two real ABI arguments");
        Check(!Expressions(body).OfType<HOpaque>().Any(o => o.Text is "call_indirect" or "unknown_call_return_x1"),
            name + ": proved dispatch uses actual signature and return lanes");
        Check(body.UnidentifiedNativeCalls.Count == 0 && body.RetainedEffectfulNativeCalls.Count == 1 &&
            body.RetainedEffectfulNativeCalls[0].TargetAddress == Fixture.Helper && body.Problems.Count > 0 &&
            Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1,
            name + ": known retained slow-helper effect is separate from genuinely unidentified calls");
        Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) >= 1,
            name + ": original argument producer remains");
        Check(body.Notes.Count(n => n.StartsWith("typed interface invocation at ", StringComparison.Ordinal)) == 1,
            name + ": successful invocation proof is recorded once");
        var invocation = body.Blocks.SelectMany(b => b.Statements.Select(s => (Block: b, Statement: s)))
            .Single(x => Expressions(x.Statement).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)));
        Check(invocation.Block.Id == f.Join.Id, name + ": invocation stays after the retained lookup CFG, in its original join");
        int invocationIndex = invocation.Block.Statements.IndexOf(invocation.Statement);
        int priorRead = -1;
        foreach (Node read in new[] { f.Pointer, f.Descriptor }.OrderBy(n => f.Join.Nodes.IndexOf(n)))
        {
            int[] observations = invocation.Block.Statements.Select((statement, index) => (statement, index))
                .Where(x => x.statement.Address == read.Addr && Expressions(x.statement).OfType<HOpaque>().Any(o => o.Text == "load8"))
                .Select(x => x.index).ToArray();
            Check(observations.Length == 1 && observations[0] > priorRead && observations[0] < invocationIndex,
                name + ": each original entry read occurs once, in native order, before invocation");
            priorRead = observations[0];
        }
        if (f.Return == Result.Scalar && invocation.Statement is HReturn returned)
        {
            Node nativeReturn = f.Join.Nodes.Single(n => n.Op == Op.Return);
            Node[] between = f.Join.Nodes.Skip(f.Join.Nodes.IndexOf(f.Dispatch) + 1).TakeWhile(n => !ReferenceEquals(n, nativeReturn)).ToArray();
            Check(ReferenceEquals(returned.Value, calls[0]) && invocation.Statement.Address == nativeReturn.Addr &&
                ReferenceEquals(invocation.Block.Statements[^1], invocation.Statement) && between.All(n => !n.IsEffect),
                name + ": scalar may fold only into its immediate effect-free final return; statement origin is that return");
        }
        else
            Check(invocation.Statement.Address == Fixture.DispatchAddress,
                name + ": materialized or void invocation keeps its original dispatch origin");
        if (f.Return == Result.Pair)
            Check(f.PairFields.All(field => Expressions(body).OfType<HField>().Any(e => ReferenceEquals(e.Field, field))),
                name + ": both different fields from one typed pair are consumed");
        return body;
    }

    private static void Rejected(Fixture f, string name, bool expectLane)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Check(before == f.IrSnapshot(), name + ": all rejection paths leave IR unchanged");
        Check(!Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)), name + ": no guessed interface method");
        Check(Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect") && body.Problems.Count != 0,
            name + ": original explicit indirect-call gap remains");
        if (expectLane)
            Check(Expressions(body).OfType<HOpaque>().Any(o => o.Text == "unknown_call_return_x1" &&
                o.Operands is [HLocal, HConst { Value: long address }] && (ulong)address == Fixture.DispatchAddress),
                name + ": live secondary return retains its original-call witness instead of zero");
    }

    internal static IEnumerable<HExpr> Expressions(HMethod h) => h.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions);
    internal static IEnumerable<HExpr> Expressions(HStmt s) => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } e } => Walk(e), HBranch b => Walk(b.Condition),
        HThrow { Exception: { } e } => Walk(e), HSwitch s1 => Walk(s1.Value), _ => []
    };
    private static IEnumerable<HExpr> Walk(HExpr e)
    {
        yield return e;
        IEnumerable<HExpr> children = e switch
        {
            HOpaque o => o.Operands, HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right],
            HConv c => [c.Operand], HUnary u => [u.Operand], HField { Object: { } o } => [o],
            HCall c => c.This is { } receiver ? new[] { receiver }.Concat(c.Arguments) : c.Arguments,
            HAddressOf a => [a.Target], HDeref d => [d.Pointer], HTypeExpr { Operand: { } o } => [o],
            HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}
