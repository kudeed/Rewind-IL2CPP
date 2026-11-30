using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class Program
{
    private static int _checks;
    private static void Check(bool value, string message)
    { _checks++; if (!value) throw new InvalidOperationException(message); }

    private sealed record Context(Fixture Fixture, HirBuilder Builder, HMethod Body)
    {
        internal Node Call => Fixture.Dispatch;
        internal Function Function => Fixture.Function;
        internal MethodAbi Abi => Builder.ChosenCalls[Call].Abi;
        internal List<TypedInterfaceIntegerSnapshot> Proofs => Builder.TypedInterfaceIntegerSnapshots;
    }

    private static Context Make(Action<Fixture, Node[]>? prepare = null, Result result = Result.Void)
    {
        var f = new Fixture(result);
        Node[] old = f.Dispatch.In;
        Node[] integers = [old[1], old[2], old[3], old[4], old[5], old[5], old[5], old[5], f.Pointer];
        prepare?.Invoke(f, integers);
        Node[] floating = Enumerable.Range(0, 16).Select(_ => f.Insert(f.Dispatch, Op.Undef, VT.I32)).ToArray();
        f.Dispatch.In = [old[0], .. integers, .. floating];
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        slots.AddRange(Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        var builder = new HirBuilder(f.Analysis, new LiftedMethod
        {
            Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []),
            Normalization = new NormalizeResult(),
        });
        return new(f, builder, builder.Build());
    }

    private static void Anchored(Context c, string name)
    {
        Check(c.Body.Notes.Count(n => n.StartsWith("typed interface invocation at ", StringComparison.Ordinal)) == 1,
            name + ": original typed invocation is the anchor");
        Check(c.Proofs.Count == 1, name + ": exactly one successful call witness");
    }

    private static string Snapshot(Context c) => c.Fixture.IrSnapshot() + ";" +
        string.Join(';', c.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Aux is CallInfo)
            .Select(n => n.Id + ":" + string.Join(',', ((CallInfo)n.Aux!).Slots))) + ";" +
        string.Join(';', c.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Select(n => n.Id + ":" + n.Addr));

    private static void Rebuilt(Context c, string name)
    {
        HMethod rebuilt = c.Fixture.Build();
        HCall[] calls = Expressions(rebuilt).OfType<HCall>()
            .Where(call => ReferenceEquals(call.Method, c.Fixture.Invoke)).ToArray();
        Check(calls.Length == 1 && calls[0].Virtual && calls[0].Arguments.Length == 2 &&
            calls[0].This?.Type?.Key == c.Fixture.Receiver.Sig.Key &&
            calls[0].Arguments[0].Type?.Key == c.Fixture.Long.Key &&
            calls[0].Arguments[1].Type?.Key == c.Fixture.Payload.Sig.Key,
            name + ": fresh HIR rebuild retains exact interface receiver and both ABI argument types");
        Check(!rebuilt.Problems.Except(c.Body.Problems).Any(), name + ": fresh build adds no new recovery problem");
        Check(Expressions(rebuilt).OfType<HCall>().Count(call => ReferenceEquals(call.Method, c.Fixture.Stage)) ==
            Expressions(c.Body).OfType<HCall>().Count(call => ReferenceEquals(call.Method, c.Fixture.Stage)),
            name + ": every independently retained Stage call is still present after a fresh build");
        Check(rebuilt.UnidentifiedNativeCalls.Count == c.Body.UnidentifiedNativeCalls.Count,
            name + ": unresolved search helper observations remain explicit");
    }

    private static void Main(string[] args)
    {
        if (args.Length != 0) throw new ArgumentException("No arguments are supported.");
        int positive = 0, negative = 0;
        Context simple = Make(); Anchored(simple, "full-snapshot");
        Node[] before = [.. simple.Call.In];
        CallInfo original = (CallInfo)simple.Call.Aux!;
        Node[] effects = simple.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).ToArray();
        Check(TypedInterfaceIntegerSnapshot.Trim(simple.Function, simple.Proofs) == 5,
            "only x4-x8 are unused by this exact ABI");
        Check(simple.Call.In.SequenceEqual(before.Take(5).Concat(before.Skip(10))),
            "target, receiver, two arguments, MethodInfo and all sixteen FP slots retain identity and order");
        Check(original.Slots.Count == 26 && !ReferenceEquals(original, simple.Call.Aux), "consumed proof uses fresh CallInfo");
        Check(TypedInterfaceIntegerSnapshot.Trim(simple.Function, simple.Proofs) == 0, "consumed proof cannot be used twice");
        DeadCode.Run(simple.Function);
        Check(effects.Where(n => n.Op is Op.Call or Op.Store || n.IsTerminator).All(n => !n.Dead),
            "all native calls, stores and terminators remain after normal DCE");
        Check(!simple.Fixture.Pointer.Dead && !simple.Fixture.Descriptor.Dead,
            "duplicate x8 capture never discards the true pointer/descriptor reads");
        Rebuilt(simple, "void-rebuild");
        positive++;

        Context scalar = Make(result: Result.Scalar); Anchored(scalar, "scalar-result");
        Check(TypedInterfaceIntegerSnapshot.Trim(scalar.Function, scalar.Proofs) == 5, "scalar ABI removes only its unused captures");
        DeadCode.Run(scalar.Function);
        Check(!scalar.Fixture.First.Dead && scalar.Fixture.Join.Terminator!.In.Contains(scalar.Fixture.First),
            "the real scalar result remains the return value");
        Rebuilt(scalar, "scalar-rebuild");
        positive++;

        Node? producer = null, projection = null, observed = null;
        Context produced = Make((f, integers) =>
        {
            producer = f.Insert(f.Klass, Op.Call, VT.None, f.Function.Params[1]);
            producer.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            projection = f.Insert(f.Klass, Op.Proj, VT.I64, producer);
            projection.Imm = CallResult.IntReturn; projection.Addr = producer.Addr;
            observed = f.Insert(f.Klass, Op.Store, VT.None, f.PayloadNode, projection);
            Node subsequent = f.Insert(f.Join.Terminator!, Op.Call, VT.None, projection);
            subsequent.Addr = Fixture.DispatchAddress + 4;
            subsequent.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            integers[4] = projection;
        });
        Anchored(produced, "producer-and-independent-use");
        Check(TypedInterfaceIntegerSnapshot.Trim(produced.Function, produced.Proofs) == 5, "only extra uses of a produced value are removed");
        DeadCode.Run(produced.Function);
        Check(producer is { Dead: false } && projection is { Dead: false } && observed is { Dead: false } &&
            ReferenceEquals(observed.In[1], projection), "the original producer effect and separately observed return value survive");
        Check(produced.Function.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Call &&
            n.Addr == Fixture.DispatchAddress + 4 && n.In.Contains(projection!)),
            "a subsequent native call keeps its true argument despite the earlier unused capture being removed");
        Rebuilt(produced, "independent-later-call-rebuild");
        positive++;

        Node? cycle = null;
        Context cyclic = Make((f, integers) =>
        {
            Node initial = f.Constant(f.Start, 7);
            cycle = f.Function.NewNode(Op.Phi, VT.I64, f.Header);
            cycle.In = [initial, cycle]; f.Header.Phis.Add(cycle); integers[4] = cycle;
        });
        Anchored(cyclic, "phi-cycle");
        Check(TypedInterfaceIntegerSnapshot.Trim(cyclic.Function, cyclic.Proofs) == 5, "a pure phi cycle loses only its ABI-unused capture");
        DeadCode.Run(cyclic.Function);
        Check(cycle is { Dead: true }, "ordinary DCE removes the now unrooted cycle");
        Rebuilt(cyclic, "phi-rebuild");
        positive++;

        Context afterFloating = Make(); Anchored(afterFloating, "after-fp-trim");
        Check(TypedInterfaceFloatingSnapshot.Trim(afterFloating.Function, afterFloating.Builder.TypedInterfaceFloatingSnapshots) == 16,
            "reuse the existing successful FP proof");
        Check(TypedInterfaceIntegerSnapshot.Trim(afterFloating.Function, afterFloating.Proofs) == 0,
            "the older integer witness is stale after a sibling proof changes CallInfo");
        // Production obtains this fresh witness from a fresh BuildRounds invocation.
        // Exercise the new snapshot layout directly without rerunning any native model.
        var fresh = TypedInterfaceIntegerSnapshot.CaptureSuccessfulInvocation(afterFloating.Function,
            afterFloating.Call, afterFloating.Fixture.Invoke, afterFloating.Abi, () => true);
        Check(fresh != null && TypedInterfaceIntegerSnapshot.Trim(afterFloating.Function, [fresh]) == 5,
            "the exact remaining x0-x8 layout remains eligible after FP inputs disappear");
        positive++;

        Context noAnchor = Make((f, _) => f.ConsumeSecond());
        Check(noAnchor.Proofs.Count == 0, "a void call with an observed x1 return cannot authorize cleanup");
        string unchanged = Snapshot(noAnchor);
        Check(TypedInterfaceIntegerSnapshot.Trim(noAnchor.Function, noAnchor.Proofs) == 0 && Snapshot(noAnchor) == unchanged,
            "a failed return-lane guard and unanchored cycles remain untouched");
        negative++;

        foreach (var (name, mutate) in new (string, Action<Context>)[]
        {
            ("call-dead", c => c.Call.Dead = true),
            ("tail-call", c => c.Call.Op = Op.TailCall),
            ("native-origin", c => c.Call.Addr++),
            ("call-removed", c => c.Call.Block!.Nodes.Remove(c.Call)),
            ("input-array", c => c.Call.In = [.. c.Call.In]),
            ("real-argument", c => c.Call.In[2] = c.Call.In[3]),
            ("slot-order", c => ((CallInfo)c.Call.Aux!).Slots[5] = new(ArgSlotKind.IntReg, 3)),
            ("direct-target", c => ((CallInfo)c.Call.Aux!).Target = 0x1111),
            ("no-return", c => ((CallInfo)c.Call.Aux!).NoReturn = true),
            ("stack-provenance", c => ((CallInfo)c.Call.Aux!).SpeculativeStackInputs = []),
            ("unknown-abi", c => c.Abi.Known = false),
            ("shared-runtime", c => c.Abi.UsesFullySharedRuntime = true),
            ("shared-return-buffer", c => c.Abi.UsesFullySharedReturnBuffer = true),
            ("floating-argument", c => c.Abi.Params[1] = c.Abi.Params[1] with { Pass = PassKind.Float }),
            ("abi-position", c => c.Abi.Params[1] = c.Abi.Params[1] with { Position = 7 }),
            ("abi-x8", c => c.Abi.Params[^1] = c.Abi.Params[^1] with { Position = 8 }),
            ("changed-pointer-edge", c => c.Fixture.Pointer.In[0] = c.Fixture.FastEntry),
            ("changed-descriptor-edge", c => c.Fixture.Descriptor.In[0].In[1].Imm = 16),
            ("changed-search-preds", c => c.Fixture.Header.Preds.Reverse()),
            ("changed-source-call-target", c => ((CallInfo)c.Fixture.Argument.In[0].Aux!).Target++),
            ("changed-selection", c => c.Builder.ChosenCalls.Clear()),
            ("wrong-architecture", c => c.Function.Regs = RegisterModel.Win64),
        })
        {
            Context c = Make(); Anchored(c, name); mutate(c); string snapshot = Snapshot(c);
            Check(TypedInterfaceIntegerSnapshot.Trim(c.Function, c.Proofs) == 0 && Snapshot(c) == snapshot,
                name + ": stale witness cannot alter MIR"); negative++;
        }

        foreach (string kind in new[] { "sole-load", "same-address-different-load", "division", "opaque-intrinsic" })
        {
            Context c = Make(); Anchored(c, kind);
            Node extra = kind == "same-address-different-load"
                ? c.Fixture.Insert(c.Call, Op.Load, VT.I64, c.Fixture.Pointer.In[0])
                : kind == "sole-load" ? c.Fixture.Insert(c.Call, Op.Load, VT.I64, c.Fixture.PayloadNode)
                : c.Fixture.Insert(c.Call, kind == "division" ? Op.DivS : Op.Add, VT.I64,
                    c.Fixture.Constant(c.Fixture.Join, 12), c.Fixture.Constant(c.Fixture.Join, 2));
            if (kind == "opaque-intrinsic") extra.Aux = new object();
            c.Call.In[5] = extra;
            var proof = TypedInterfaceIntegerSnapshot.CaptureSuccessfulInvocation(c.Function, c.Call,
                c.Fixture.Invoke, c.Abi, () => true);
            Check(proof != null && TypedInterfaceIntegerSnapshot.Trim(c.Function, [proof]) == 4 && c.Call.In.Contains(extra),
                kind + ": preserve the unproved extra dependency while trimming independent pure slots");
            DeadCode.Run(c.Function);
            Check(!extra.Dead, kind + ": read/fault or unproved operation remains live"); negative++;
        }

        Console.WriteLine($"TYPED_INTERFACE_INTEGER_SNAPSHOT_SMOKE_PASS positive={positive} negative={negative} checks={_checks} runtime=0; strict_return_lanes_unchanged; no_game_repair_credit");
    }

    private static IEnumerable<HExpr> Expressions(HMethod method) => method.Blocks
        .SelectMany(b => b.Statements).SelectMany(Expressions);
    private static IEnumerable<HExpr> Expressions(HStmt statement) => statement switch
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
            HOpaque o => o.Operands, HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right],
            HConv c => [c.Operand], HUnary u => [u.Operand], HField { Object: { } o } => [o],
            HCall c => c.This is { } receiver ? new[] { receiver }.Concat(c.Arguments) : c.Arguments,
            HAddressOf a => [a.Target], HDeref d => [d.Pointer], HTypeExpr { Operand: { } o } => [o],
            HSelect s => [s.Condition, s.WhenTrue, s.WhenFalse], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}
