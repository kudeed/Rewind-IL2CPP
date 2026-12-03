using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static partial class Program
{
    private static int _checks;
    private static void Check(bool value, string message)
    { _checks++; if (!value) throw new InvalidOperationException(message); }

    private sealed record Context(Fixture Fixture, HirBuilder Builder, HMethod Body)
    {
        internal Node Call => Fixture.Dispatch;
        internal Function Function => Fixture.Function;
        internal MethodAbi Abi => Builder.ChosenCalls[Call].Abi;
        internal List<TypedInterfaceFloatingSnapshot> Proofs => Builder.TypedInterfaceFloatingSnapshots;
    }

    private static Context Make(Action<Fixture, Node[]>? prepare = null)
    {
        var f = new Fixture(Result.Void);
        Node[] old = f.Dispatch.In;
        Node[] fp = Enumerable.Range(0, 16).Select(_ => f.Insert(f.Dispatch, Op.Undef, VT.I32)).ToArray();
        prepare?.Invoke(f, fp);
        f.Dispatch.In = [old[0], old[1], old[2], old[3], old[4], old[5], old[5], old[5], old[5], old[5], .. fp];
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

    private static void Accepted(Context c, string name)
    {
        Check(c.Body.Notes.Count(n => n.StartsWith("typed interface invocation at ", StringComparison.Ordinal)) == 1,
            name + ": successful typed invocation must be the anchor");
        Check(c.Proofs.Count == 1, name + ": only the successful integer-only invocation is registered");
    }

    private static (Node Load, Node Store, Node Low, Node High) Copy(Fixture f, Node[] fp)
    {
        Node source = f.Constant(f.Start, 0x9000);
        Node load = f.Insert(f.Klass, Op.Load, VT.I64, source);
        Node low = f.Insert(f.Klass, Op.Trunc, VT.I32, load);
        Node shiftCount = f.Constant(f.Start, 32, VT.I8);
        Node shift = f.Insert(f.Klass, Op.ShrU, VT.I64, load, shiftCount);
        Node high = f.Insert(f.Klass, Op.Trunc, VT.I32, shift);
        Node destination = f.Constant(f.Start, 0xA000);
        Node store = f.Insert(f.Klass, Op.Store, VT.None, destination, load);
        load.Addr = low.Addr = shift.Addr = high.Addr = 0x10008;
        store.Addr = 0x1000C;
        fp[0] = low; fp[1] = high;
        return (load, store, low, high);
    }

    private static (Context Context, Node Load, Node Store, Node Low, Node High) WithCopy()
    {
        (Node Load, Node Store, Node Low, Node High) copy = default;
        Context c = Make((f, fp) => copy = Copy(f, fp));
        if (copy.Load is null || copy.Store is null || copy.Low is null || copy.High is null)
            throw new InvalidOperationException("Native-copy fixture preparation did not populate all four nodes.");
        return (c, copy.Load, copy.Store, copy.Low, copy.High);
    }

    private static string Snapshot(Context c) => c.Fixture.IrSnapshot() + ";" +
        string.Join(';', c.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Aux is CallInfo)
            .Select(n => n.Id + ":" + string.Join(',', ((CallInfo)n.Aux!).Slots))) + ";" +
        string.Join(';', c.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Select(n => n.Id + ":" + n.Addr));

    private static void Main(string[] args)
    {
        if (args.Length != 0) throw new ArgumentException("No arguments are supported.");
        int positive = 0, negative = 0;
        Context simple = Make(); Accepted(simple, "full-snapshot");
        Node[] realInputs = simple.Call.In.Take(10).ToArray();
        CallInfo oldInfo = (CallInfo)simple.Call.Aux!;
        Node[] effects = simple.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.IsEffect).ToArray();
        ulong[] addresses = effects.Select(n => n.Addr).ToArray();
        Check(TypedInterfaceFloatingSnapshot.Trim(simple.Function, simple.Proofs) == 16, "all sixteen pure unused captures are removed");
        Check(simple.Call.In.SequenceEqual(realInputs), "target, receiver, arguments, descriptor and extra GPR values retain exact identity");
        Check(!ReferenceEquals(simple.Call.Aux, oldInfo) && oldInfo.Slots.Count == 26,
            "fresh CallInfo preserves the original snapshot object for stale-proof rejection");
        Check(((CallInfo)simple.Call.Aux!).Slots.All(s => s.Kind != ArgSlotKind.FloatReg), "only FP slots are removed");
        Check(TypedInterfaceFloatingSnapshot.Trim(simple.Function, simple.Proofs) == 0, "a consumed proof cannot be reused");
        DeadCode.Run(simple.Function);
        Check(effects.Where(n => n.Op is Op.Call or Op.Store || n.IsTerminator).All(n => !n.Dead), "every original call/store/terminator remains");
        Check(effects.Select(n => n.Addr).SequenceEqual(addresses), "native origins are unchanged");
        positive++;

        var copied = WithCopy(); Accepted(copied.Context, "retained-native-copy");
        Check(TypedInterfaceFloatingSnapshot.Trim(copied.Context.Function, copied.Context.Proofs) == 16, "both exact word halves can lose their unused FP captures");
        DeadCode.Run(copied.Context.Function);
        Check(!copied.Load.Dead && !copied.Store.Dead && ReferenceEquals(copied.Store.In[1], copied.Load),
            "the original Store root retains the original Load and its read/fault");
        Check(copied.Load.Addr == 0x10008 && copied.Store.Addr == 0x1000C &&
            copied.Load.Block!.Nodes.IndexOf(copied.Load) < copied.Store.Block!.Nodes.IndexOf(copied.Store),
            "load/store block order and native origins remain unchanged");
        Check(copied.Low.Dead && copied.High.Dead, "only unused physical bit slices are removed");
        positive++;

        Node? producer = null, projection = null, realUse = null;
        Context produced = Make((f, fp) =>
        {
            producer = f.Insert(f.Klass, Op.Call, VT.None, f.Function.Params[1]);
            producer.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            projection = f.Insert(f.Klass, Op.Proj, VT.I32, producer);
            projection.Imm = CallResult.FloatLane0; projection.Addr = producer.Addr;
            realUse = f.Insert(f.Klass, Op.Store, VT.None, f.PayloadNode, projection);
            fp[0] = projection;
        });
        Accepted(produced, "projected-call-with-real-use");
        Check(TypedInterfaceFloatingSnapshot.Trim(produced.Function, produced.Proofs) == 16, "an extra FP capture can be cut while a real use remains");
        DeadCode.Run(produced.Function);
        Check(producer is { Dead: false } && projection is { Dead: false } && realUse is { Dead: false } &&
            ReferenceEquals(realUse.In[1], projection), "producer effect and separately observed physical return lane remain");
        positive++;

        Node? cycle = null;
        Context cyclic = Make((f, fp) =>
        {
            Node initial = f.Insert(f.Klass, Op.Undef, VT.I32);
            cycle = f.Function.NewNode(Op.Phi, VT.I32, f.Header);
            cycle.In = [initial, cycle]; f.Header.Phis.Add(cycle); fp[0] = cycle;
        });
        Accepted(cyclic, "anchored-phi-cycle");
        Check(TypedInterfaceFloatingSnapshot.Trim(cyclic.Function, cyclic.Proofs) == 16, "a pure cycle is removable only at a successful invocation anchor");
        DeadCode.Run(cyclic.Function);
        Check(cycle is { Dead: true }, "standard dead-code traversal removes the now unrooted phi cycle");
        positive++;

        Context noAnchor = Make((f, _) => f.ConsumeSecond());
        Check(noAnchor.Proofs.Count == 0 && !noAnchor.Body.Notes.Any(n => n.StartsWith("typed interface invocation at ", StringComparison.Ordinal)),
            "a void call with a live x1 result still fails the unchanged return-lane proof");
        string noAnchorBefore = Snapshot(noAnchor);
        Check(TypedInterfaceFloatingSnapshot.Trim(noAnchor.Function, noAnchor.Proofs) == 0 && Snapshot(noAnchor) == noAnchorBefore,
            "unproved calls and unanchored cycles cannot grant a cleanup witness");
        negative++;

        foreach (var (name, mutate) in new (string, Action<Context>)[]
        {
            ("call-dead", c => c.Call.Dead = true),
            ("tail-call", c => c.Call.Op = Op.TailCall),
            ("call-width", c => c.Call.Type = VT.I64),
            ("native-origin", c => c.Call.Addr++),
            ("call-owner", c => c.Call.Block = c.Fixture.Start),
            ("call-removed", c => c.Call.Block!.Nodes.Remove(c.Call)),
            ("callinfo-copy", c => c.Call.Aux = new CallInfo { Indirect = true, Slots = [.. ((CallInfo)c.Call.Aux!).Slots] }),
            ("direct-target", c => ((CallInfo)c.Call.Aux!).Target = 0x1111),
            ("not-indirect", c => ((CallInfo)c.Call.Aux!).Indirect = false),
            ("intrinsic", c => ((CallInfo)c.Call.Aux!).Intrinsic = "other"),
            ("no-return", c => ((CallInfo)c.Call.Aux!).NoReturn = true),
            ("input-array", c => c.Call.In = [.. c.Call.In]),
            ("input-value", c => c.Call.In[1] = c.Call.In[2]),
            ("slot-array", c => ((CallInfo)c.Call.Aux!).Slots = [.. ((CallInfo)c.Call.Aux!).Slots]),
            ("slot-value", c => ((CallInfo)c.Call.Aux!).Slots[10] = new(ArgSlotKind.IntReg, 0)),
            ("fp-width", c => c.Call.In[10].Type = VT.F32),
            ("new-stack-origin", c => ((CallInfo)c.Call.Aux!).SpeculativeStackInputs = []),
            ("unknown-abi", c => c.Abi.Known = false),
            ("shared-runtime", c => c.Abi.UsesFullySharedRuntime = true),
            ("shared-buffer", c => c.Abi.UsesFullySharedReturnBuffer = true),
            ("floating-parameter", c => c.Abi.Params[1] = c.Abi.Params[1] with { Pass = PassKind.Float }),
            ("floating-return", c => c.Abi.Return = ReturnKind.Float),
            ("abi-count", c => c.Abi.Params[1] = c.Abi.Params[1] with { Count = 2 }),
            ("abi-position", c => c.Abi.Params[1] = c.Abi.Params[1] with { Position = 7 }),
            ("abi-double", c => c.Abi.ReturnIsDouble = true),
            ("wrong-architecture", c => c.Function.Regs = RegisterModel.Win64),
            ("static-method", c => c.Fixture.Invoke.Flags |= MethodDef.Static),
            ("noninterface-owner", c => c.Fixture.Interface.Flags &= ~TypeDef.Interface),
        })
        {
            Context c = Make(); Accepted(c, name); mutate(c); string before = Snapshot(c);
            Check(TypedInterfaceFloatingSnapshot.Trim(c.Function, c.Proofs) == 0 && before == Snapshot(c),
                name + ": a stale or incompatible witness must not mutate MIR"); negative++;
        }

        foreach (var (name, mutate, retainedInputs) in new (string, Action<Node, Node, Node, Node>, int)[]
        {
            ("store-dead", (_, s, _, _) => s.Dead = true, 2),
            ("store-removed", (_, s, _, _) => s.Block!.Nodes.Remove(s), 2),
            ("store-retargeted-value", (l, s, _, _) => s.In[1] = l.In[0], 2),
            ("store-destination", (l, s, _, _) => s.In[0] = l.In[0], 2),
            ("store-native-origin", (_, s, _, _) => s.Addr++, 2),
            ("store-address-width", (_, s, _, _) => s.In[0].Type = VT.I32, 2),
            ("store-before-load", (l, s, _, _) => { s.Block!.Nodes.Remove(s); l.Block!.Nodes.Insert(l.Block.Nodes.IndexOf(l), s); }, 2),
            ("store-block-owner", (l, s, _, _) => s.Block = new Block(), 2),
            ("load-dead", (l, _, _, _) => l.Dead = true, 2),
            ("load-removed", (l, _, _, _) => l.Block!.Nodes.Remove(l), 2),
            ("load-width", (l, _, _, _) => l.Type = VT.I32, 2),
            ("load-address-width", (l, _, _, _) => l.In[0].Type = VT.I32, 2),
            ("load-address-replaced", (l, s, _, _) => l.In[0] = s.In[0], 2),
            ("load-native-origin", (l, _, _, _) => l.Addr++, 2),
            ("load-input-array", (l, _, _, _) => l.In = [.. l.In], 2),
            ("store-input-array", (_, s, _, _) => s.In = [.. s.In], 2),
            ("low-not-trunc", (_, _, lo, _) => lo.Op = Op.FToBits, 1),
            ("high-not-logical-shift", (_, _, _, hi) => hi.In[0].Op = Op.ShrS, 1),
            ("high-shift-amount", (_, _, _, hi) => hi.In[0].In[1].Imm = 31, 1),
            ("high-shift-width", (_, _, _, hi) => hi.In[0].In[1].Type = VT.I64, 1),
            ("slice-native-origin", (_, _, lo, _) => lo.Addr++, 1),
        })
        {
            var c = WithCopy(); Accepted(c.Context, name); mutate(c.Load, c.Store, c.Low, c.High);
            Check(TypedInterfaceFloatingSnapshot.Trim(c.Context.Function, c.Context.Proofs) == 16 - retainedInputs,
                name + ": only independently proved FP inputs can be removed");
            Check(retainedInputs == 1 ? c.Context.Call.In.Contains(c.Low) || c.Context.Call.In.Contains(c.High)
                : c.Context.Call.In.Contains(c.Low) && c.Context.Call.In.Contains(c.High),
                name + ": unproved load/bit-slice dependencies remain explicit"); negative++;
        }

        var sole = WithCopy(); Accepted(sole.Context, "sole-read");
        // Rebuild after removing the store: the new witness must not invent a retained root.
        sole.Store.Block!.Nodes.Remove(sole.Store); sole.Store.Dead = true;
        TypedInterfaceFloatingSnapshot? soleProof = TypedInterfaceFloatingSnapshot.CaptureSuccessfulInvocation(
            sole.Context.Function, sole.Context.Call, sole.Context.Fixture.Invoke, sole.Context.Abi);
        Check(soleProof != null && TypedInterfaceFloatingSnapshot.Trim(sole.Context.Function, [soleProof]) == 14 &&
            sole.Context.Call.In.Contains(sole.Low) && sole.Context.Call.In.Contains(sole.High),
            "a load observed only by the FP snapshot cannot be discarded"); negative++;

        RunRetainedInt32StoreUses(ref positive, ref negative);

        Console.WriteLine($"TYPED_INTERFACE_FLOATING_SNAPSHOT_SMOKE_PASS positive={positive} negative={negative} checks={_checks} runtime=0; strict_return_lanes_unchanged; calls_stores_reads_preserved; actual_game_hits_not_claimed");
    }
}
