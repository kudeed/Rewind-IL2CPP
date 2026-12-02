using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class UnusedStackSnapshotCases
{
    private sealed record Context(Fixture Fixture, HirBuilder Builder, HMethod Body, Node[] Captures)
    {
        internal Function Function => Fixture.Function;
        internal Node Call => Fixture.Dispatch;
        internal CallInfo Info => (CallInfo)Call.Aux!;
        internal List<TypedInterfaceStackSnapshot> Proofs => Builder.TypedInterfaceStackSnapshots;
        internal MethodAbi Abi => Builder.ChosenCalls[Call].Abi;
    }

    private static Node StackPointer(Fixture f)
    {
        int register = f.Function.Regs.StackPointer;
        if (!f.Function.Params.TryGetValue(register, out Node? sp))
        {
            sp = f.Function.NewNode(Op.Param, VT.I64, null);
            sp.Imm = register;
            f.Function.Params[register] = sp;
        }
        return sp;
    }

    private static Node Capture(Fixture f, int slot)
    {
        Node offset = f.Insert(f.Dispatch, Op.Const, VT.I64); offset.Imm = slot * 8;
        Node address = f.Insert(f.Dispatch, Op.Add, VT.I64, StackPointer(f), offset);
        Node load = f.Insert(f.Dispatch, Op.Load, VT.I64, address);
        offset.Addr = address.Addr = load.Addr = f.Dispatch.Addr;
        f.Dispatch.In = [.. f.Dispatch.In, load];
        var info = (CallInfo)f.Dispatch.Aux!;
        info.Slots.Add(new(ArgSlotKind.Stack, slot));
        (info.SpeculativeStackInputs ??= [])[load] = (slot, address);
        return load;
    }

    private static HirBuilder Builder(Fixture f) => new(f.Analysis, new LiftedMethod
    {
        Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []),
        Normalization = new NormalizeResult(),
    });

    private static Context Make(int[]? stackSlots = null, int floatingLanes = 0,
        Action<Fixture, Node[]>? prepare = null, Action<Fixture, HirBuilder, Node[]>? beforeBuild = null)
    {
        var f = new Fixture(Result.Void);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        Node[] old = f.Dispatch.In;
        Node[] floating = Enumerable.Range(0, floatingLanes)
            .Select(_ => f.Insert(f.Dispatch, Op.Undef, VT.I32)).ToArray();
        f.Dispatch.In = [old[0], old[1], old[2], old[3], old[4], old[5], old[5], old[5], old[5], old[5], .. floating];
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        slots.AddRange(Enumerable.Range(0, floatingLanes).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        Node[] captures = (stackSlots ?? [1]).Select(slot => Capture(f, slot)).ToArray();
        prepare?.Invoke(f, captures);
        HirBuilder builder = Builder(f);
        beforeBuild?.Invoke(f, builder, captures);
        return new(f, builder, builder.Build(), captures);
    }

    private static void Typed(Fixture f, HMethod body, string name, int producers = 1)
    {
        HCall[] calls = Program.Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Program.Check(calls.Length == 1 && calls[0].Virtual && calls[0].Arguments.Length == 2 &&
            calls[0].This?.Type?.Definition is { IsInterface: true }, name + ": exact managed invocation and real arguments retained");
        Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            name + ": no opaque replacement for the proved invocation");
        Program.Check(body.UnidentifiedNativeCalls.Count(c => c.TargetAddress == Fixture.Helper) == 1 &&
            Program.Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1,
            name + ": original native miss effect remains once");
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == producers,
            name + ": each original effectful argument producer remains once");
        foreach (Node read in new[] { f.Pointer, f.Descriptor })
            Program.Check(body.Blocks.SelectMany(b => b.Statements).Count(s => s.Address == read.Addr &&
                Program.Expressions(s).OfType<HOpaque>().Any(o => o.Text == "load8")) == 1,
                name + ": genuine pointer/descriptor load remains at its native origin");
    }

    private static void Anchor(Context c, string name, int producers = 1)
    {
        Typed(c.Fixture, c.Body, name, producers);
        Program.Check(c.Proofs.Count == 1, name + ": completed typed invocation registered one bounded proof");
    }

    private static string Snapshot(Context c) => c.Fixture.IrSnapshot() + ";" +
        string.Join(';', c.Function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Select(n => n.Id + ":" + n.Addr)) + ";" +
        string.Join(',', c.Info.Slots) + ";" + string.Join(';',
            (c.Info.SpeculativeStackInputs ?? []).OrderBy(p => p.Key.Id).Select(p => p.Key.Id + ":" + p.Value.Slot + ":" + p.Value.Address.Id));

    // Two definitions of the same frame slot. The original Stage call observes the
    // first definition; the synthetic capture is the only reader of the second.
    // Equal-sized lifetime groups leave the first in place and move the second.
    private static Context Lifetime()
    {
        return Make(prepare: (f, captures) =>
        {
            Node capture = captures[0]; capture.In[0].In[1].Imm = -56;
            Node stage = f.Argument.In[0];
            foreach (Node n in f.Start.Nodes) n.Addr += 0x20;
            Node offset = f.Insert(stage, Op.Const, VT.I64); offset.Imm = -56;
            Node address = f.Insert(stage, Op.Add, VT.I64, StackPointer(f), offset);
            Node oldValue = f.Insert(stage, Op.Const, VT.I64); oldValue.Imm = 10;
            Node oldStore = f.Insert(stage, Op.Store, VT.None, address, oldValue); oldStore.Addr = 0x10004;
            Node oldRead = f.Insert(stage, Op.Load, VT.I64, address); oldRead.Addr = 0x10008;
            stage.In[0] = oldRead;
            Node newValue = f.Insert(f.Klass, Op.Const, VT.I64); newValue.Imm = 20;
            Node newStore = f.Insert(f.Klass, Op.Store, VT.None, address, newValue); newStore.Addr = 0x10028;
            ReaddressStart(f);
        });
    }

    private static void ReaddressStart(Fixture f)
    {
        for (int i = 0; i < f.Start.Nodes.Count; i++)
        {
            Node n = f.Start.Nodes[i];
            n.Addr = n.Op == Op.Proj && n.In is [Node call] && call.Op == Op.Call
                ? call.Addr : f.Start.Start + (ulong)(4 * i);
        }
    }

    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0;

        Context baseline = Lifetime(); Anchor(baseline, "unconsumed-baseline");
        Node oldAddress = baseline.Captures[0].In[0];
        int moved = StackSplitting.Run(baseline.Function, [-56]);
        Program.Check(moved > 0 && !ReferenceEquals(oldAddress, baseline.Captures[0].In[0]),
            "control reproduces a real frame rewrite changing the same synthetic load's address");
        HMethod baselineAfter = Builder(baseline.Fixture).Build();
        Program.Check(!Program.Expressions(baselineAfter).OfType<HCall>().Any(c => ReferenceEquals(c.Method, baseline.Fixture.Invoke)) &&
            Program.Expressions(baselineAfter).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            "an unconsumed old witness still fails the original exact-address guard after splitting");
        negative++;

        Context fixedLifetime = Lifetime(); Anchor(fixedLifetime, "consume-before-frame-rewrite");
        Node[] realInputs = fixedLifetime.Call.In.Take(10).ToArray();
        Program.Check(TypedInterfaceStackSnapshot.Trim(fixedLifetime.Function, fixedLifetime.Proofs) == 1,
            "consume the original unused synthetic input before its address can move");
        Program.Check(fixedLifetime.Call.In.SequenceEqual(realInputs) && fixedLifetime.Captures[0].Dead &&
            !fixedLifetime.Fixture.Join.Nodes.Contains(fixedLifetime.Captures[0]),
            "only the synthetic load disappears; target and all original GPR values keep their identities");
        StackSplitting.Run(fixedLifetime.Function, [-56]);
        DeadCode.Run(fixedLifetime.Function);
        Typed(fixedLifetime.Fixture, Builder(fixedLifetime.Fixture).Build(), "typed-invocation-survives-frame-rewrite");
        Program.Check(TypedInterfaceStackSnapshot.Trim(fixedLifetime.Function, fixedLifetime.Proofs) == 0,
            "a consumed proof is not reusable after later production passes");
        positive++;

        Context mixed = Make([0, 2, 3], floatingLanes: 16); Anchor(mixed, "integer-floating-and-stack-snapshots");
        CallInfo originalInfo = mixed.Info;
        var retained = mixed.Call.In.Select((node, index) => (node, slot: mixed.Info.Slots[index]))
            .Where(p => p.slot.Kind != ArgSlotKind.Stack).ToArray();
        Program.Check(TypedInterfaceStackSnapshot.Trim(mixed.Function, mixed.Proofs) == 3,
            "only three proved stack slots are consumed while all FP snapshots remain");
        Program.Check(mixed.Call.In.SequenceEqual(retained.Select(p => p.node)) && mixed.Info.Slots.SequenceEqual(retained.Select(p => p.slot)) &&
            mixed.Info.Slots.Count == mixed.Call.In.Length && mixed.Info.Slots.Count(s => s.Kind == ArgSlotKind.FloatReg) == 16,
            "physical value/slot pairs remain synchronized across target, GPR, FP and sparse stack groups");
        Program.Check(!ReferenceEquals(mixed.Info, originalInfo) && originalInfo.Slots.Count == 29 &&
            originalInfo.SpeculativeStackInputs!.Count == 3 && mixed.Info.SpeculativeStackInputs!.Count == 0,
            "consumption preserves the old capture object for stale-proof refusal");
        Typed(mixed.Fixture, Builder(mixed.Fixture).Build(), "native-reads-survive-sparse-stack-removal");
        positive++;

        Node? nativeLoad = null, nativeStore = null, producer = null;
        Context effects = Make(prepare: (f, _) =>
        {
            Node from = f.Insert(f.Klass, Op.Const, VT.I64); from.Imm = 0x9000;
            nativeLoad = f.Insert(f.Klass, Op.Load, VT.I64, from); nativeLoad.Addr = 0x10008;
            Node to = f.Insert(f.Klass, Op.Const, VT.I64); to.Imm = 0xA000;
            nativeStore = f.Insert(f.Klass, Op.Store, VT.None, to, nativeLoad); nativeStore.Addr = 0x1000C;
            producer = f.Insert(f.Klass, Op.Call, VT.None, f.Function.Params[1]);
            producer.Addr = 0x10010;
            producer.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node value = f.Insert(f.Klass, Op.Proj, VT.I64, producer); value.Imm = CallResult.IntReturn; value.Addr = producer.Addr;
            f.Dispatch.In[5] = value;
            ReaddressStart(f);
        });
        if (nativeLoad == null || nativeStore == null || producer == null) throw new InvalidOperationException("Effect fixture was not populated.");
        ulong loadPc = nativeLoad.Addr, storePc = nativeStore.Addr, producerPc = producer.Addr;
        Anchor(effects, "native-load-store-and-producer", producers: 2);
        Program.Check(TypedInterfaceStackSnapshot.Trim(effects.Function, effects.Proofs) == 1, "pure stack capture can be consumed beside retained effects");
        DeadCode.Run(effects.Function);
        Program.Check(!nativeLoad.Dead && !nativeStore.Dead && ReferenceEquals(nativeStore.In[1], nativeLoad) &&
            nativeLoad.Addr == loadPc && nativeStore.Addr == storePc && loadPc < storePc &&
            nativeLoad.Block!.Nodes.IndexOf(nativeLoad) < nativeStore.Block!.Nodes.IndexOf(nativeStore),
            "a real memory read/fault remains directly retained by its original store, in order and at its original PCs");
        Program.Check(!producer.Dead && producer.Block!.Nodes.Contains(producer) && producer.Addr == producerPc,
            "removing a synthetic snapshot does not erase the original effectful producer");
        Typed(effects.Fixture, Builder(effects.Fixture).Build(), "effects-survive-cleanup", producers: 2);
        positive++;

        foreach (var (name, prepare) in new (string, Action<Fixture, Node[]>)[]
        {
            ("real-unannotated-load", (f, _) => ((CallInfo)f.Dispatch.Aux!).SpeculativeStackInputs = null),
            ("capture-has-a-real-extra-user", (f, n) => f.Insert(f.Join.Terminator!, Op.Store, VT.None, f.PayloadNode, n[0])),
            ("genuine-stack-ABI", (f, _) =>
            {
                var parameters = f.Invoke.Parameters.ToList();
                for (int i = parameters.Count; i < 8; i++) parameters.Add(new ParamDef { Position = i, Name = "arg" + i, Type = f.Long });
                f.Invoke.Parameters = parameters.ToArray();
            })
        })
        {
            Context c = Make(prepare: prepare);
            Program.Check(!Program.Expressions(c.Body).OfType<HCall>().Any(x => ReferenceEquals(x.Method, c.Fixture.Invoke)) &&
                Program.Expressions(c.Body).OfType<HOpaque>().Any(o => o.Text == "call_indirect"), name + ": no complete successful typed anchor");
            RefusedRegistration(c, name); negative++;
        }

        foreach (bool semantic in new[] { false, true })
        {
            Context c = Make(beforeBuild: (f, builder, captures) =>
            {
                if (semantic)
                    ((Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(builder)!)
                        .Add(captures[0], new SVal(new HConst(77L, f.Long)));
                else
                    ((HashSet<Node>)typeof(HirBuilder).GetField("_materialize", Fixture.Private)!.GetValue(builder)!).Add(captures[0]);
            });
            RefusedRegistration(c, semantic ? "cached-meaning-is-not-disposable" : "materialized-load-is-not-disposable"); negative++;
        }

        Context effectAddress = Make(prepare: (f, captures) =>
        {
            Node origin = f.Insert(f.Klass, Op.Load, VT.I64, f.PayloadNode); origin.Addr = 0x10008;
            captures[0].In[0] = origin;
            ((CallInfo)f.Dispatch.Aux!).SpeculativeStackInputs![captures[0]] = (1, origin);
        });
        Typed(effectAddress.Fixture, effectAddress.Body, "typed-anchor-does-not-authorize-effectful-address");
        RefusedRegistration(effectAddress, "effectful-address-slice");
        Node realAddressRead = effectAddress.Captures[0].In[0];
        DeadCode.Run(effectAddress.Function);
        Program.Check(!realAddressRead.Dead && realAddressRead.Block!.Nodes.Contains(realAddressRead),
            "the original real address read cannot disappear through unused synthetic-input cleanup");
        negative++;

        Context unordered = Make(prepare: (f, _) =>
        {
            int last = f.Dispatch.In.Length - 1; var info = (CallInfo)f.Dispatch.Aux!;
            (f.Dispatch.In[5], f.Dispatch.In[last]) = (f.Dispatch.In[last], f.Dispatch.In[5]);
            (info.Slots[5], info.Slots[last]) = (info.Slots[last], info.Slots[5]);
        });
        RefusedRegistration(unordered, "interleaved-stack-slot-is-not-the-original-physical-snapshot"); negative++;

        foreach (var (name, change) in new (string, Action<Context>)[]
        {
            ("call-owner", c => c.Call.Block = new Block { Id = 99 }),
            ("copied-call-info", c => { CallInfo old = c.Info; c.Call.Aux = new CallInfo { Indirect = true, Slots = old.Slots.ToList(), SpeculativeStackInputs = new(old.SpeculativeStackInputs!) }; }),
            ("copied-slot-list", c => c.Info.Slots = c.Info.Slots.ToList()),
            ("copied-input-array", c => c.Call.In = c.Call.In.ToArray()),
            ("slot-changed", c => c.Info.Slots[^1] = new(ArgSlotKind.Stack, 3)),
            ("address-replaced", c => c.Captures[0].In[0] = c.Fixture.Insert(c.Captures[0], Op.Add, VT.I64, c.Captures[0].In[0], c.Fixture.Constant(c.Fixture.Join, 0))),
            ("address-offset-mutated", c => c.Captures[0].In[0].In[1].Imm += 8),
            ("address-input-array-replaced", c => c.Captures[0].In[0].In = c.Captures[0].In[0].In.ToArray()),
            ("origin-dictionary-replaced", c => c.Info.SpeculativeStackInputs = new(c.Info.SpeculativeStackInputs!)),
            ("origin-address-changed", c => c.Info.SpeculativeStackInputs![c.Captures[0]] = (1, c.Fixture.PayloadNode)),
            ("capture-native-PC", c => c.Captures[0].Addr -= 4),
            ("call-native-PC", c => c.Call.Addr += 4),
            ("capture-width", c => c.Captures[0].Type = VT.I32),
            ("capture-removed-from-owner", c => c.Fixture.Join.Nodes.Remove(c.Captures[0])),
            ("capture-extra-user", c => c.Fixture.Insert(c.Fixture.Join.Terminator!, Op.Store, VT.None, c.Fixture.PayloadNode, c.Captures[0])),
            ("capture-now-has-cached-meaning", c =>
                ((Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(c.Builder)!)
                    .Add(c.Captures[0], new SVal(new HConst(77L, c.Fixture.Long)))),
            ("capture-now-materialized", c =>
                ((HashSet<Node>)typeof(HirBuilder).GetField("_materialize", Fixture.Private)!.GetValue(c.Builder)!).Add(c.Captures[0])),
            ("chosen-invocation-no-longer-bound", c => c.Builder.ChosenCalls.Remove(c.Call)),
            ("ABI-unknown", c => c.Abi.Known = false),
            ("ABI-now-needs-stack", c => c.Abi.Params[^1] = c.Abi.Params[^1] with { Position = 8 }),
            ("method-return-signature-changed", c => c.Fixture.Invoke.ReturnType = c.Fixture.Long),
            ("function-range-changed", c => c.Function.End += 4),
            ("stack-pointer-root-replaced", c =>
            {
                Node root = c.Function.NewNode(Op.Param, VT.I64, null); root.Imm = c.Function.Regs.StackPointer;
                c.Function.Params[c.Function.Regs.StackPointer] = root;
            })
        })
        {
            Context c = Make(); Anchor(c, "before-" + name); change(c);
            Node[] inputs = c.Call.In; CallInfo info = c.Info; List<ArgSlot> slots = info.Slots; string before = Snapshot(c);
            Program.Check(TypedInterfaceStackSnapshot.Trim(c.Function, c.Proofs) == 0, name + ": stale successful witness must not authorize a mutation");
            Program.Check(ReferenceEquals(c.Call.In, inputs) && ReferenceEquals(c.Call.Aux, info) && ReferenceEquals(c.Info.Slots, slots) && before == Snapshot(c),
                name + ": refusal preserves all current nodes, inputs, slots, origins and native PCs");
            negative++;
        }

        Context wrongFunction = Make(); Anchor(wrongFunction, "owner-function");
        var foreign = new Function { Regs = RegisterModel.Arm64, Address = wrongFunction.Function.Address, End = wrongFunction.Function.End };
        string original = Snapshot(wrongFunction);
        Program.Check(TypedInterfaceStackSnapshot.Trim(foreign, wrongFunction.Proofs) == 0 && original == Snapshot(wrongFunction),
            "a proof cannot cross into another function with the same numeric address"); negative++;

        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "unused-stack-snapshot-before-frame-rewrite", pass = true, positive, negative,
            checks = Program.Checks - first, runtime_cases = 0, actual_game_hits_claimed = 0,
            whole_method_acceptance_claimed = 0,
            scope = "fully successful typed invocation; exact unused synthetic stack origin; native effects and strict stale-proof rejection retained"
        }));
        Console.WriteLine($"UNUSED_STACK_SNAPSHOT_INTERFACE_SMOKE_PASS positive={positive} negative={negative} checks={Program.Checks - first} runtime_cases=0");
    }

    private static void RefusedRegistration(Context c, string name)
    {
        Program.Check(c.Proofs.Count == 0, name + ": no unproved synthetic-load consumption witness");
        string before = Snapshot(c);
        Program.Check(TypedInterfaceStackSnapshot.Trim(c.Function, c.Proofs) == 0, name + ": no unused-stack inputs removed");
        Program.Check(before == Snapshot(c) && c.Captures.All(n => !n.Dead && n.Block!.Nodes.Contains(n)),
            name + ": every current input and load remains observable");
    }
}
