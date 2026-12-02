using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

internal static class SpeculativeStackCaptureCases
{
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        SpeculativeStackCaptureLifterCases.Run();
        foreach (int count in Enumerable.Range(1, 4))
        {
            Fixture f = Create(Result.Void);
            for (int slot = 0; slot < count; slot++) Capture(f, slot);
            Accepted(f, "void-with-" + count + "-physical-stack-captures");
            positive++;
        }
        foreach (Result result in new[] { Result.Scalar, Result.Pair })
        {
            Fixture f = Create(result);
            for (int slot = 0; slot < 4; slot++) Capture(f, slot);
            HMethod body = Accepted(f, result + "-with-physical-stack-captures");
            if (result == Result.Pair) runtime += DeclaredInterfaceRuntime.Verify(f, body);
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Fixture, Node>)[]
        {
            ("real-unannotated-load-even-at-call-PC", (f, n) => Info(f).SpeculativeStackInputs = null),
            ("different-recorded-address-object", (f, n) =>
            {
                Node other = f.Insert(f.Dispatch, Op.Add, VT.I64, n.In[0], f.Constant(f.Join, 0));
                Info(f).SpeculativeStackInputs![n] = (0, other);
            }),
            ("rewritten-address-keeps-old-provenance", (f, n) =>
                n.In[0] = f.Insert(f.Dispatch, Op.Add, VT.I64, n.In[0], f.Constant(f.Join, 0))),
            ("mismatched-current-stack-slot", (f, n) =>
                Info(f).Slots[^1] = new ArgSlot(ArgSlotKind.Stack, 1)),
            ("non-stack-current-input", (f, n) =>
                Info(f).Slots[^1] = new ArgSlot(ArgSlotKind.IntReg, 7)),
            ("out-of-range-original-speculative-slot", (f, n) =>
            {
                Info(f).Slots[^1] = new ArgSlot(ArgSlotKind.Stack, 4);
                Info(f).SpeculativeStackInputs![n] = (4, n.In[0]);
            }),
            ("duplicate-stack-slot", (f, n) => Capture(f, 0)),
            ("same-capture-used-twice", (f, n) =>
            {
                f.Dispatch.In = f.Dispatch.In.Append(n).ToArray();
                Info(f).Slots.Add(new ArgSlot(ArgSlotKind.IntReg, 7));
            }),
            ("identity-alias-is-not-the-recorded-load", (f, n) =>
            {
                Node zero = f.Insert(f.Dispatch, Op.Const, VT.I64);
                Node alias = f.Insert(f.Dispatch, Op.Add, VT.I64, n, zero);
                alias.Addr = f.Dispatch.Addr;
                f.Dispatch.In[^1] = alias;
            }),
            ("copied-load-does-not-inherit-provenance", (f, n) =>
            {
                Node copy = f.Insert(f.Dispatch, Op.Load, VT.I64, n.In[0]);
                copy.Addr = n.Addr;
                n.Dead = true;
                f.Dispatch.In[^1] = copy;
            }),
            ("copied-callinfo-has-no-provenance", (f, n) =>
            {
                CallInfo old = Info(f);
                f.Dispatch.Aux = new CallInfo { Indirect = old.Indirect,
                    Target = old.Target, NoReturn = old.NoReturn, Intrinsic = old.Intrinsic,
                    Slots = old.Slots.ToList() };
            }),
            ("provenance-from-another-call", (f, n) =>
            {
                Fixture other = Create(Result.Void);
                Capture(other, 0);
                Info(f).SpeculativeStackInputs = Info(other).SpeculativeStackInputs;
            }),
            ("capture-used-after-call", (f, n) =>
            {
                Node ret = f.Join.Nodes.Single(x => x.Op == Op.Return);
                f.Insert(ret, Op.Store, VT.None, f.ReceiverNode, n);
            }),
            ("native-load-at-a-different-instruction", (f, n) => n.Addr -= 4),
            ("capture-with-nonstandard-memory-annotation", (f, n) => n.Aux = new object()),
            ("live-void-return-lane-still-rejected", (f, n) => f.ConsumeSecond()),
            ("genuine-additional-stack-ABI-still-rejected", (f, n) =>
            {
                var parameters = f.Invoke.Parameters.ToList();
                for (int i = parameters.Count; i < 8; i++)
                    parameters.Add(new Rewind.Model.ParamDef { Position = i, Name = "arg" + i, Type = f.Long });
                f.Invoke.Parameters = parameters.ToArray();
            })
        })
        {
            Fixture f = Create(Result.Void); Node capture = Capture(f, 0);
            change(f, capture);
            Rejected(f, name); negative++;
        }

        var packedCases = RunPromotedPacks();
        positive += packedCases.Positive; negative += packedCases.Negative;

        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new {
            suite = "speculative-stack-interface-captures", pass = true,
            positive, negative, promoted_pack_positive = packedCases.Positive, promoted_pack_negative = packedCases.Negative,
            machine_cases = SpeculativeStackCaptureLifterCases.MachineCases,
            runtime_cases = runtime, checks = Program.Checks - first,
            actual_game_hits_claimed = 0, whole_method_acceptance_claimed = 0,
            scope = "exact lifter provenance only; original native search, miss calls, reads and return guards preserved"
        }));
        Console.WriteLine($"SPECULATIVE_STACK_INTERFACE_SMOKE_PASS checks={Program.Checks - first} runtime_cases={runtime}; native_effects_retained");
    }

    internal static void RunPromotedPacksOnly()
    {
        int first = Program.Checks;
        var counts = RunPromotedPacks();
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new {
            suite = "promoted-stack-pack-interface", pass = true,
            positive = counts.Positive, negative = counts.Negative,
            checks = Program.Checks - first, runtime_cases = 0,
            actual_game_hits_claimed = 0, whole_method_acceptance_claimed = 0
        }));
        Console.WriteLine($"PROMOTED_STACK_PACK_INTERFACE_SMOKE_PASS checks={Program.Checks - first} runtime_cases=0");
    }

    private static (int Positive, int Negative) RunPromotedPacks()
    {
        int positive = 0, negative = 0;
        foreach (int count in Enumerable.Range(1, 4))
        {
            Fixture f = Create(Result.Void);
            for (int slot = 0; slot < count; slot++) PackedCapture(f, slot, phis: false);
            Accepted(f, "promoted-constant-pack-count-" + count); positive++;
        }
        {
            Fixture f = Create(Result.Void);
            PackedCapture(f, 0, phis: true);
            Accepted(f, "promoted-pack-from-two-existing-join-phis"); positive++;
        }
        foreach (var (name, change) in new (string, Action<Fixture, Node>)[]
        {
            ("pack-output-is-not-64-bits", (f, pack) => pack.Type = VT.I32),
            ("pack-input-is-not-32-bits", (f, pack) => pack.In[0].Type = VT.I64),
            ("pack-has-extra-annotation", (f, pack) => pack.Aux = new object()),
            ("pack-has-nonzero-immediate", (f, pack) => pack.Imm = 1),
            ("pack-has-dead-input", (f, pack) => pack.In[0].Dead = true),
            ("pack-is-not-at-dispatch-PC", (f, pack) => pack.Addr -= 4),
            ("pack-is-not-a-stack-snapshot", (f, pack) => Info(f).Slots[^1] = new ArgSlot(ArgSlotKind.IntReg, 7)),
            ("pack-exceeds-speculative-stack-range", (f, pack) => Info(f).Slots[^1] = new ArgSlot(ArgSlotKind.Stack, 4)),
            ("same-pack-in-two-call-inputs", (f, pack) =>
            {
                f.Dispatch.In = f.Dispatch.In.Append(pack).ToArray();
                Info(f).Slots.Add(new ArgSlot(ArgSlotKind.Stack, 1));
            }),
            ("unrelated-pack-in-join-prefix", (f, pack) =>
            {
                Node unused = f.Insert(f.Dispatch, Op.Concat, VT.I64, pack.In[0], pack.In[1]);
                unused.Addr = f.Dispatch.Addr;
            }),
            ("concat-still-disallowed-in-native-search-region", (f, pack) =>
            {
                Node extra = f.Insert(f.Fast.Terminator!, Op.Concat, VT.I64,
                    f.Constant(f.Fast, 11, VT.I32), f.Constant(f.Fast, 13, VT.I32));
                extra.Addr = f.Dispatch.Addr;
            }),
            ("real-native-load-is-not-a-promoted-leaf", (f, pack) =>
            {
                Node load = f.Insert(pack, Op.Load, VT.I32, f.ReceiverNode);
                load.Addr = f.Dispatch.Addr;
                pack.In[0] = load;
            }),
            ("pack-does-not-permit-genuine-stack-ABI", (f, pack) =>
            {
                var parameters = f.Invoke.Parameters.ToList();
                for (int i = parameters.Count; i < 8; i++)
                    parameters.Add(new Rewind.Model.ParamDef { Position = i, Name = "arg" + i, Type = f.Long });
                f.Invoke.Parameters = parameters.ToArray();
            })
        })
        {
            Fixture f = Create(Result.Void); Node pack = PackedCapture(f, 0, phis: false);
            change(f, pack); Rejected(f, name); negative++;
        }
        {
            Fixture f = Create(Result.Void); Node pack = PackedCapture(f, 0, phis: false);
            Node producer = f.Insert(pack, Op.Call, VT.None, f.Function.Params[1]);
            producer.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node returned = f.Insert(pack, Op.Proj, VT.I64, producer); returned.Imm = CallResult.IntReturn;
            pack.In[0] = f.Insert(pack, Op.Trunc, VT.I32, returned);
            HMethod body = Rejected(f, "pack-does-not-hide-effectful-prefix-producer"); negative++;
            HBlock joined = body.Blocks.Single(b => b.Id == f.Join.Id);
            int producedAt = joined.Statements.FindIndex(s => s.Address == producer.Addr &&
                Program.Expressions(s).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Stage)));
            int dispatchAt = joined.Statements.FindIndex(s => s.Address == f.Dispatch.Addr &&
                Program.Expressions(s).OfType<HOpaque>().Any(o => o.Text == "call_indirect"));
            Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 2 &&
                producedAt >= 0 && dispatchAt > producedAt,
                "refused promoted pack retains both producers once, with the extra producer at its native PC before dispatch");
        }
        return (positive, negative);
    }

    private static Node PackedCapture(Fixture f, int slot, bool phis)
    {
        Node originalCapture = Capture(f, slot);
        Node Half(int value)
        {
            if (!phis)
            {
                Node constant = f.Insert(f.Dispatch, Op.Const, VT.I32); constant.Imm = value;
                return constant;
            }
            Node phi = f.Function.NewNode(Op.Phi, VT.I32, f.Join,
                f.Constant(f.Fast, value, VT.I32), f.Constant(f.Slow, value + 10, VT.I32));
            f.Join.Phis.Add(phi);
            return phi;
        }
        Node pack = f.Insert(f.Dispatch, Op.Concat, VT.I64, Half(slot + 1), Half(slot + 2));
        pack.Addr = f.Dispatch.Addr;
        originalCapture.Dead = true;
        f.Dispatch.In[^1] = pack;
        Program.Check(Info(f).SpeculativeStackInputs!.ContainsKey(originalCapture) &&
            !Info(f).SpeculativeStackInputs!.ContainsKey(pack),
            "stack promotion retains historical load provenance without transferring it to a new pure pack");
        return pack;
    }

    private static Fixture Create(Result result)
    {
        var f = new Fixture(result);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        return f;
    }

    private static CallInfo Info(Fixture f) => (CallInfo)f.Dispatch.Aux!;

    private static Node Capture(Fixture f, int slot)
    {
        int register = f.Function.Regs.StackPointer;
        if (!f.Function.Params.TryGetValue(register, out Node? sp))
        {
            sp = f.Function.NewNode(Op.Param, VT.I64, null);
            sp.Imm = register;
            f.Function.Params[register] = sp;
        }
        Node address = sp;
        if (slot != 0)
        {
            Node offset = f.Insert(f.Dispatch, Op.Const, VT.I64); offset.Imm = slot * 8;
            offset.Addr = f.Dispatch.Addr;
            address = f.Insert(f.Dispatch, Op.Add, VT.I64, sp, offset);
            address.Addr = f.Dispatch.Addr;
        }
        Node load = f.Insert(f.Dispatch, Op.Load, VT.I64, address);
        load.Addr = f.Dispatch.Addr;
        f.Dispatch.In = f.Dispatch.In.Append(load).ToArray();
        Info(f).Slots.Add(new ArgSlot(ArgSlotKind.Stack, slot));
        (Info(f).SpeculativeStackInputs ??= [])[load] = (slot, address);
        return load;
    }

    private static HMethod Accepted(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot() &&
            Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1,
            name + ": pure snapshots keep one original producer and no MIR node, edge or input changed");
        HCall[] calls = Program.Expressions(body).OfType<HCall>()
            .Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Program.Check(calls.Length == 1 && calls[0].Virtual &&
            calls[0].Arguments.Length == f.Invoke.Parameters.Length &&
            calls[0].This?.Type?.Definition is { IsInterface: true },
            name + ": exact declared interface ABI invocation, without speculative stack arguments");
        Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect"),
            name + ": invocation resolved after all original search guards");
        Program.Check(body.UnidentifiedNativeCalls.Count(x => x.TargetAddress == Fixture.Helper) == 1 &&
            Program.Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1,
            name + ": original effectful miss helper and native observation retained");
        Program.Check(body.Notes.Count(n => n.Contains("declared interface receiver;", StringComparison.Ordinal)) == 1,
            name + ": source note identifies the real interface proof");
        Program.Check(!body.Blocks.SelectMany(b => b.Statements)
            .Where(s => s.Address == f.Dispatch.Addr)
            .SelectMany(Program.Expressions).OfType<HOpaque>().Any(o => o.Text == "load8"),
            name + ": synthetic captures do not become extra native memory observations");
        foreach (Node nativeRead in new[] { f.Pointer, f.Descriptor })
            Program.Check(body.Blocks.SelectMany(b => b.Statements)
                .Any(s => s.Address == nativeRead.Addr &&
                    Program.Expressions(s).OfType<HOpaque>().Any(o => o.Text == "load8")),
                name + ": genuine pointer/descriptor memory read retained");
        return body;
    }

    private static HMethod Rejected(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": refusal leaves native MIR intact");
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
            Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect") &&
            body.Problems.Count > 0, name + ": retain unresolved invocation rather than erase a real use or read");
        return body;
    }
}
