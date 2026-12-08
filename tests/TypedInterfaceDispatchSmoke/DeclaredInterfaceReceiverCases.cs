using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class DeclaredInterfaceReceiverCases
{
    internal static void Run()
    {
        int firstCheck = Program.Checks, positive = 0, negative = 0, metadataNegative = 0, runtime = 0;
        foreach (var (name, fixture) in new[]
        {
            ("declared-interface-pair", Create()),
            ("declared-interface-scalar", Create(Result.Scalar)),
            ("declared-interface-void", Create(Result.Void)),
            ("declared-slot-one", Create(slot: 1)),
            ("declared-indexed-search", Create(indexed: true)),
            ("declared-reversed-entry-arms", Create(reverse: true))
        })
        {
            HMethod body = Accepted(fixture, name); positive++;
            if (name == "declared-interface-pair") runtime += DeclaredInterfaceRuntime.Verify(fixture, body);
        }

        // No concrete implementation identity is available to the new branch.
        var dynamic = Create();
        dynamic.Receiver.Flags &= ~TypeDef.Sealed;
        dynamic.Receiver.InterfaceOffsets = [];
        dynamic.Receiver.VTable = [];
        Accepted(dynamic, "no-concrete-receiver-vtable"); positive++;

        var derived = Create();
        TypeDef derivedInterface = Interface(derived, "IDerivedReceiver");
        derivedInterface.Interfaces = [derived.Interface.Sig];
        derived.Caller.Parameters[0].Type = derivedInterface.Sig;
        Accepted(derived, "declared-derived-interface-exact-base-contract"); positive++;

        foreach (bool laterStore in new[] { false, true })
        {
            Fixture captured = Create();
            FieldDef field = CaptureField(captured, laterStore);
            HMethod body = Accepted(captured, laterStore ? "field-snapshot-before-later-write" : "field-snapshot");
            HCall invocation = Program.Expressions(body).OfType<HCall>().Single(c => ReferenceEquals(c.Method, captured.Invoke));
            Program.Check(invocation.This is HLocal,
                "field receiver is the captured reference, never a second field read after the miss helper");
            Program.Check(Program.Expressions(body).OfType<HField>().Count(x => ReferenceEquals(x.Field, field)) == (laterStore ? 2 : 1),
                "one original receiver read; any original field write remains at its own site");
            positive++;
        }

        var factory = Create();
        MethodDef producer = CaptureCall(factory);
        HMethod factoryBody = Accepted(factory, "original-receiver-factory-once");
        HCall factoryInvocation = Program.Expressions(factoryBody).OfType<HCall>().Single(c => ReferenceEquals(c.Method, factory.Invoke));
        Program.Check(factoryInvocation.This is HLocal &&
            Program.Expressions(factoryBody).OfType<HCall>().Count(c => ReferenceEquals(c.Method, producer)) == 1,
            "the original factory is evaluated once before search, even on the miss arm");
        positive++;

        foreach (string flow in new[] { "direct", "phi", "phi-chain", "diamond" })
        {
            Fixture padded = PaddedReturnCases.Create(flow);
            padded.Caller.Parameters[0].Type = padded.Interface.Sig;
            Accepted(padded, "declared-padded-pair-" + flow); positive++;
        }

        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("object-declaration-is-not-interface-provenance", f => f.Caller.Parameters[0].Type = f.Object.Sig),
            ("unrelated-interface", f => f.Caller.Parameters[0].Type = Interface(f, "IUnrelated").Sig),
            ("wrong-dispatch-receiver", f => f.Dispatch.In[1] = f.PayloadNode),
            ("wrong-hidden-descriptor", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("missing-helper-contract", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD),
            ("changed-fast-slot", f => f.Lookup.In[2].Imm = 1),
            ("intervening-effect", f => f.AddSnapshotProducer(materialized: false)),
            ("padded-word-observed-as-raw-integer", f => f.PairFields[1].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I2))
        })
        {
            Fixture f = Create(); change(f); Rejected(f, name); negative++;
        }
        var separated = Create();
        separated.Insert(separated.Second, Op.Const, VT.I64);
        Rejected(separated, "live-return-lane-outside-projection-window"); negative++;

        // Exact metadata negatives are checked before HIR construction. They do not
        // ask general recovery to accept a malformed model or cyclic type hierarchy.
        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("ambiguous-declared-slot", f => f.Interface.Methods = [f.Invoke, f.Invoke]),
            ("foreign-slot-owner", f => f.Invoke.DeclaringType = f.Payload),
            ("unbound-method-row", f => f.Model.Methods[0] = f.Implementation),
            ("unbound-type-row", f => f.Model.Types[2] = f.Payload),
            ("slot-not-declared-on-target", f => f.Invoke.Slot = 7),
            ("nonvirtual-interface-method", f => f.Invoke.Flags &= unchecked((ushort)~MethodDef.Virtual)),
            ("default-interface-body-outside-contract", f => f.Invoke.Flags &= unchecked((ushort)~MethodDef.Abstract)),
            ("static-interface-method", f => f.Invoke.Flags |= MethodDef.Static),
            ("nonpublic-interface-slot", f => f.Invoke.Flags = (ushort)((f.Invoke.Flags & ~7) | 1)),
            ("imported-interface", f => f.Interface.Flags |= 0x1000),
            ("winrt-interface", f => f.Interface.Flags |= 0x4000),
            ("generic-interface", f => f.Interface.GenericParameters =
                [new GenericParam { Index = 0, Name = "T", OwnerType = f.Interface }]),
            ("generic-interface-method", f => f.Invoke.GenericParameters =
                [new GenericParam { Index = 0, Name = "T", OwnerMethod = f.Invoke, IsMethodParameter = true }]),
            ("byref-result", f => f.Invoke.ReturnType = f.Model.Sigs.ByRef(f.Long)),
            ("interface-parent-cycle", f => f.Interface.Interfaces = [f.Interface.Sig]),
            ("imported-parent", f =>
            {
                TypeDef parent = Interface(f, "IImportedParent"); parent.Flags |= 0x1000;
                f.Interface.Interfaces = [parent.Sig];
            })
        })
        {
            Fixture f = Create(); change(f);
            Program.Check(DeclaredInterfaceDispatchProof.Select(f.Model, (TypeDefSig)f.Interface.Sig,
                (TypeDefSig)f.Caller.Parameters[0].Type, 0) == null, name);
            metadataNegative++;
        }

        // The successor has not been emitted when the invocation is visited. The
        // complete immutable-MIR check must still see direct and identity-alias phi uses.
        foreach (bool alias in new[] { false, true })
        {
            Fixture f = Create();
            var later = new Block { Id = f.Function.Blocks.Count, Start = 0x10400, End = 0x10440 };
            f.Function.Blocks.Add(later);
            Node source = f.ReceiverNode;
            if (alias)
            {
                Node zero = f.Function.NewNode(Op.Const, VT.I64, later);
                later.Nodes.Add(zero);
                source = f.Function.NewNode(Op.Add, VT.I64, later, [source, zero]);
                later.Nodes.Add(source);
            }
            Node phi = f.Function.NewNode(Op.Phi, VT.I64, later, [source]);
            later.Phis.Add(phi);
            Program.Check(!DeclaredInterfaceDispatchProof.ImmutableSource(f.Function, f.ReceiverNode),
                alias ? "unvisited successor identity alias enters phi" : "unvisited successor receiver enters phi");
            metadataNegative++;
        }

        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "declared-interface-dispatch", pass = true, positive, negative, metadata_negative = metadataNegative,
            checks = Program.Checks - firstCheck, runtime_cases = runtime, emitted_fragment_runtime = runtime,
            scope = "typed-interface-invocation-only; native search, miss effects and diagnostics retained",
            actual_game_hits_claimed = 0
        }));
        Console.WriteLine($"DECLARED_INTERFACE_DISPATCH_SMOKE_PASS checks={Program.Checks - firstCheck} runtime_cases={runtime}; native_search_effects_remain_explicit; actual_game_hits_not_claimed");
    }

    private static Fixture Create(Result result = Result.Pair, int slot = 0, bool indexed = false, bool reverse = false)
    {
        var f = new Fixture(result, slot, indexed, reverse);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        return f;
    }

    private static TypeDef Interface(Fixture f, string name)
    {
        var t = new TypeDef { Index = f.Model.Types.Length, Namespace = "Fixture", Name = name,
            Assembly = f.Host.Assembly, Flags = 1 | TypeDef.Interface | TypeDef.Abstract };
        t.Sig = f.Model.Sigs.TypeDef(t);
        f.Model.Types = f.Model.Types.Append(t).ToArray();
        t.Assembly.Types.Add(t);
        return t;
    }

    private static FieldDef CaptureField(Fixture f, bool laterStore)
    {
        f.Caller.Parameters[0].Type = f.Host.Sig;
        var field = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = f.Host, Name = "Receiver",
            Type = f.Interface.Sig, Offset = 16, Attrs = 6 };
        f.Host.Fields = f.Host.Fields.Append(field).ToArray();
        f.Model.Fields = f.Model.Fields.Append(field).ToArray();
        Node displacement = f.Insert(f.Klass, Op.Const, VT.I64); displacement.Imm = 16;
        Node address = f.Insert(f.Klass, Op.Add, VT.I64, f.ReceiverNode, displacement);
        Node load = f.Insert(f.Klass, Op.Load, VT.I64, address);
        f.Klass.In[0] = load; f.Lookup.In[0] = load; f.Dispatch.In[1] = load;
        if (laterStore)
        {
            Node zero = f.Insert(f.Klass, Op.Const, VT.I64);
            f.Insert(f.Klass, Op.Store, VT.None, address, zero);
        }
        return field;
    }

    private static MethodDef CaptureCall(Fixture f)
    {
        var method = new MethodDef { Index = f.Model.Methods.Length, Name = "Acquire", DeclaringType = f.Host,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, Address = 0x7100,
            ReturnType = f.Interface.Sig,
            Parameters = [new ParamDef { Position = 0, Name = "candidate", Type = f.Interface.Sig }] };
        f.Model.Methods = f.Model.Methods.Append(method).ToArray();
        f.Host.Methods = f.Host.Methods.Append(method).ToArray();
        f.Model.MethodsByAddress[method.Address] = [method];
        Node call = f.Insert(f.Klass, Op.Call, VT.None, f.ReceiverNode);
        call.Aux = new CallInfo { Target = method.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node result = f.Insert(f.Klass, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn; result.Addr = call.Addr;
        f.Klass.In[0] = result; f.Lookup.In[0] = result; f.Dispatch.In[1] = result;
        return method;
    }

    private static HMethod Accepted(Fixture f, string name)
    {
        string before = f.IrSnapshot();
        HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": no native node, edge, predecessor or scope changed");
        HCall[] calls = Program.Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Program.Check(calls.Length == 1 && calls[0].Virtual &&
            calls[0].This?.Type?.Definition is { IsInterface: true } &&
            calls[0].Arguments.Length == f.Invoke.Parameters.Length && calls[0].Type?.Key == f.Invoke.ReturnType.Key,
            name + ": one real callvirt to the exact interface slot and signature");
        Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text is "call_indirect" or "unknown_call_return_x1"),
            name + ": only the invocation and its exact result lanes are repaired");
        Program.Check(body.UnidentifiedNativeCalls.Count == 0 && body.RetainedEffectfulNativeCalls.Count(x => x.TargetAddress == Fixture.Helper) == 1 &&
            Program.Expressions(body).OfType<HOpaque>().Count(o => o.Text == "native_0x1F4D06C") == 1 &&
            body.Problems.Count > 0, name + ": original slow helper, observations and gaps remain");
        Program.Check(body.Notes.Count(n => n.Contains("declared interface receiver;", StringComparison.Ordinal)) == 1,
            name + ": new proof is attributed once, not to a fabricated concrete implementation");
        var invocation = body.Blocks.SelectMany(b => b.Statements.Select(s => (Block: b, Statement: s)))
            .Single(x => Program.Expressions(x.Statement).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)));
        Program.Check(invocation.Block.Id == f.Join.Id, name + ": call remains in its original join after search");
        int callAt = invocation.Block.Statements.IndexOf(invocation.Statement), previous = -1;
        foreach (Node read in new[] { f.Pointer, f.Descriptor }.OrderBy(n => f.Join.Nodes.IndexOf(n)))
        {
            int[] matches = invocation.Block.Statements.Select((s, i) => (Statement: s, Index: i))
                .Where(x => x.Statement.Address == read.Addr &&
                    Program.Expressions(x.Statement).OfType<HOpaque>().Any(o => o.Text == "load8"))
                .Select(x => x.Index).ToArray();
            Program.Check(matches.Length == 1 && matches[0] > previous && matches[0] < callAt,
                name + ": original selected pointer/descriptor read occurs once, in native order");
            previous = matches[0];
        }
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1,
            name + ": original argument producer occurs once");
        return body;
    }

    private static void Rejected(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": refusal does not mutate native input");
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
            Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "call_indirect") &&
            body.Problems.Count > 0, name + ": retain the unresolved invocation instead of guessing a contract");
    }
}
