using System.Collections.Concurrent;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Real-shape source fixtures for the PassengerColorManager ref/out forwarding family.
// Root runs these with the common source gate; this file does not claim a recovered game method.
internal static class ForwardedByRefInterfaceCases
{
    private sealed record Case(Fixture Fixture, TypeSig Held, int SourceIndex);
    private sealed record Built(HirBuilder Builder, HMethod Body);

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (var (name, c) in new[]
        {
            ("incoming-ref-long", Create()),
            ("incoming-out-int-and-bool-return", Create("int", flags: ParamDef.Out, booleanResult: true)),
            ("incoming-out-bool", Create("bool", flags: ParamDef.Out)),
            ("incoming-out-struct", Create("struct", flags: ParamDef.Out)),
            ("incoming-ref-class", Create("class")),
            ("incoming-ref-array", Create("array")),
            ("incoming-ref-string", Create("string")),
            ("incoming-readonly-ref", Create(flags: ParamDef.In)),
            ("register-x7-forwarded-to-x2", Create(sourceIndex: 7)),
            ("incoming-stack-byref-forwarded-to-x2", Create(sourceIndex: 8)),
            ("indexed-search-slot-eleven", Create("int", indexed: true, slot: 11)),
            ("reversed-search-predecessors", Create("struct", reverse: true)),
            ("closed-owner-T-byref", Create("int", genericOwner: true)),
            ("nested-closed-generic-pointee", Create("nested", genericOwner: true)),
            ("original-scalar-tail-transfer", Create(tail: true)),
            ("unary-out-struct-bool-tail-slot-seven", UnaryTail()),
            ("key-and-three-out-arguments-bool-tail-slot-eleven", MultipleTail()),
        })
        {
            HMethod after = Accepted(c, name);
            if (name == "incoming-ref-long")
                runtime += ForwardedByRefInterfaceRuntime.Verify(c.Fixture, after);
            positive++;
        }

        Case aliases = Create();
        aliases.Fixture.Invoke.Parameters[0].Type = aliases.Fixture.Invoke.Parameters[1].Type;
        aliases.Fixture.Invoke.Parameters[0].Attrs = ParamDef.Out;
        aliases.Fixture.Dispatch.In[2] = aliases.Fixture.PayloadNode;
        HMethod aliasBody = Accepted(aliases, "same-original-byref-in-two-arguments");
        HCall aliasCall = Program.Expressions(aliasBody).OfType<HCall>()
            .Single(c => ReferenceEquals(c.Method, aliases.Fixture.Invoke));
        Program.Check(aliasCall.Arguments.All(a => a is HAddressOf { Target: HDeref { Pointer: HArg { Index: 2 } } }),
            "two aliases remain two uses of the original managed pointer, with no local pointee copy");
        positive++;

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("integer-value-is-not-byref-storage", c => c.Fixture.Caller.Parameters[c.SourceIndex].Type = c.Fixture.Long),
            ("different-pointee-is-not-a-compatible-pointer", c => c.Fixture.Caller.Parameters[c.SourceIndex].Type =
                c.Fixture.Model.Sigs.ByRef(c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.U8))),
            ("unmanaged-pointer-is-not-managed-byref", c => c.Fixture.Caller.Parameters[c.SourceIndex].Type =
                c.Fixture.Model.Sigs.Pointer(c.Held)),
            ("offset-pointer-is-not-original-byref", c =>
            {
                Fixture f = c.Fixture;
                f.Dispatch.In[3] = f.Insert(f.Pointer, Op.Add, VT.I64, f.PayloadNode, f.Constant(f.Start, 8));
            }),
            ("unregistered-param-annotation", c =>
            {
                Fixture f = c.Fixture;
                f.Dispatch.In[3] = new Node { Id = f.Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 2 };
            }),
            ("duplicate-original-param-identity", c => c.Fixture.Function.Params[7] = c.Fixture.PayloadNode),
            ("ambiguous-in-and-out-flags", c => c.Fixture.Invoke.Parameters[1].Attrs = ParamDef.In | ParamDef.Out),
            ("open-pointee", c => c.Fixture.Invoke.Parameters[1].Type = c.Fixture.Model.Sigs.ByRef(
                c.Fixture.Model.Sigs.GenericParam(new GenericParam { Index = 9001, Position = 0,
                    Name = "T", OwnerMethod = c.Fixture.Invoke, IsMethodParameter = true }))),
            ("unknown-interface-receiver", c => c.Fixture.Caller.Parameters[0].Type = c.Fixture.Object.Sig),
            ("other-entry-descriptor", c => c.Fixture.Descriptor.In[0].In[0] = c.Fixture.FastEntry),
        })
        {
            Case c = Create(); mutate(c); string native = c.Fixture.IrSnapshot();
            Built built = Build(c.Fixture);
            Program.Check(!built.Builder.ChosenCalls.ContainsKey(c.Fixture.Dispatch) &&
                !Program.Expressions(built.Body).OfType<HCall>().Any(call => ReferenceEquals(call.Method, c.Fixture.Invoke)),
                name + ": retain the indirect-call gap without inventing storage or a receiver");
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function,
                built.Builder.TypedInterfaceSearchCollapses, c.Fixture.Analysis.Klass,
                c.Fixture.Analysis.Helpers.KindAt) == 0 && native == c.Fixture.IrSnapshot(),
                name + ": no rejected proof may change the search or its helper");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Case, Built>)[]
        {
            ("stale-caller-byref-type", (c, _) => c.Fixture.Caller.Parameters[c.SourceIndex].Type =
                c.Fixture.Model.Sigs.ByRef(c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.U8))),
            ("stale-callee-ref-out-flags", (c, _) => c.Fixture.Invoke.Parameters[1].Attrs = ParamDef.Out),
            ("stale-native-register-identity", (c, _) => c.Fixture.PayloadNode.Imm = 6),
            ("stale-semantic-pointee", (c, b) =>
            {
                var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!
                    .GetValue(b.Builder)!;
                ((SRef)semantics[c.Fixture.PayloadNode]).Type = c.Fixture.Payload.Sig;
            }),
            ("stale-HIR-parameter-pointer", (c, b) =>
            {
                var semantics = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!
                    .GetValue(b.Builder)!;
                var reference = (SRef)semantics[c.Fixture.PayloadNode];
                ((HDeref)reference.Location).Pointer = new HArg(c.SourceIndex) { Type = reference.Type };
            }),
        })
        {
            Case c = Create(); Built built = Build(c.Fixture);
            Program.Check(built.Builder.TypedInterfaceSearchCollapses.Count == 1, name + ": capture exact original evidence");
            mutate(c, built); string native = c.Fixture.IrSnapshot();
            Program.Check(TypedInterfaceSearchCollapse.Fold(c.Fixture.Function,
                built.Builder.TypedInterfaceSearchCollapses, c.Fixture.Analysis.Klass,
                c.Fixture.Analysis.Helpers.KindAt) == 0 && native == c.Fixture.IrSnapshot(),
                name + ": metadata and semantic changes invalidate the saved argument proof");
            negative++;
        }

        Case unrelated = Create(); Built stable = Build(unrelated.Fixture);
        stable.Body.Blocks[0].Statements.Add(new HEval(new HConst(17L, unrelated.Fixture.Long)));
        Program.Check(TypedInterfaceSearchCollapse.Fold(unrelated.Fixture.Function,
            stable.Builder.TypedInterfaceSearchCollapses, unrelated.Fixture.Analysis.Klass,
            unrelated.Fixture.Analysis.Helpers.KindAt) == 1,
            "an unrelated appended HIR statement cannot invalidate the original parameter dependencies");
        positive++;

        PhysicalOnly(genericOwner: false);
        PhysicalOnly(genericOwner: true);
        Console.WriteLine($"FORWARDED_BYREF_INTERFACE_SOURCE_CASES_PASS positive={positive} negative={negative} " +
            $"whole_body_runtime={runtime} checks={Program.Checks - before}; actual_game_hits_not_claimed");
    }

    private static Case Create(string kind = "long", ushort flags = 0, bool booleanResult = false,
        int sourceIndex = 2, bool indexed = false, bool reverse = false, int slot = 0,
        bool genericOwner = false, bool tail = false)
    {
        var f = new Fixture(Result.Scalar, slot, indexed, reverse);
        TypeSig held = kind switch
        {
            "int" => f.Model.Sigs.Primitive(Il2CppTypeEnum.I4),
            "bool" => f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean),
            "struct" => f.Pair.Sig,
            "class" => f.Payload.Sig,
            "string" => f.Model.Sigs.Primitive(Il2CppTypeEnum.String),
            "array" => f.Model.Sigs.SzArray(f.Payload.Sig),
            "nested" => Nested(f),
            _ => f.Long
        };
        TypeSig reference = f.Model.Sigs.ByRef(held);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Caller.Parameters = f.Caller.Parameters.Take(2).Concat(
            Enumerable.Range(2, sourceIndex - 2).Select(i =>
                new ParamDef { Position = i, Name = "unused" + i, Type = f.Long }))
            .Append(new ParamDef { Position = sourceIndex, Name = "forwarded", Type = reference, Attrs = flags }).ToArray();
        f.Invoke.Parameters[1].Type = reference;
        f.Invoke.Parameters[1].Attrs = flags;
        if (booleanResult)
            f.Caller.ReturnType = f.Invoke.ReturnType = f.Implementation.ReturnType =
                f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        f.Receiver.Flags &= ~TypeDef.Sealed;
        f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        if (genericOwner)
        {
            f.Interface.GenericParameters =
                [new GenericParam { Index = 9100, Position = 0, Name = "T", OwnerType = f.Interface }];
            f.Invoke.Parameters[1].Type = f.Model.Sigs.ByRef(f.Model.Sigs.GenericParam(f.Interface.GenericParameters[0]));
            TypeSig target = f.Model.Sigs.GenericInst(f.Interface, [held]);
            f.Caller.Parameters[0].Type = target;
            var usage = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
                .GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
            usage[0x6000] = new MetadataUsage(UsageKind.TypeInfo, f.Interface.Index) { Type = target };
        }
        if (sourceIndex != 2)
        {
            f.Function.Params.Remove(2);
            AbiParam incoming = f.Analysis.Abi.For(f.Caller, [], []).Params
                .Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == sourceIndex);
            if (f.Function.Regs.IsStackPosition(incoming.Position))
            {
                int offset = f.Function.Regs.StackOffsetOf(incoming.Position);
                f.Function.StackParams[offset] = f.PayloadNode;
                f.PayloadNode.Imm = Function.StackParamBase + offset;
            }
            else
            {
                int register = f.Function.Regs.IntArgs[f.Function.Regs.IntRegisterOf(incoming.Position)];
                f.Function.Params[register] = f.PayloadNode; f.PayloadNode.Imm = register;
            }
        }
        if (tail)
        {
            int at = f.Join.Nodes.IndexOf(f.Dispatch);
            foreach (Node n in f.Join.Nodes.Skip(at + 1)) n.Dead = true;
            f.Join.Nodes.RemoveRange(at + 1, f.Join.Nodes.Count - at - 1);
            f.Dispatch.Op = Op.TailCall;
        }
        return new(f, held, sourceIndex);
    }

    private static Case UnaryTail()
    {
        Case c = Create("struct", flags: ParamDef.Out, booleanResult: true, slot: 7, tail: true);
        Fixture f = c.Fixture;
        f.Invoke.Parameters = [new ParamDef { Position = 0, Name = "info",
            Type = f.Model.Sigs.ByRef(c.Held), Attrs = ParamDef.Out }];
        f.Implementation.Parameters = f.Invoke.Parameters;
        f.Dispatch.In = [f.Pointer, f.ReceiverNode, f.PayloadNode, f.Descriptor];
        ((CallInfo)f.Dispatch.Aux!).Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0),
            new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)];
        return c;
    }

    private static Case MultipleTail()
    {
        Case c = Create("int", flags: ParamDef.Out, booleanResult: true, slot: 11, tail: true);
        Fixture f = c.Fixture;
        TypeSig flag = f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        f.Caller.Parameters[1].Type = c.Held;
        f.Stage.Parameters[0].Type = c.Held; f.Stage.ReturnType = c.Held;
        f.Caller.Parameters = f.Caller.Parameters.Concat(new[]
        {
            new ParamDef { Position = 3, Name = "driveOutId", Type = f.Model.Sigs.ByRef(c.Held), Attrs = ParamDef.Out },
            new ParamDef { Position = 4, Name = "selected", Type = f.Model.Sigs.ByRef(flag), Attrs = ParamDef.Out }
        }).ToArray();
        f.Invoke.Parameters = new[]
        {
            new ParamDef { Position = 0, Name = "vid", Type = c.Held },
            new ParamDef { Position = 1, Name = "depth", Type = f.Model.Sigs.ByRef(c.Held), Attrs = ParamDef.Out },
            new ParamDef { Position = 2, Name = "driveOutId", Type = f.Model.Sigs.ByRef(c.Held), Attrs = ParamDef.Out },
            new ParamDef { Position = 3, Name = "selected", Type = f.Model.Sigs.ByRef(flag), Attrs = ParamDef.Out }
        };
        f.Implementation.Parameters = f.Invoke.Parameters;
        Node id = new() { Id = f.Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 3 };
        Node selected = new() { Id = f.Function.NextId++, Op = Op.Param, Type = VT.I64, Imm = 4 };
        f.Function.Params[3] = id; f.Function.Params[4] = selected;
        f.Dispatch.In = [f.Pointer, f.ReceiverNode, f.Argument, f.PayloadNode, id, selected, f.Descriptor];
        ((CallInfo)f.Dispatch.Aux!).Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0),
            new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3),
            new(ArgSlotKind.IntReg, 4), new(ArgSlotKind.IntReg, 5)];
        return c;
    }

    private static TypeSig Nested(Fixture f)
    {
        f.Payload.GenericParameters =
            [new GenericParam { Index = 9101, Position = 0, Name = "TItem", OwnerType = f.Payload }];
        return f.Model.Sigs.GenericInst(f.Payload, [f.Model.Sigs.GenericInst(f.Payload, [f.Long])]);
    }

    private static Built Build(Fixture f)
    {
        var builder = new HirBuilder(f.Analysis, new LiftedMethod { Method = f.Caller,
            Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        return new(builder, builder.Build());
    }

    private static HMethod Accepted(Case c, string name)
    {
        Fixture f = c.Fixture; string native = f.IrSnapshot(); Built built = Build(f);
        HCall[] calls = Program.Expressions(built.Body).OfType<HCall>()
            .Where(call => ReferenceEquals(call.Method, f.Invoke)).ToArray();
        int forwarded = Array.FindIndex(f.Invoke.Parameters, p => p.Type is ByRefSig);
        Program.Check(calls.Length == 1 && calls[0].Virtual && forwarded >= 0 &&
            calls[0].Arguments[forwarded] is HAddressOf { Target: HDeref { Pointer: HArg source } dereference } &&
            source.Index == c.SourceIndex && ReferenceEquals(dereference.Type, c.Held) &&
            calls[0].Arguments[forwarded].Type is ByRefSig expected && ReferenceEquals(expected.ElementType, c.Held),
            name + ": invoke the original slot with the same exact managed pointer and pointee");
        Program.Check(native == f.IrSnapshot() && built.Builder.TypedInterfaceSearchCollapses.Count == 1 &&
            built.Body.UnidentifiedNativeCalls.Count == 0 && built.Body.RetainedEffectfulNativeCalls.Any(call => call.TargetAddress == Fixture.Helper),
            name + ": successful invocation records a complete witness while retaining the original helper");
        Program.Check(TypedInterfaceSearchCollapse.Fold(f.Function, built.Builder.TypedInterfaceSearchCollapses,
            f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1, name + ": the complete original helper/search chain folds");
        DeadCode.Run(f.Function);
        HMethod after = f.Build();
        Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
            after.RetainedEffectfulNativeCalls.Count == 0 && !Program.Expressions(after).OfType<HOpaque>().Any(),
            name + ": fresh complete HIR has no helper/indirect/return-lane gap: " + string.Join("; ", after.Problems));
        Program.Check(Program.Expressions(after).OfType<HCall>().Count(call => ReferenceEquals(call.Method, f.Stage)) == 1 &&
            Program.Expressions(after).OfType<HCall>().Count(call => ReferenceEquals(call.Method, f.Invoke)) == 1,
            name + ": original side effect and original virtual invocation each occur once");
        return after;
    }

    private static void PhysicalOnly(bool genericOwner)
    {
        Case c = Create("int", genericOwner: genericOwner); Fixture f = c.Fixture;
        f.Caller.Parameters[0].Type = f.Object.Sig;
        var values = new List<Node> { f.Pointer };
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        for (int register = 0; register <= 8; register++)
        {
            values.Add(register switch { 0 => f.ReceiverNode, 1 => f.Argument,
                2 => f.PayloadNode, 3 => f.Descriptor, _ => f.Constant(f.Join, 0) });
            slots.Add(new(ArgSlotKind.IntReg, register));
        }
        for (int lane = 0; lane < 16; lane++)
        {
            values.Add(f.Insert(f.Dispatch, Op.Undef, VT.I32));
            slots.Add(new(ArgSlotKind.FloatReg, lane / 2 * 4 + lane % 2));
        }
        f.Dispatch.In = values.ToArray(); ((CallInfo)f.Dispatch.Aux!).Slots = slots;
        Built first = Build(f);
        Program.Check(!first.Builder.ChosenCalls.ContainsKey(f.Dispatch), "physical byref ABI cannot choose an unknown receiver");
        var floating = first.Builder.PlanRetainedInterfaceFloatingSnapshots();
        Program.Check(floating.Count == 1 && TypedInterfaceFloatingSnapshot.Trim(f.Function, floating) == 16,
            "closed byref signature proves only the sixteen unused floating snapshot inputs");
        DeadCode.Run(f.Function);
        Built second = Build(f);
        var integer = second.Builder.PlanRetainedInterfaceIntegerSnapshots();
        Program.Check(integer.Count == 1 && TypedInterfaceIntegerSnapshot.Trim(f.Function, integer) == 5 &&
            ReferenceEquals(RetainedInterfaceSearchProof.Argument(f.Dispatch, 2), f.PayloadNode) &&
            ReferenceEquals(RetainedInterfaceSearchProof.Argument(f.Dispatch, 3), f.Descriptor),
            "exact inflated parameter ABI keeps the byref and descriptor while removing only x4-x8 captures");
        DeadCode.Run(f.Function);
        Built after = Build(f);
        Program.Check(!after.Builder.ChosenCalls.ContainsKey(f.Dispatch) &&
            f.Function.Blocks.Contains(f.Slow) && f.Slow.Nodes.Contains(f.Lookup) && !f.Lookup.Dead,
            "physical trimming never substitutes for receiver or whole-search proof");
    }
}
