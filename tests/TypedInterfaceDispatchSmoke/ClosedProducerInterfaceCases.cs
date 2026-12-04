using System.Collections.Concurrent;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class ClosedProducerInterfaceCases
{
    internal sealed record Case(Fixture Fixture, TypeSig Interface, MethodDef Producer,
        MethodInst Instantiation, Node NativeCall, Node Projection);

    internal static void Run()
    {
        int before = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (bool generic in new[] { true, false })
        {
            Case c = Create(generic); Fixture f = c.Fixture;
            Program.Check(ClosedInterfaceProducerReturn.UniqueProjection(f.Function, c.Projection),
                "the receiver is the unique original x0 projection of an actual call");
            string snapshot = f.IrSnapshot();
            HirBuilder builder = Builder(f); HMethod body = builder.Build();
            Program.Check(snapshot == f.IrSnapshot(), "typing a producer snapshot does not mutate MIR");
            HCall invocation = Program.Expressions(body).OfType<HCall>()
                .Single(h => ReferenceEquals(h.Method, f.Invoke));
            HCall producer = Program.Expressions(body).OfType<HCall>()
                .Single(x => ReferenceEquals(x.Method, c.Producer));
            Program.Check(invocation.Virtual && invocation.This is HLocal local &&
                ReferenceEquals(local.Variable.Type, c.Interface) &&
                ReferenceEquals(producer.Type, c.Interface) &&
                producer.MethodArguments.SequenceEqual(c.Instantiation.MethodArguments),
                "real HirBuilder keeps the closed producer result and exact selected callvirt");
            Program.Check(body.UnidentifiedNativeCalls.Count(n => n.TargetAddress == Fixture.Helper) == 1 &&
                Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "native_0x1F4D06C"),
                "return-type evidence alone does not erase the retained lookup helper");
            positive++;
            Program.Check(TypedInterfaceSearchCollapse.Fold(f.Function, builder.TypedInterfaceSearchCollapses,
                f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 1,
                "the existing same-scope complete-search contract can consume the original typed snapshot");
            DeadCode.Run(f.Function); HMethod after = f.Build();
            Program.Check(after.Problems.Count == 0 && after.UnidentifiedNativeCalls.Count == 0 &&
                !Program.Expressions(after).OfType<HOpaque>().Any(),
                "the actual whole rebuilt method is clean: " + string.Join("; ", after.Problems));
            runtime += ClosedProducerInterfaceRuntime.Verify(c, after);
        }

        foreach (bool generic in new[] { true, false })
        {
            Case c = Create(generic); AddLaterPhiReader(c);
            Program.Check(!DeclaredInterfaceDispatchProof.ImmutableSource(c.Fixture.Function, c.Projection),
                "the global immutable receiver contract still refuses later Phi readers");
            HMethod body = c.Fixture.Build();
            Program.Check(!Program.Expressions(body).OfType<HCall>().Any(h => ReferenceEquals(h.Method, c.Fixture.Invoke)),
                "a known generic return type does not bypass an unproved receiver merge");
            negative++;
        }

        // These use the actual selected producer HCall and cached ABI, then change
        // one piece of original metadata. A good-looking local annotation is not
        // enough to reauthorize an old selected return contract.
        foreach (var (name, mutate) in new (string, Action<Case, HCall, MethodAbi>)[]
        {
            ("foreign-method-variable", (c, h, a) => c.Producer.GenericParameters[0].OwnerMethod = c.Fixture.Invoke),
            ("class-owner-on-method-variable", (c, h, a) => c.Producer.GenericParameters[0].OwnerType = c.Fixture.Host),
            ("wrong-method-variable-position", (c, h, a) => c.Producer.GenericParameters[0].Position = 1),
            ("unbound-method", (c, h, a) => c.Fixture.Model.Methods[c.Producer.Index] = c.Fixture.Stage),
            ("missing-owner-declaration", (c, h, a) => c.Fixture.Host.Methods = []),
            ("wrong-method-arity", (c, h, a) => h.MethodArguments = []),
            ("open-method-argument", (c, h, a) => h.MethodArguments =
                [c.Fixture.Model.Sigs.GenericParam(c.Producer.GenericParameters[0])]),
            ("byref-method-argument", (c, h, a) => h.MethodArguments =
                [c.Fixture.Model.Sigs.ByRef(c.Fixture.Payload.Sig)]),
            ("wrong-closed-method-argument", (c, h, a) => h.MethodArguments = [c.Fixture.Long]),
            ("stale-original-result", (c, h, a) => c.Producer.ReturnType = c.Fixture.Long),
            ("stale-original-parameter", (c, h, a) => c.Producer.Parameters[0].Type = c.Fixture.Long),
            ("wrong-return-width", (c, h, a) => a.ReturnSize = 4),
            ("shared-return-buffer", (c, h, a) => a.UsesFullySharedReturnBuffer = true),
            ("wrong-call-annotation", (c, h, a) => h.Type = c.Fixture.Long),
            ("different-possible-target", (c, h, a) => h.Alternatives.Add(c.Producer)),
            ("wrong-parameter-abi", (c, h, a) =>
            {
                int i = a.Params.FindIndex(p => p.Role == ParamRole.Argument);
                a.Params[i] = a.Params[i] with { Type = c.Fixture.Long };
            }),
        })
        {
            Case c = Create(); HMethod body = c.Fixture.Build();
            HCall call = Program.Expressions(body).OfType<HCall>().Single(h => ReferenceEquals(h.Method, c.Producer));
            MethodAbi abi = c.Fixture.Analysis.Abi.For(c.Producer, [], c.Instantiation.MethodArguments);
            Program.Check(ClosedInterfaceProducerReturn.Matches(c.Fixture.Model, call, abi, c.Interface),
                name + ": capture a real valid producer first");
            mutate(c, call, abi);
            Program.Check(!ClosedInterfaceProducerReturn.Matches(c.Fixture.Model, call, abi, c.Interface),
                name + ": original metadata, HIR and ABI must still agree");
            negative++;
        }

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("wrong-native-width", c => c.Projection.Type = VT.I32),
            ("secondary-return-lane", c => c.Projection.Imm = CallResult.IntReturn2),
            ("duplicate-native-definition", c => c.Fixture.Header.Nodes.Add(c.Projection)),
            ("different-owner-block", c => c.Projection.Block = c.Fixture.Header),
            ("second-x0-projection", c =>
            {
                Node alias = c.Fixture.Insert(c.Fixture.Klass, Op.Proj, VT.I64, c.NativeCall);
                alias.Imm = CallResult.IntReturn;
            }),
            ("actual-phi-receiver", c => c.Projection.Op = Op.Phi),
        })
        {
            Case c = Create(); mutate(c);
            Program.Check(!ClosedInterfaceProducerReturn.UniqueProjection(c.Fixture.Function, c.Projection),
                name + ": no Phi, alias, different native lane or duplicate ownership is inferred");
            negative++;
        }
        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("captured-producer-flags", c => c.Producer.GenericParameters[0].Flags = GenericParam.ReferenceTypeConstraint),
            ("captured-producer-constraints", c => c.Producer.GenericParameters[0].Constraints = [c.Fixture.Object.Sig]),
            ("captured-producer-abi", c => c.Fixture.Analysis.Abi.For(c.Producer, [],
                c.Instantiation.MethodArguments).Params.Reverse()),
            ("captured-producer-address", c => c.Producer.Address = 0x7F00),
        })
        {
            Case c = Create(); Fixture f = c.Fixture; HirBuilder builder = Builder(f); builder.Build();
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                name + ": actual selected dispatch and source witness captured together");
            mutate(c); string snapshot = f.IrSnapshot();
            Program.Check(TypedInterfaceSearchCollapse.Fold(f.Function, builder.TypedInterfaceSearchCollapses,
                f.Analysis.Klass, f.Analysis.Helpers.KindAt) == 0 && f.IrSnapshot() == snapshot,
                name + ": source contract changes expire the attached dispatch proof without editing MIR");
            negative++;
        }
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "closed-producer-interface-return", pass = true, positive, negative,
            whole_emitted_body_runtime = runtime, checks = Program.Checks - before,
            nonnull_or_concrete_type_proof = false, phi_receiver_proof = false, actual_game_hits_claimed = 0
        }));
    }

    internal static Case Create(bool generic = true)
    {
        var f = new Fixture();
        f.Interface.Name = "IReturnedReceiver`1";
        var ownerVariable = new GenericParam { Index = 100, Name = "T", Position = 0, OwnerType = f.Interface };
        f.Interface.GenericParameters = [ownerVariable];
        TypeSig closed = f.Model.Sigs.GenericInst(f.Interface, [f.Payload.Sig]);
        f.Caller.Parameters[0].Type = closed;
        // Select a declared interface, without a concrete vtable fallback.
        f.Receiver.Flags &= ~TypeDef.Sealed; f.Receiver.InterfaceOffsets = []; f.Receiver.VTable = [];
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
        usages[0x6000] = new MetadataUsage(UsageKind.TypeInfo, f.Interface.Index) { Type = closed };

        var producer = new MethodDef { Index = f.Model.Methods.Length, DeclaringType = f.Host,
            Name = generic ? "Acquire" : "AcquireClosed", Flags = 6 | MethodDef.Static,
            Slot = MethodDef.InvalidSlot, ReturnType = closed };
        if (generic)
        {
            var variable = new GenericParam { Index = 101, Name = "T", Position = 0,
                IsMethodParameter = true, OwnerMethod = producer };
            producer.GenericParameters = [variable];
            producer.ReturnType = f.Model.Sigs.GenericInst(f.Interface, [f.Model.Sigs.GenericParam(variable)]);
        }
        producer.Parameters = [new ParamDef { Position = 0, Name = "candidate", Type = producer.ReturnType }];
        f.Model.Methods = [.. f.Model.Methods, producer]; f.Host.Methods = [.. f.Host.Methods, producer];
        var inst = new MethodInst { SpecIndex = 0, Method = producer,
            MethodArguments = generic ? [f.Payload.Sig] : [], Address = 0x7100 };
        if (generic)
        {
            f.Model.MethodInsts = [inst];
            f.Model.InstsByAddress[inst.Address] = [inst];
        }
        else
        {
            producer.Address = inst.Address;
            f.Model.MethodsByAddress[producer.Address] = [producer];
        }
        usages[0x6200] = generic ? new MetadataUsage(UsageKind.MethodRef, inst.SpecIndex)
            { Method = producer, MethodInst = inst } :
            new MetadataUsage(UsageKind.MethodDef, producer.Index) { Method = producer };
        Node descriptor = f.Insert(f.Klass, Op.SlotValue, VT.I64); descriptor.Imm = 0x6200;
        Node call = f.Insert(f.Klass, Op.Call, VT.None, f.ReceiverNode, descriptor);
        call.Aux = new CallInfo { Target = inst.Address,
            Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node result = f.Insert(f.Klass, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn; result.Addr = call.Addr;
        f.Klass.In[0] = result; f.Lookup.In[0] = result; f.Dispatch.In[1] = result;
        return new(f, closed, producer, inst, call, result);
    }

    private static void AddLaterPhiReader(Case c)
    {
        // The read occurs in an unvisited successor. It cannot overwrite the
        // source SSA node or authorize the merged value as another receiver.
        Fixture f = c.Fixture;
        var later = new Block { Id = 100, Start = 0x11000, End = 0x11020 };
        Node originalReturn = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node answer = originalReturn.In[0];
        originalReturn.Op = Op.Jump; originalReturn.In = [];
        f.Join.Succs.Add(later); later.Preds.Add(f.Join); f.Function.Blocks.Add(later);
        Node phi = f.Function.NewNode(Op.Phi, VT.I64, later, [c.Projection]); later.Phis.Add(phi);
        f.Add(later, Op.Return, VT.None, answer);
    }

    private static HirBuilder Builder(Fixture f) => new(f.Analysis, new LiftedMethod
    {
        Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []),
        Normalization = new NormalizeResult()
    });
}
