using System.Collections.Concurrent;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ClosedInterfaceCases
{
    internal static void Run()
    {
        int before = Program.Checks;
        Fixture direct = Create();
        Accepted(direct, "closed-owner-return-and-argument");

        Fixture inherited = Create();
        TypeDef derived = GenericType(inherited, "IDerived", isInterface: true);
        derived.Interfaces = [inherited.Model.Sigs.GenericInst(inherited.Interface,
            [inherited.Model.Sigs.GenericParam(derived.GenericParameters[0])])];
        inherited.Caller.Parameters[0].Type = inherited.Model.Sigs.GenericInst(derived, [inherited.Long]);
        Accepted(inherited, "inherited-owner-substitution");

        Fixture nongeneric = new(Result.Scalar);
        TypeDef genericReceiver = GenericType(nongeneric, "IGenericReceiver", isInterface: true);
        genericReceiver.Interfaces = [nongeneric.Interface.Sig];
        nongeneric.Caller.Parameters[0].Type = nongeneric.Model.Sigs.GenericInst(genericReceiver, [nongeneric.Long]);
        Accepted(nongeneric, "nongeneric-contract-on-closed-generic-receiver");

        Fixture captured = Create();
        FieldDef source = CaptureGenericField(captured);
        HMethod capturedBody = Accepted(captured, "owner-bound-field-snapshot");
        Program.Check(Program.Expressions(capturedBody).OfType<HField>().Count(f => ReferenceEquals(f.Field, source)) == 1,
            "the original generic field is read once before the retained miss effect");

        OwnerOriginNegatives();
        DescriptorContextNegatives();

        Fixture array = Create();
        CaptureArray(array);
        Accepted(array, "closed-generic-array-element-snapshot");

        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("open-owner", f => SetTarget(f, f.Model.Sigs.GenericInst(f.Interface,
                [f.Model.Sigs.GenericParam(f.Interface.GenericParameters[0])]))),
            ("wrong-closed-owner", f => f.Caller.Parameters[0].Type = f.Model.Sigs.GenericInst(f.Interface, [f.Payload.Sig])),
            ("default-interface-body", f => f.Invoke.Flags &= unchecked((ushort)~MethodDef.Abstract)),
            ("unbound-owner-row", f => f.Model.Types[f.Interface.Index] = f.Payload),
            ("wrong-owner-arity", f => SetTarget(f, f.Model.Sigs.GenericInst(f.Interface, [f.Long, f.Long]))),
            ("method-variable-is-not-owner-variable", f => f.Invoke.ReturnType = f.Model.Sigs.GenericParam(
                new GenericParam { Index = 10000, Position = 0, OwnerMethod = f.Invoke, IsMethodParameter = true })),
            ("foreign-same-position-variable", f =>
            {
                TypeDef foreign = GenericType(f, "Foreign", isInterface: false);
                f.Invoke.ReturnType = f.Model.Sigs.GenericParam(foreign.GenericParameters[0]);
            }),
            ("byref-parameter-remains-outside-contract", f => f.Invoke.Parameters[0].Type = f.Model.Sigs.ByRef(f.Long)),
            ("floating-return-retains-gap", f => f.Invoke.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.R8)),
        })
        {
            Fixture f = Create(); mutate(f);
            if (name is "open-owner" or "wrong-owner-arity" or "unbound-owner-row" or
                "method-variable-is-not-owner-variable" or "foreign-same-position-variable" or
                "byref-parameter-remains-outside-contract")
                Program.Check(Binding(f) == null, name + ": reject before HIR construction");
            else Rejected(f, name);
        }

        Fixture foreignField = Create();
        FieldDef wrong = CaptureGenericField(foreignField);
        TypeDef foreignOwner = GenericType(foreignField, "ForeignFieldOwner", false);
        wrong.Type = foreignField.Model.Sigs.GenericInst(foreignField.Interface,
            [foreignField.Model.Sigs.GenericParam(foreignOwner.GenericParameters[0])]);
        Program.Check(!ClosedInterfaceDispatchContract.InflateMember(foreignField.Model, wrong.DeclaringType,
            foreignField.Caller.Parameters[0].Type, wrong.Type, false, out _),
            "a foreign owner's !0 cannot be rebound by matching only its position");

        Fixture ambiguous = Create();
        TypeDef both = GenericType(ambiguous, "IBoth", true);
        both.Interfaces = [ambiguous.Model.Sigs.GenericInst(ambiguous.Interface, [ambiguous.Payload.Sig]),
            ambiguous.Model.Sigs.GenericInst(ambiguous.Interface, [ambiguous.Long])];
        ambiguous.Caller.Parameters[0].Type = ambiguous.Model.Sigs.GenericInst(both, [ambiguous.Long]);
        Program.Check(Binding(ambiguous) == null,
            "two different instantiations of the same interface do not permit BuildCall's first-parent inference");

        Fixture variance = Create();
        variance.Interface.GenericParameters[0].Flags = GenericParam.Covariant;
        variance.Caller.Parameters[0].Type = variance.Model.Sigs.GenericInst(variance.Interface, [variance.Payload.Sig]);
        Program.Check(Binding(variance) == null, "variance is not exact target identity");

        Fixture ownerCycle = Create();
        ownerCycle.Interface.Interfaces = [ownerCycle.Model.Sigs.GenericInst(ownerCycle.Interface,
            [ownerCycle.Model.Sigs.GenericParam(ownerCycle.Interface.GenericParameters[0])])];
        Program.Check(Binding(ownerCycle) == null, "generic parent cycle is bounded and refused");

        foreach (string pass in new[] { "floating", "integer", "stack" })
        {
            var c = Physical();
            Program.Check(c.Builder.TypedInterfaceFloatingSnapshots.Count == 1 &&
                c.Builder.TypedInterfaceIntegerSnapshots.Count == 1 && c.Builder.TypedInterfaceStackSnapshots.Count == 1,
                pass + ": witnesses originate from an actual successful closed invocation; " +
                $"floating={c.Builder.TypedInterfaceFloatingSnapshots.Count}, integer={c.Builder.TypedInterfaceIntegerSnapshots.Count}, " +
                $"stack={c.Builder.TypedInterfaceStackSnapshots.Count}; " + string.Join("; ", c.Body.Problems));
            int removed = Trim(c, pass);
            Program.Check(removed > 0, pass + ": matching closed ABI can prune only synthetic unused captures");
            Program.Check(Program.Expressions(c.Body).OfType<HCall>().Count(x => ReferenceEquals(x.Method, c.Fixture.Invoke)) == 1 &&
                c.Body.UnidentifiedNativeCalls.Any(x => x.TargetAddress == Fixture.Helper),
                pass + ": invocation and original miss effect remain");
        }
        foreach (string pass in new[] { "floating", "integer", "stack" })
        {
            var c = Physical();
            GenericInstSig target = (GenericInstSig)Target(c.Fixture);
            string staleKey = target.Key;
            target.Arguments[0] = c.Fixture.Payload.Sig;
            Program.Check(target.Key == staleKey && Trim(c, pass) == 0,
                pass + ": changing an interned argument in place cannot reuse its old key as proof");
        }
        var wrongAbi = Physical();
        wrongAbi.Builder.ChosenCalls[wrongAbi.Fixture.Dispatch].Abi.Params[0] =
            new(ParamRole.This, -1, wrongAbi.Fixture.Interface.Sig, PassKind.Integer, 0, false, 8);
        Program.Check(Trim(wrongAbi, "floating") == 0, "an open This ABI cannot consume a closed snapshot witness");
        Console.WriteLine($"CLOSED_INTERFACE_SOURCE_CASES checks={Program.Checks - before}; invocation_only; native_effects_retained; actual_game_hits_not_claimed");
    }

    private static GenericParam Parameter(TypeDef type) => new()
        { Index = 1000 + type.Index, Position = 0, Name = "T", OwnerType = type };

    private static TypeDef GenericType(Fixture f, string name, bool isInterface)
    {
        var t = new TypeDef { Index = f.Model.Types.Length, Assembly = f.Host.Assembly, Namespace = "Fixture", Name = name + "`1",
            Flags = 1 | (isInterface ? TypeDef.Interface | TypeDef.Abstract : TypeDef.Sealed), BaseType = isInterface ? null : f.Object.Sig };
        t.GenericParameters = [Parameter(t)]; t.Sig = f.Model.Sigs.TypeDef(t);
        f.Model.Types = [.. f.Model.Types, t]; t.Assembly.Types.Add(t);
        return t;
    }

    private static Fixture Create()
    {
        var f = new Fixture(Result.Scalar);
        f.Interface.GenericParameters = [Parameter(f.Interface)];
        TypeSig parameter = f.Model.Sigs.GenericParam(f.Interface.GenericParameters[0]);
        f.Invoke.ReturnType = parameter; f.Invoke.Parameters[0].Type = parameter;
        SetTarget(f, f.Model.Sigs.GenericInst(f.Interface, [f.Long]));
        f.Caller.Parameters[0].Type = Target(f);
        return f;
    }

    private static ConcurrentDictionary<ulong, MetadataUsage?> Usages(Fixture f) =>
        (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
    private static TypeSig Target(Fixture f) => Usages(f)[0x6000]!.Type!;
    private static void SetTarget(Fixture f, TypeSig target) =>
        Usages(f)[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 2) { Type = target };
    private static ClosedInterfaceDispatchContract? Binding(Fixture f) =>
        ClosedInterfaceDispatchContract.Select(f.Model, Target(f), f.Caller.Parameters[0].Type, f.Invoke.Slot);

    private static HirBuilder NewBuilder(Fixture f) => new(f.Analysis, new LiftedMethod
        { Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });

    private static void OwnerOriginNegatives()
    {
        Fixture f = Create(); FieldDef source = CaptureGenericField(f);
        TypeSig owner = f.Caller.Parameters[0].Type, target = Target(f);
        HirBuilder builder = NewBuilder(f);
        var gate = typeof(HirBuilder).GetMethod("ExactDispatchFieldType", Fixture.Private)!;
        TypeSig? Probe(HExpr instance, TypeSig declaredOwner) => (TypeSig?)gate.Invoke(builder,
            [new HField { Object = instance, DeclaringType = declaredOwner, Field = source, Type = target }, 0, null]);
        Program.Check(Probe(new HArg(0) { Type = owner }, owner)?.Key == target.Key,
            "owner source gate is anchored to the actual method parameter declaration");

        var invented = new HVar { Type = owner };
        Program.Check(Probe(new HLocal(invented) { Type = owner }, owner) == null,
            "matching HLocal/HVar.Type annotations without an original owner definition are insufficient");
        TypeSig other = f.Model.Sigs.GenericInst(source.DeclaringType, [f.Payload.Sig]);
        invented.Type = other;
        Program.Check(Probe(new HLocal(invented) { Type = other }, other) == null,
            "changing both local and variable annotations does not create a new constructed owner");
        Program.Check(Probe(new HArg(0) { Type = other }, other) == null,
            "the original parameter's closed arguments cannot be replaced by an expression annotation");
    }

    private static void DescriptorContextNegatives()
    {
        Fixture f = Create(); HirBuilder builder = NewBuilder(f);
        ClosedInterfaceDispatchContract binding = Binding(f)!;
        var meanings = (Dictionary<Node, Sem>)typeof(HirBuilder).GetField("_sem", Fixture.Private)!.GetValue(builder)!;
        var gate = typeof(HirBuilder).GetMethod("ExactRetainedInterfaceContext", Fixture.Private)!;
        bool Probe(Sem descriptor)
        {
            meanings[f.Descriptor] = descriptor;
            return (bool)gate.Invoke(builder, [binding, f.Descriptor])!;
        }
        Program.Check(Probe(new SMethod(f.Invoke, new MethodInst
            { Method = f.Invoke, ClassArguments = [f.Long] })), "same original closed descriptor context remains admissible");
        Program.Check(!Probe(new SMethod(f.Invoke, new MethodInst
            { Method = f.Invoke, ClassArguments = [f.Payload.Sig] })),
            "BuildCall must not overwrite the bound owner with another closed MethodInfo instantiation");
        Program.Check(!Probe(new SMethod(f.Invoke, new MethodInst
            { Method = f.Invoke, ClassArguments = [f.Long], MethodArguments = [f.Long] })),
            "extra descriptor method arguments cannot change a nongeneric interface slot");
        Program.Check(!Probe(new SConstrained(Target(f))),
            "a constrained descriptor cannot silently reroute the retained closed-interface contract");
    }

    private static FieldDef CaptureGenericField(Fixture f)
    {
        TypeDef holder = GenericType(f, "Holder", false);
        TypeSig fieldType = f.Model.Sigs.GenericInst(f.Interface, [f.Model.Sigs.GenericParam(holder.GenericParameters[0])]);
        var field = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = holder,
            Name = "source", Type = fieldType, Offset = 16, Attrs = 6 };
        holder.Fields = [field]; f.Model.Fields = [.. f.Model.Fields, field];
        f.Caller.Parameters[0].Type = f.Model.Sigs.GenericInst(holder, [f.Long]);
        Node offset = f.Insert(f.Klass, Op.Const, VT.I64); offset.Imm = 16;
        Node address = f.Insert(f.Klass, Op.Add, VT.I64, f.ReceiverNode, offset);
        Node load = f.Insert(f.Klass, Op.Load, VT.I64, address);
        f.Klass.In[0] = load; f.Lookup.In[0] = load; f.Dispatch.In[1] = load;
        return field;
    }

    private static void CaptureArray(Fixture f)
    {
        f.Caller.Parameters[0].Type = f.Model.Sigs.SzArray(Target(f));
        Node offset = f.Insert(f.Klass, Op.Const, VT.I64); offset.Imm = 32;
        Node address = f.Insert(f.Klass, Op.Add, VT.I64, f.ReceiverNode, offset);
        Node load = f.Insert(f.Klass, Op.Load, VT.I64, address);
        f.Klass.In[0] = load; f.Lookup.In[0] = load; f.Dispatch.In[1] = load;
    }

    private static HMethod Accepted(Fixture f, string name)
    {
        string snapshot = f.IrSnapshot(); HMethod body = f.Build();
        HCall[] calls = Program.Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Program.Check(calls.Length == 1 && calls[0].Virtual &&
            calls[0].Type?.Key == f.Long.Key && calls[0].Arguments[0].Type?.Key == f.Long.Key,
            name + ": the return and argument use the same exact instantiated owner");
        Program.Check(Target(f) is not GenericInstSig || calls[0].DeclaringType?.Key == Target(f).Key,
            name + ": emitted method reference carries the searched generic owner");
        Program.Check(snapshot == f.IrSnapshot() && body.UnidentifiedNativeCalls.Count(x => x.TargetAddress == Fixture.Helper) == 1 &&
            Program.Expressions(body).OfType<HOpaque>().Count(x => x.Text == "native_0x1F4D06C") == 1 &&
            !Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
            name + ": source search and miss effects remain while only invocation is typed");
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1,
            name + ": original argument producer remains once");
        return body;
    }

    private static void Rejected(Fixture f, string name)
    {
        HMethod body = f.Build();
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
            Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
            name + ": opaque invocation remains");
    }

    private sealed record Context(Fixture Fixture, HirBuilder Builder, HMethod Body);
    private static Context Physical()
    {
        Fixture f = Create(); Node[] old = f.Dispatch.In;
        Node[] floating = Enumerable.Range(0, 16).Select(_ => f.Insert(f.Dispatch, Op.Undef, VT.I32)).ToArray();
        f.Dispatch.In = [old[0], old[1], old[2], old[3], old[4], old[5], old[5], old[5], old[5], old[5], .. floating];
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        slots.AddRange(Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        f.Dispatch.Aux = new CallInfo { Indirect = true, Slots = slots };
        int register = f.Function.Regs.StackPointer;
        Node sp = f.Function.NewNode(Op.Param, VT.I64, null); sp.Imm = register; f.Function.Params[register] = sp;
        // OriginalSnapshot requires the A64 capture's consecutive stack prefix to begin at slot zero.
        Node offset = f.Insert(f.Dispatch, Op.Const, VT.I64); offset.Imm = 0;
        Node address = f.Insert(f.Dispatch, Op.Add, VT.I64, sp, offset);
        Node load = f.Insert(f.Dispatch, Op.Load, VT.I64, address);
        offset.Addr = address.Addr = load.Addr = f.Dispatch.Addr;
        f.Dispatch.In = [.. f.Dispatch.In, load]; slots.Add(new(ArgSlotKind.Stack, 0));
        ((CallInfo)f.Dispatch.Aux).SpeculativeStackInputs = new() { [load] = (0, address) };
        var builder = new HirBuilder(f.Analysis, new LiftedMethod
            { Method = f.Caller, Function = f.Function, Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() });
        return new(f, builder, builder.Build());
    }

    private static int Trim(Context c, string pass) => pass switch
    {
        "floating" => TypedInterfaceFloatingSnapshot.Trim(c.Fixture.Function, c.Builder.TypedInterfaceFloatingSnapshots),
        "integer" => TypedInterfaceIntegerSnapshot.Trim(c.Fixture.Function, c.Builder.TypedInterfaceIntegerSnapshots),
        _ => TypedInterfaceStackSnapshot.Trim(c.Fixture.Function, c.Builder.TypedInterfaceStackSnapshots)
    };
}
