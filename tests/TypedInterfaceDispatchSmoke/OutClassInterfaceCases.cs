using System.Collections.Concurrent;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Prepared source only. These cases have not been run for mj0 v12.
internal static class OutClassInterfaceCases
{
    private sealed record Case(Fixture Fixture, Node Address, Node Initial, Node Read,
        Node Displacement, TypeSig Pointee, TypeSig Target);

    internal static void Run()
    {
        int before = Program.Checks;
        Accepted(Create(closedOwner: false), "direct-named-class-out");
        Accepted(Create(), "owner-TValue-inflates-to-canonical-class");
        Case success = Create(); SplitResult(success, readFalseBranch: false);
        Accepted(success, "native-shaped-bool-success-only-read");
        Case both = Create(); SplitResult(both, readFalseBranch: true);
        Accepted(both, "both-result-branches-read-the-same-initialized-word");

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("ref-not-out", c => c.Fixture.Invoke.Parameters[1].Attrs = 0),
            ("in-not-out", c => c.Fixture.Invoke.Parameters[1].Attrs = ParamDef.In),
            ("in-and-out", c => c.Fixture.Invoke.Parameters[1].Attrs = ParamDef.In | ParamDef.Out),
            ("extra-parameter-flags", c => c.Fixture.Invoke.Parameters[1].Attrs = ParamDef.Out | ParamDef.Optional),
            ("primitive-object-pointee", c => SetPointee(c, c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.Object))),
            ("integer-pointee", c => SetPointee(c, c.Fixture.Long)),
            ("aggregate-pointee", c => SetPointee(c, c.Fixture.Pair.Sig)),
            ("array-pointee", c => SetPointee(c, c.Fixture.Model.Sigs.SzArray(c.Pointee))),
            ("interface-pointee", c => c.Fixture.Payload.Flags |= TypeDef.Interface | TypeDef.Abstract),
            ("enum-pointee", c => c.Fixture.Payload.IsEnum = true),
            ("byref-like-pointee", c => c.Fixture.Payload.IsByRefLike = true),
            ("imported-class", c => c.Fixture.Payload.Flags |= 0x1000),
            ("winrt-class", c => c.Fixture.Payload.Flags |= 0x4000),
            ("unbound-class-row", c => c.Fixture.Model.Types[c.Fixture.Payload.Index] = c.Fixture.Receiver),
            ("noncanonical-class-signature", c => c.Fixture.Payload.Sig = c.Fixture.Receiver.Sig),
            ("open-pointee", c => SetPointee(c, c.Fixture.Model.Sigs.GenericParam(c.Fixture.Interface.GenericParameters[1]))),
            ("constructed-generic-pointee", c => SetPointee(c, c.Target)),
            ("foreign-owner-TValue", c => c.Fixture.Invoke.Parameters[1].Type = c.Fixture.Model.Sigs.ByRef(
                c.Fixture.Model.Sigs.GenericParam(new GenericParam
                    { Index = 7000, Position = 1, Name = "TValue", OwnerType = c.Fixture.Host }))),
            ("method-variable", c => c.Fixture.Invoke.Parameters[1].Type = c.Fixture.Model.Sigs.ByRef(
                c.Fixture.Model.Sigs.GenericParam(new GenericParam
                    { Index = 7001, Position = 0, Name = "T", OwnerMethod = c.Fixture.Invoke, IsMethodParameter = true }))),
            ("pointer-not-byref", c => c.Fixture.Invoke.Parameters[1].Type = c.Fixture.Model.Sigs.Pointer(c.Pointee)),
            ("byref-return", c => c.Fixture.Invoke.ReturnType = c.Fixture.Model.Sigs.ByRef(c.Pointee)),
            ("wrong-owner-arity", c => SetTarget(c.Fixture, c.Fixture.Model.Sigs.GenericInst(
                c.Fixture.Interface, [c.Pointee]))),
        })
        {
            Case c = Create(); mutate(c);
            if (name is "ref-not-out" or "in-not-out" or "primitive-object-pointee" or
                "integer-pointee" or "aggregate-pointee" or "array-pointee" or
                "interface-pointee" or "constructed-generic-pointee")
            {
                Program.Check(Binding(c.Fixture) != null, name + ": closed signature is independently valid");
                HMethod body = c.Fixture.Build();
                Program.Check(!Program.Expressions(body).OfType<HCall>().Any(call =>
                    ReferenceEquals(call.Method, c.Fixture.Invoke)),
                    name + ": signature closure does not turn a local frame address into an incoming byref");
            }
            else Program.Check(Binding(c.Fixture) == null, name + ": preserve the declared-contract gap");
        }

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("missing-zero-write", c => c.Initial.Dead = true),
            ("nonzero-initialization", c => c.Initial.In[1].Imm = 1),
            ("four-byte-read", c => c.Read.Type = VT.I32),
            ("misaligned-reference-slot", c => c.Displacement.Imm = -71),
            ("incoming-stack-storage", c => c.Displacement.Imm = 8),
            ("second-store-after-call", c =>
                c.Fixture.Insert(c.Read, Op.Store, VT.None, c.Address, c.Initial.In[1])),
            ("address-stored-as-data", c =>
                c.Fixture.Insert(c.Initial, Op.Store, VT.None, c.Address, c.Address)),
            ("other-frame-address-passed-to-another-call", c =>
            {
                Fixture f = c.Fixture;
                Node delta = f.Insert(c.Initial, Op.Const, VT.I64); delta.Imm = -32;
                Node other = f.Insert(c.Initial, Op.Add, VT.I64,
                    f.Function.Params[f.Function.Regs.StackPointer], delta);
                Node escape = f.Insert(c.Initial, Op.Call, VT.None, other);
                escape.Aux = new CallInfo { Target = 0xBAD0, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("zero-write-only-on-fast-search-path", c =>
            {
                Fixture f = c.Fixture; f.Start.Nodes.Remove(c.Initial);
                c.Initial.Block = f.Fast;
                f.Fast.Nodes.Insert(0, c.Initial);
            }),
        })
        {
            Case c = Create(); mutate(c); string original = c.Fixture.IrSnapshot();
            Program.Check(!Proves(c), name + ": preserve private-frame boundary");
            Program.Check(original == c.Fixture.IrSnapshot(), name + ": proof has no native mutation");
        }

        Case stale = Create();
        ClosedInterfaceDispatchContract witness = Binding(stale.Fixture) ??
            throw new InvalidOperationException("out-class fixture must bind its original declaration before mutation");
        Program.Check(witness.Unchanged(), "original closed out-class contract is stable");
        stale.Fixture.Payload.IsValueType = true;
        Program.Check(!witness.Unchanged(), "class-to-value-type mutation invalidates the original contract");

        Case changedOut = Create();
        witness = Binding(changedOut.Fixture) ??
            throw new InvalidOperationException("out-class flag fixture must bind before its Out flags change");
        changedOut.Fixture.Invoke.Parameters[1].Attrs = ParamDef.Out | ParamDef.Optional;
        Program.Check(!witness.Unchanged(), "changing exact original Out flags invalidates the class extension");

        Console.WriteLine($"OUT_CLASS_INTERFACE_SOURCE_CASES checks={Program.Checks - before}; " +
            "private_word_and_effects_retained; actual_game_hits_not_claimed");
    }

    private static Case Create(bool closedOwner = true)
    {
        var f = new Fixture(Result.Scalar, slot: 1);
        f.Payload.Flags &= ~TypeDef.Sealed; // Original VehicleData is a non-sealed named class.
        TypeSig key = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig held = f.Payload.Sig;
        TypeSig target = f.Interface.Sig;
        f.Caller.Parameters[1].Type = key;
        f.Caller.ReturnType = held;
        f.Stage.Parameters[0].Type = key; f.Stage.ReturnType = key;
        f.Invoke.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        f.Implementation.ReturnType = f.Invoke.ReturnType;
        f.Invoke.Parameters[0].Type = key;
        f.Invoke.Parameters[1].Type = f.Model.Sigs.ByRef(held);
        f.Invoke.Parameters[1].Attrs = ParamDef.Out;
        if (closedOwner)
        {
            f.Interface.GenericParameters =
            [
                new() { Index = 5000, Position = 0, Name = "TKey", OwnerType = f.Interface },
                new() { Index = 5001, Position = 1, Name = "TValue", OwnerType = f.Interface }
            ];
            f.Invoke.Parameters[0].Type = f.Model.Sigs.GenericParam(f.Interface.GenericParameters[0]);
            f.Invoke.Parameters[1].Type = f.Model.Sigs.ByRef(f.Model.Sigs.GenericParam(f.Interface.GenericParameters[1]));
            target = f.Model.Sigs.GenericInst(f.Interface, [key, held]);
        }
        SetTarget(f, target);
        var stack = new Node { Id = f.Function.NextId++, Op = Op.Param, Type = VT.I64,
            Imm = f.Function.Regs.StackPointer };
        f.Function.Params[f.Function.Regs.StackPointer] = stack;
        Node first = f.Start.Nodes[0];
        Node displacement = f.Insert(first, Op.Const, VT.I64); displacement.Imm = -72;
        Node address = f.Insert(first, Op.Add, VT.I64, stack, displacement);
        Node zero = f.Insert(first, Op.Const, VT.I64);
        Node initial = f.Insert(first, Op.Store, VT.None, address, zero);
        f.Dispatch.In[3] = address;
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node read = f.Insert(ret, Op.Load, VT.I64, address); ret.In = [read];
        return new(f, address, initial, read, displacement, held, target);
    }

    private static void SplitResult(Case c, bool readFalseBranch)
    {
        Fixture f = c.Fixture;
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        f.Join.Nodes.Remove(ret); f.Join.Nodes.Remove(c.Read);
        Node zero = f.Constant(f.Join, 0);
        Node condition = f.Add(f.Join, Op.CmpNe, VT.I1, f.First, zero);
        f.Add(f.Join, Op.Branch, VT.None, condition);
        var success = new Block { Id = 6, Start = 0x10400, End = 0x10480 };
        var failure = new Block { Id = 7, Start = 0x10480, End = 0x10500 };
        f.Function.Blocks.Add(success); f.Function.Blocks.Add(failure); f.Function.End = 0x10500;
        f.Join.Succs.Add(success); success.Preds.Add(f.Join);
        f.Join.Succs.Add(failure); failure.Preds.Add(f.Join);
        c.Read.Block = success; c.Read.Addr = success.Start; success.Nodes.Add(c.Read);
        ret.Block = success; ret.Addr = success.Start + 4; success.Nodes.Add(ret);
        Node answer = readFalseBranch ? f.Add(failure, Op.Load, VT.I64, c.Address) : f.Constant(failure, 0);
        f.Add(failure, Op.Return, VT.None, answer);
    }

    private static ConcurrentDictionary<ulong, MetadataUsage?> Usages(Fixture f) =>
        (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Fixture.Private)!.GetValue(f.Model)!;
    private static void SetTarget(Fixture f, TypeSig type)
    {
        Usages(f)[0x6000] = new MetadataUsage(UsageKind.TypeInfo, f.Interface.Index) { Type = type };
        f.Caller.Parameters[0].Type = type;
    }
    private static void SetPointee(Case c, TypeSig held) => SetTarget(c.Fixture,
        c.Fixture.Model.Sigs.GenericInst(c.Fixture.Interface,
            [c.Fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4), held]));
    private static ClosedInterfaceDispatchContract? Binding(Fixture f) =>
        ClosedInterfaceDispatchContract.Select(f.Model, Usages(f)[0x6000]!.Type!, f.Caller.Parameters[0].Type, 1);
    private static bool Proves(Case c) => LocalOutReferenceSlotProof.Proves(c.Fixture.Function,
        new Cfg(c.Fixture.Function), c.Fixture.Dispatch, c.Address, out int offset) && offset == -72;

    private static void Accepted(Case c, string label)
    {
        Fixture f = c.Fixture; string original = f.IrSnapshot();
        ClosedInterfaceDispatchContract? binding = Binding(f);
        Program.Check(binding != null && binding.ParameterTypes[1] is ByRefSig reference &&
            ReferenceEquals(reference.ElementType, c.Pointee), label + ": original owner substitution keeps the canonical class");
        Program.Check(Proves(c), label + ": complete existing private-word storage proof");
        var lifted = new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() };
        var first = new HirBuilder(f.Analysis, lifted); first.Build();
        Program.Check(first.FrameTypesRefined && first.RefinedFrameTypes.TryGetValue(-72, out TypeSig? held) &&
            ReferenceEquals(held, c.Pointee), label + ": normal LocationOf requests the exact class local");
        var builder = new HirBuilder(f.Analysis, lifted, first.PhiTypes, first.RefinedFrameTypes, first.DispatchPhis);
        HMethod body = builder.Build();
        Program.Check(!builder.FrameTypesRefined && builder.FrameConflicts.Count == 0,
            label + ": normal frame refinement settles");
        HCall invocation = Program.Expressions(body).OfType<HCall>().Single(call => ReferenceEquals(call.Method, f.Invoke));
        Program.Check(invocation.Virtual && invocation.Arguments.Length == 2 &&
            invocation.Arguments[1] is HAddressOf { Target: HLocal }, label + ": one exact out local is passed");
        HLocal output = (HLocal)((HAddressOf)invocation.Arguments[1]).Target;
        Program.Check(ReferenceEquals(output.Type, c.Pointee), label + ": no integer/object substitute for the named class");
        Program.Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(s =>
            s.Address == c.Initial.Addr && s.Target is HLocal local &&
            ReferenceEquals(local.Variable, output.Variable) && s.Value is HConst { Value: null }),
            label + ": original zero initialization is retained");
        Program.Check(body.Blocks.SelectMany(b => b.Statements).OfType<HReturn>().Any(s =>
            s.Value is HLocal local && ReferenceEquals(local.Variable, output.Variable)),
            label + ": original postcall loads read the same local");
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(call => ReferenceEquals(call.Method, f.Stage)) == 1,
            label + ": key producer is evaluated once");
        Program.Check(body.UnidentifiedNativeCalls.Any(call => call.TargetAddress == Fixture.Helper) &&
            Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "native_0x1F4D06C"),
            label + ": search miss helper remains effectful and visible");
        Program.Check(builder.TypedInterfaceFloatingSnapshots.Count == 0 &&
            builder.TypedInterfaceIntegerSnapshots.Count == 0 && builder.TypedInterfaceStackSnapshots.Count == 0,
            label + ": this compact fixture contains no complete physical snapshot");
        Program.Check(original == f.IrSnapshot(), label + ": native nodes and branches are unchanged");
    }
}
