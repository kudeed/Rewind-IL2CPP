using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// Prepared source only. No case in this file has been executed for mj0 v11.
internal static class OutStringInterfaceCases
{
    private sealed record Case(Fixture Fixture, Node Address, Node Initial, Node Read, Node Displacement);

    internal static void Run()
    {
        int before = Program.Checks;
        Case direct = Create();
        Program.Check(Proves(direct), "original-shaped private zeroed frame word");
        Accepted(direct);
        Case factory = Create();
        CaptureReceiver(factory.Fixture);
        Accepted(factory);

        foreach (var (name, mutate) in new (string, Action<Case>)[]
        {
            ("no-original-initialization", c => c.Initial.Dead = true),
            ("nonzero-initialization", c => c.Initial.In[1].Imm = 1),
            ("narrow-initialization", c => c.Initial.In[1].Type = VT.I32),
            ("narrow-postcall-read", c => c.Read.Type = VT.I32),
            ("misaligned-local", c => c.Displacement.Imm = -39),
            ("incoming-stack-argument", c => c.Displacement.Imm = 8),
            ("overflowing-frame-offset", c => c.Displacement.Imm = (long)int.MinValue - 1),
            ("another-call-can-reach-frame", c =>
            {
                Node escape = c.Fixture.Insert(c.Initial, Op.Call, VT.None, c.Address);
                escape.Aux = new CallInfo { Target = 0xBAD0, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("another-frame-address-escaped", c =>
            {
                Node displacement = c.Fixture.Insert(c.Initial, Op.Const, VT.I64); displacement.Imm = -16;
                Node other = c.Fixture.Insert(c.Initial, Op.Add, VT.I64,
                    c.Fixture.Function.Params[c.Fixture.Function.Regs.StackPointer], displacement);
                Node escape = c.Fixture.Insert(c.Initial, Op.Call, VT.None, other);
                escape.Aux = new CallInfo { Target = 0xBAD0, Slots = [new(ArgSlotKind.IntReg, 0)] };
            }),
            ("address-saved-as-data", c =>
                c.Fixture.Insert(c.Initial, Op.Store, VT.None, c.Address, c.Address)),
            ("second-write-to-output-word", c =>
                c.Fixture.Insert(c.Read, Op.Store, VT.None, c.Address, c.Initial.In[1])),
            ("overlapping-neighbor-write", c =>
            {
                Node four = c.Fixture.Insert(c.Initial, Op.Const, VT.I64); four.Imm = 4;
                Node overlap = c.Fixture.Insert(c.Initial, Op.Add, VT.I64, c.Address, four);
                c.Fixture.Insert(c.Initial, Op.Store, VT.None, overlap, c.Initial.In[1]);
            }),
            ("read-before-interface-call", c =>
            {
                c.Fixture.Join.Nodes.Remove(c.Read);
                c.Fixture.Join.Nodes.Insert(c.Fixture.Join.Nodes.IndexOf(c.Fixture.Dispatch), c.Read);
            }),
            ("address-used-by-phi", c =>
            {
                Node phi = c.Fixture.Function.NewNode(Op.Phi, VT.I64, c.Fixture.Join, [c.Address, c.Address]);
                c.Fixture.Join.Phis.Add(phi);
            }),
            ("second-physical-address-use", c =>
            {
                c.Fixture.Dispatch.In = c.Fixture.Dispatch.In.Append(c.Address).ToArray();
                ((CallInfo)c.Fixture.Dispatch.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 7));
            })
        })
        {
            Case c = Create(); mutate(c); string original = c.Fixture.IrSnapshot();
            Program.Check(!Proves(c), name + ": retain the native gap");
            Program.Check(original == c.Fixture.IrSnapshot(), name + ": proof has no MIR mutation");
        }

        foreach (var (name, mutate) in new (string, Action<Fixture>)[]
        {
            ("ref-string-is-not-out", f => f.Invoke.Parameters[1].Attrs = 0),
            ("in-and-out-is-not-out", f => f.Invoke.Parameters[1].Attrs = ParamDef.In | ParamDef.Out),
            ("out-object-not-admitted", f => f.Invoke.Parameters[1].Type =
                f.Model.Sigs.ByRef(f.Model.Sigs.Primitive(Il2CppTypeEnum.Object))),
            ("out-integer-not-admitted", f => f.Invoke.Parameters[1].Type = f.Model.Sigs.ByRef(f.Long)),
            ("out-struct-not-admitted", f => f.Invoke.Parameters[1].Type = f.Model.Sigs.ByRef(f.Pair.Sig)),
            ("pointer-not-admitted", f => f.Invoke.Parameters[1].Type =
                f.Model.Sigs.Pointer(f.Model.Sigs.Primitive(Il2CppTypeEnum.String))),
            ("byref-result-not-admitted", f => f.Invoke.ReturnType = f.Invoke.Parameters[1].Type)
        })
        {
            Fixture f = Create().Fixture; mutate(f);
            if (name is "ref-string-is-not-out" or "out-object-not-admitted" or
                "out-integer-not-admitted" or "out-struct-not-admitted")
            {
                Program.Check(Binding(f) != null, name + ": closed signature alone is not a storage proof");
                HMethod body = f.Build();
                Program.Check(!Program.Expressions(body).OfType<HCall>().Any(call => ReferenceEquals(call.Method, f.Invoke)),
                    name + ": original local-frame rule remains narrower than incoming byref forwarding");
            }
            else Program.Check(Binding(f) == null, name + ": declared metadata contract rejects");
        }
        Fixture changed = Create().Fixture;
        ClosedInterfaceDispatchContract bound = Binding(changed) ??
            throw new InvalidOperationException("out-string fixture must bind its original declaration before mutation");
        Program.Check(bound.Unchanged(), "out flag bound with original declaration");
        changed.Invoke.Parameters[1].Attrs = 0;
        Program.Check(!bound.Unchanged(), "changing out to ref invalidates the captured contract");

        Console.WriteLine($"OUT_STRING_INTERFACE_SOURCE_CASES_PASS checks={Program.Checks - before}; " +
            "native_search_and_local_effects_retained; actual_game_hits_not_claimed");
    }

    private static ClosedInterfaceDispatchContract? Binding(Fixture f) =>
        ClosedInterfaceDispatchContract.Select(f.Model, f.Interface.Sig, f.Interface.Sig, 0);

    private static bool Proves(Case c) => LocalOutReferenceSlotProof.Proves(c.Fixture.Function,
        new Cfg(c.Fixture.Function), c.Fixture.Dispatch, c.Address, out int at) && at == -40;

    private static Case Create()
    {
        var f = new Fixture(Result.Scalar);
        TypeSig text = f.Model.Sigs.Primitive(Il2CppTypeEnum.String);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Caller.Parameters[1].Type = text;
        f.Caller.ReturnType = text;
        f.Stage.Parameters[0].Type = text; f.Stage.ReturnType = text;
        f.Invoke.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        f.Implementation.ReturnType = f.Invoke.ReturnType;
        f.Invoke.Parameters[0].Type = text;
        f.Invoke.Parameters[1].Type = f.Model.Sigs.ByRef(text);
        f.Invoke.Parameters[1].Attrs = ParamDef.Out;
        var sp = new Node { Id = f.Function.NextId++, Op = Op.Param, Type = VT.I64,
            Imm = f.Function.Regs.StackPointer };
        f.Function.Params[f.Function.Regs.StackPointer] = sp;
        Node first = f.Start.Nodes[0];
        Node displacement = f.Insert(first, Op.Const, VT.I64); displacement.Imm = -40;
        Node address = f.Insert(first, Op.Add, VT.I64, sp, displacement);
        Node zero = f.Insert(first, Op.Const, VT.I64);
        Node initial = f.Insert(first, Op.Store, VT.None, address, zero);
        f.Dispatch.In[3] = address;
        Node ret = f.Join.Nodes.Single(n => n.Op == Op.Return);
        Node read = f.Insert(ret, Op.Load, VT.I64, address); ret.In = [read];
        return new(f, address, initial, read, displacement);
    }

    private static void CaptureReceiver(Fixture f)
    {
        var producer = new MethodDef { Index = f.Model.Methods.Length, Name = "GetInterface", DeclaringType = f.Host,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, Address = 0x7100,
            ReturnType = f.Interface.Sig, Parameters =
                [new ParamDef { Position = 0, Name = "source", Type = f.Interface.Sig }] };
        f.Model.Methods = f.Model.Methods.Append(producer).ToArray();
        f.Host.Methods = f.Host.Methods.Append(producer).ToArray();
        f.Model.MethodsByAddress[producer.Address] = [producer];
        Node call = f.Insert(f.Klass, Op.Call, VT.None, f.ReceiverNode);
        call.Aux = new CallInfo { Target = producer.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node returned = f.Insert(f.Klass, Op.Proj, VT.I64, call);
        returned.Imm = CallResult.IntReturn; returned.Addr = call.Addr;
        f.Klass.In[0] = returned; f.Lookup.In[0] = returned; f.Dispatch.In[1] = returned;
    }

    private static void Accepted(Case c)
    {
        Fixture f = c.Fixture; string original = f.IrSnapshot();
        var lifted = new LiftedMethod { Method = f.Caller, Function = f.Function,
            Abi = f.Analysis.Abi.For(f.Caller, [], []), Normalization = new NormalizeResult() };
        var first = new HirBuilder(f.Analysis, lifted); first.Build();
        Program.Check(first.FrameTypesRefined && first.RefinedFrameTypes.TryGetValue(-40, out TypeSig? held) &&
            held.Key == f.Invoke.Parameters[0].Type.Key, "normal LocationOf learns the exact reference word");
        var builder = new HirBuilder(f.Analysis, lifted, first.PhiTypes, first.RefinedFrameTypes, first.DispatchPhis);
        HMethod body = builder.Build();
        Program.Check(!builder.FrameTypesRefined && builder.FrameConflicts.Count == 0,
            "normal frame refinement settles without overlapping storage");
        HCall call = Program.Expressions(body).OfType<HCall>().Single(x => ReferenceEquals(x.Method, f.Invoke));
        Program.Check(call.Virtual && call.Arguments.Length == 2 &&
            call.Arguments[1] is HAddressOf { Target: HLocal }, "exact out-string address is passed once");
        HLocal output = (HLocal)((HAddressOf)call.Arguments[1]).Target;
        Program.Check(output.Type?.Key == f.Invoke.Parameters[0].Type.Key &&
            body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(s =>
                s.Address == c.Initial.Addr && s.Target is HLocal l &&
                ReferenceEquals(l.Variable, output.Variable) && s.Value is HConst { Value: null }),
            "original zero write initializes the same managed local");
        Program.Check(body.Blocks.SelectMany(b => b.Statements).OfType<HReturn>().Any(s =>
            s.Value is HLocal local && ReferenceEquals(local.Variable, output.Variable)),
            "postcall read observes the same out local");
        Program.Check(body.UnidentifiedNativeCalls.Any(x => x.TargetAddress == Fixture.Helper) &&
            Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "native_0x1F4D06C"),
            "original miss helper effect and unresolved gap stay present");
        Program.Check(builder.TypedInterfaceFloatingSnapshots.Count == 0 &&
            builder.TypedInterfaceIntegerSnapshots.Count == 0 && builder.TypedInterfaceStackSnapshots.Count == 0,
            "this compact fixture has no full physical snapshot to trim");
        Program.Check(original == f.IrSnapshot(), "source proof and HIR build do not modify native nodes");
    }
}
