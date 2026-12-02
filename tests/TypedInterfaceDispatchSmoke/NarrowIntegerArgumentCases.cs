using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Runtime;

internal static class NarrowIntegerArgumentCases
{
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0;
        foreach (Il2CppTypeEnum type in new[] { Il2CppTypeEnum.I1, Il2CppTypeEnum.U1,
            Il2CppTypeEnum.I2, Il2CppTypeEnum.U2, Il2CppTypeEnum.Char,
            Il2CppTypeEnum.I4, Il2CppTypeEnum.U4 })
        {
            Fixture f = Create(type, sign: false, via32: false);
            HMethod body = Accepted(f, "narrow-zero-extension-" + type);
            positive++;
            if (type == Il2CppTypeEnum.I2) runtime += NarrowIntegerArgumentRuntime.Verify(f, body);
        }
        foreach (bool via32 in new[] { false, true })
        {
            Fixture f = Create(Il2CppTypeEnum.I2, sign: true, via32);
            Accepted(f, via32 ? "short-sign-extension-through-i32" : "short-sign-extension");
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("unsigned-source-is-not-signed-source", f =>
                f.Stage.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.U2)),
            ("untyped-wide-source-is-not-a-short", f => f.Stage.ReturnType = f.Long),
            ("narrowed-below-parameter-width", f => f.Dispatch.In[2].In[0].Type = VT.I8),
            ("extension-does-not-increase-width", f => f.Dispatch.In[2].In[0].Type = VT.I64),
            ("extension-has-extra-annotation", f => f.Dispatch.In[2].Aux = new object()),
            ("extension-has-nonzero-immediate", f => f.Dispatch.In[2].Imm = 1),
            ("arithmetic-is-not-width-provenance", f =>
            {
                Node zero = f.Constant(f.Join, 0);
                Node sum = f.Insert(f.Dispatch, Op.Add, VT.I64, f.Dispatch.In[2], zero);
                f.Dispatch.In[2] = sum;
            }),
            ("wrong-interface-owner", f => f.Caller.Parameters[0].Type = f.Object.Sig),
            ("wrong-descriptor-owner", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("unknown-helper-role", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD),
            ("reference-cannot-be-a-short-source", f => f.Stage.ReturnType = f.Payload.Sig),
            ("narrow-value-does-not-enable-real-stack-argument", f =>
                ((CallInfo)f.Dispatch.Aux!).Slots[2] = new(ArgSlotKind.Stack, 0))
        })
        {
            Fixture f = Create(Il2CppTypeEnum.I2, false, false);
            change(f); Rejected(f, name); negative++;
        }
        {
            Fixture f = Create(Il2CppTypeEnum.I2, false, false);
            Node producer = f.Insert(f.Dispatch.In[2].In[0], Op.Call, VT.None, f.Function.Params[1]);
            producer.Aux = new CallInfo { Target = Fixture.StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Node projection = f.Insert(f.Dispatch.In[2].In[0], Op.Proj, VT.I64, producer);
            projection.Imm = CallResult.IntReturn;
            f.Dispatch.In[2].In[0].In[0] = projection;
            HMethod body = Rejected(f, "effectful-join-producer-is-not-discarded"); negative++;
            Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 2,
                "both original producer effects survive refusal");
        }

        // The pure width proof is separately fail-closed for malformed nodes; do
        // not feed invalid cyclic/dead MIR to general HIR construction.
        foreach (var (name, change) in new (string, Action<Node>)[]
        {
            ("dead-root", n => n.Dead = true),
            ("dead-origin", n => n.In[0].In[0].Dead = true),
            ("float-width", n => n.In[0].Type = VT.F32),
            ("extra-input", n => n.In = [n.In[0], n.In[0]]),
            ("cyclic-width-chain", n => n.In[0] = n)
        })
        {
            Fixture f = Create(Il2CppTypeEnum.I2, false, false); Node argument = f.Dispatch.In[2];
            change(argument);
            Program.Check(NarrowIntegerDispatchArgumentProof.Origin(argument, Il2CppTypeEnum.I2) == null, name);
            negative++;
        }
        foreach (Il2CppTypeEnum excluded in new[] { Il2CppTypeEnum.Boolean, Il2CppTypeEnum.I8,
            Il2CppTypeEnum.U8, Il2CppTypeEnum.R4, Il2CppTypeEnum.Object })
        {
            Fixture f = Create(Il2CppTypeEnum.I2, false, false);
            Program.Check(NarrowIntegerDispatchArgumentProof.Origin(f.Dispatch.In[2], excluded) == null,
                "no-narrow-proof-for-" + excluded); negative++;
        }
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new {
            suite = "narrow-integer-interface-argument", pass = true, positive, negative,
            runtime_cases = runtime, checks = Program.Checks - first,
            scope = "exact captured type plus explicit low-bit-preserving MIR conversions",
            actual_game_hits_claimed = 0, whole_method_acceptance_claimed = 0
        }));
        Console.WriteLine($"NARROW_INTEGER_INTERFACE_SMOKE_PASS checks={Program.Checks - first} runtime_cases={runtime}");
    }

    private static Fixture Create(Il2CppTypeEnum type, bool sign, bool via32)
    {
        var f = new Fixture(Result.Void);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        var narrow = f.Model.Sigs.Primitive(type);
        f.Invoke.Parameters[0].Type = narrow;
        f.Stage.ReturnType = narrow;
        VT width = type is Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 ? VT.I8 :
            type is Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 ? VT.I32 : VT.I16;
        Node bits = f.Insert(f.Dispatch, Op.Trunc, width, f.Argument);
        if (via32) bits = f.Insert(f.Dispatch, sign ? Op.SExt : Op.ZExt, VT.I32, bits);
        f.Dispatch.In[2] = f.Insert(f.Dispatch, sign ? Op.SExt : Op.ZExt, VT.I64, bits);
        return f;
    }

    private static HMethod Accepted(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": original MIR remains immutable");
        HCall[] calls = Program.Expressions(body).OfType<HCall>().Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
        Program.Check(calls.Length == 1 && calls[0].Virtual &&
            calls[0].Arguments[0].Type?.Key == f.Invoke.Parameters[0].Type.Key,
            name + ": one real call with the declared narrow argument type");
        Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
            name + ": the invocation is bound");
        Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1 &&
            body.UnidentifiedNativeCalls.Count == 1 && body.Problems.Count > 0,
            name + ": original argument producer, native search and miss effect remain");
        return body;
    }

    private static HMethod Rejected(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": refusal leaves original MIR intact");
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
            Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
            name + ": original unresolved call remains explicit");
        return body;
    }
}
