using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Runtime;

internal static class ConstantIntegerArgumentCases
{
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0;
        foreach (var (type, bits) in new (Il2CppTypeEnum, long)[]
        {
            (Il2CppTypeEnum.Boolean, 0), (Il2CppTypeEnum.Boolean, 1),
            (Il2CppTypeEnum.I4, int.MinValue), (Il2CppTypeEnum.I4, int.MaxValue),
            (Il2CppTypeEnum.U4, 0), (Il2CppTypeEnum.U4, uint.MaxValue)
        })
        {
            Fixture f = Create(type, bits);
            string before = f.IrSnapshot();
            HMethod body = f.Build();
            HCall[] calls = Program.Expressions(body).OfType<HCall>()
                .Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
            Program.Check(before == f.IrSnapshot(), "literal admission keeps native MIR");
            Program.Check(calls.Length == 1 && calls[0].Virtual &&
                calls[0].Arguments[0] is HConst &&
                calls[0].Arguments[0].Type?.Key == f.Invoke.Parameters[0].Type.Key,
                "one virtual invocation with a literal of the declared type");
            var constant = (HConst)calls[0].Arguments[0];
            Program.Check(type == Il2CppTypeEnum.Boolean
                ? constant.Value is bool b && b == (bits == 1)
                : unchecked((uint)Convert.ToInt64(constant.Value)) == unchecked((uint)bits),
                "the declared literal observes the original low bits");
            Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
                "literal argument can bind invocation");
            Program.Check(Program.Expressions(body).OfType<HCall>()
                .Count(c => ReferenceEquals(c.Method, f.Stage)) == 1 &&
                body.UnidentifiedNativeCalls.Count == 1 && body.Problems.Count > 0,
                "existing producer and effectful retained search remain explicit");
            positive++;
        }
        foreach (var (type, bits) in new (Il2CppTypeEnum, long)[]
        {
            (Il2CppTypeEnum.Boolean, 2), (Il2CppTypeEnum.Boolean, 256),
            (Il2CppTypeEnum.Boolean, -1), (Il2CppTypeEnum.I4, (long)int.MaxValue + 1),
            (Il2CppTypeEnum.I4, (long)int.MinValue - 1),
            (Il2CppTypeEnum.U4, (long)uint.MaxValue + 1), (Il2CppTypeEnum.U4, -1)
        })
        {
            Fixture f = Create(type, bits);
            Refused(f, "nonrepresentable or noncanonical constant"); negative++;
        }
        foreach (var (name, change) in new (string, Action<Fixture>)[]
        {
            ("unknown miss helper", f => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD),
            ("foreign descriptor owner", f => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("unbound receiver", f => f.Caller.Parameters[0].Type = f.Object.Sig),
            ("physical stack argument", f => ((CallInfo)f.Dispatch.Aux!).Slots[2] = new(ArgSlotKind.Stack, 0)),
            ("effectful wide producer", f => f.Dispatch.In[2] = f.Argument)
        })
        {
            Fixture f = Create(Il2CppTypeEnum.Boolean, 1);
            change(f); Refused(f, name); negative++;
        }
        foreach (var (name, change) in new (string, Action<Node>)[]
        {
            ("dead constant", n => n.Dead = true),
            ("32-bit node", n => n.Type = VT.I32),
            ("floating bits", n => n.Type = VT.F64),
            ("annotated value", n => n.Aux = new object()),
            ("nonliteral", n => n.Op = Op.Param),
            ("malformed input", n => n.In = [n])
        })
        {
            Fixture f = Create(Il2CppTypeEnum.Boolean, 1);
            Node argument = f.Dispatch.In[2]; change(argument);
            Program.Check(!ConstantIntegerDispatchArgumentProof.Supports(argument, Il2CppTypeEnum.Boolean), name);
            negative++;
        }
        foreach (Il2CppTypeEnum kind in new[] { Il2CppTypeEnum.I1, Il2CppTypeEnum.U2,
            Il2CppTypeEnum.Char, Il2CppTypeEnum.I8, Il2CppTypeEnum.R4, Il2CppTypeEnum.Object })
        {
            Fixture f = Create(Il2CppTypeEnum.Boolean, 0);
            Program.Check(!ConstantIntegerDispatchArgumentProof.Supports(f.Dispatch.In[2], kind),
                "no widening beyond the original family: " + kind); negative++;
        }
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new {
            suite = "constant-integer-interface-argument", positive, negative,
            checks = Program.Checks - first, actual_game_hits_claimed = 0,
            whole_method_acceptance_claimed = 0,
            scope = "original literal only; bool 0/1 and representable Int32/UInt32"
        }));
    }

    private static Fixture Create(Il2CppTypeEnum type, long bits)
    {
        var f = new Fixture(Result.Void);
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Invoke.Parameters[0].Type = f.Model.Sigs.Primitive(type);
        Node constant = f.Insert(f.Dispatch, Op.Const, VT.I64);
        constant.Imm = bits;
        f.Dispatch.In[2] = constant;
        return f;
    }

    private static void Refused(Fixture f, string name)
    {
        string before = f.IrSnapshot();
        HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": immutable native MIR");
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
            Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
            name + ": original gap remains visible");
    }
}
