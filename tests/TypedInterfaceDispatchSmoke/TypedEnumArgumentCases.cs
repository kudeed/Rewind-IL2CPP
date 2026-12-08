using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class TypedEnumArgumentCases
{
    internal static void Run()
    {
        int first = Program.Checks, positive = 0, negative = 0;
        foreach (var (name, copy, sign, pair) in new[]
        {
            ("direct-original-parameter", false, false, false),
            ("original-w-register-copy", true, false, false),
            ("same-low32-sign-extension", true, true, false),
            ("two-distinct-enum-parameters", true, false, true)
        })
        {
            var (f, type) = Create(copy, sign, pair);
            string before = f.IrSnapshot();
            HMethod body = f.Build();
            HCall[] calls = Program.Expressions(body).OfType<HCall>()
                .Where(c => ReferenceEquals(c.Method, f.Invoke)).ToArray();
            Program.Check(before == f.IrSnapshot(), name + ": original MIR stays unchanged");
            Program.Check(calls.Length == 1 && calls[0].Virtual &&
                ReferenceEquals(calls[0].Arguments[0].Type, type.Sig),
                name + ": one invocation keeps the exact original enum type");
            if (pair) Program.Check(ReferenceEquals(calls[0].Arguments[1].Type, f.Caller.Parameters[2].Type),
                name + ": the second enum keeps its distinct nominal type");
            Program.Check(Program.Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Stage)) == 1 &&
                body.UnidentifiedNativeCalls.Count == 0 && body.RetainedEffectfulNativeCalls.Count == 1 && body.Problems.Count > 0,
                name + ": original producer and retained search effects remain");
            Program.Check(!Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
                name + ": the typed argument can bind the invocation");
            positive++;
        }

        foreach (var (name, change) in new (string, Action<Fixture, TypeDef>)[]
        {
            ("primitive-source-is-not-enum", (f, t) => f.Caller.Parameters[1].Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4)),
            ("different-enum-same-width", (f, t) => f.Caller.Parameters[1].Type = Define(f, "Other").Sig),
            ("integer-literal-is-not-enum", (f, t) => f.Dispatch.In[2] = f.Constant(f.Join, 1)),
            ("call-result-is-not-incoming-enum", (f, t) => { f.Stage.ReturnType = t.Sig; f.Dispatch.In[2] = f.Argument; }),
            ("arithmetic-is-not-width-copy", (f, t) =>
                f.Dispatch.In[2] = f.Insert(f.Dispatch, Op.Add, VT.I64, f.Dispatch.In[2], f.Constant(f.Join, 0))),
            ("narrowed-below32", (f, t) => f.Dispatch.In[2].In[0].Type = VT.I16),
            ("wrong-native-parameter-register", (f, t) =>
                f.Function.Params[1] = new Node { Op = Op.Param, Type = VT.I64, Imm = 1 }),
            ("raw-byref-source", (f, t) => f.Caller.Parameters[1].Type = f.Model.Sigs.ByRef(t.Sig)),
            ("wrong-descriptor-owner", (f, t) => f.Descriptor.In[0].In[0] = f.FastEntry),
            ("unknown-miss-helper", (f, t) => ((CallInfo)f.Lookup.Aux!).Target = 0xDEAD),
            ("stack-slot-is-not-gpr", (f, t) => ((CallInfo)f.Dispatch.Aux!).Slots[2] = new(ArgSlotKind.Stack, 0))
        })
        {
            var (f, type) = Create();
            change(f, type); Refused(f, name); negative++;
        }

        foreach (var (name, change) in new (string, Action<Fixture, TypeDef>)[]
        {
            ("not-enum", (f, t) => t.IsEnum = false),
            ("not-value-type", (f, t) => t.IsValueType = false),
            ("unsigned-enum-outside-this-family", (f, t) => t.EnumUnderlyingType = f.Model.Sigs.Primitive(Il2CppTypeEnum.U4)),
            ("wide-enum", (f, t) => t.EnumUnderlyingType = f.Long),
            ("wrong-original-size", (f, t) => t.Sizes = new RawTypeSizes(24, 8, 0, 0)),
            ("wrong-value-offset", (f, t) => t.Fields[0].Offset = 20),
            ("extra-instance-field", (f, t) => t.Fields = [t.Fields[0], t.Fields[0]]),
            ("unbound-field-definition", (f, t) => f.Model.Fields[t.Fields[0].Index] = f.PairFields[0]),
            ("unbound-type-definition", (f, t) => f.Model.Types[t.Index] = f.Pair)
        })
        {
            var (f, type) = Create();
            change(f, type);
            Program.Check(!TypedEnumDispatchArgumentProof.CanonicalI4(f.Model, f.Analysis.Layouts, type.Sig),
                name + ": malformed metadata is not an enum ABI proof");
            negative++;
        }

        foreach (string change in new[] { "unchanged", "assigned", "address", "receiver", "ref-call", "ref-constructor" })
        {
            var (f, type) = Create();
            HArg Arg() => new(1) { Type = type.Sig };
            TypeSig none = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            var block = new HBlock { Id = 0 };
            if (change == "assigned") block.Statements.Add(new HAssign(Arg(), new HConst(0, type.Sig)));
            if (change == "address") block.Statements.Add(new HEval(new HAddressOf(Arg()) { Type = f.Model.Sigs.ByRef(type.Sig) }));
            if (change is "receiver" or "ref-call")
            {
                var method = new MethodDef { Name = "Mutate", DeclaringType = change == "receiver" ? type : f.Host,
                    Flags = change == "receiver" ? (ushort)6 : (ushort)(6 | MethodDef.Static), ReturnType = none,
                    Parameters = change == "receiver" ? [] : [new ParamDef { Position = 0, Type = f.Model.Sigs.ByRef(type.Sig) }] };
                block.Statements.Add(new HEval(new HCall { Method = method, Type = none,
                    This = change == "receiver" ? Arg() : null, Arguments = change == "receiver" ? [] : [Arg()] }));
            }
            if (change == "ref-constructor")
            {
                var ctor = new MethodDef { Name = ".ctor", DeclaringType = f.Host, Flags = 6, ReturnType = none,
                    Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.ByRef(type.Sig) }] };
                block.Statements.Add(new HEval(new HNewObject { Constructor = ctor, Arguments = [Arg()], Type = f.Host.Sig }));
            }
            Program.Check(TypedEnumDispatchArgumentProof.Unwritten([block], 1) == (change == "unchanged"),
                change + ": implicit receiver/ref/constructor addressing must preserve the original parameter");
            if (change != "unchanged") negative++;
        }

        {
            var (f, _) = Create();
            Node argument = f.Dispatch.In[2];
            argument.In[0] = argument;
            Program.Check(TypedEnumDispatchArgumentProof.Origin(argument) == null,
                "cyclic width graph fails closed without evaluating it");
            negative++;
        }
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "typed-enum-interface-argument", positive, negative, checks = Program.Checks - first,
            actual_game_hits_claimed = 0, whole_method_acceptance_claimed = 0,
            scope = "canonical original Int32 enum parameter only; no integer retagging or aggregate expansion"
        }));
    }

    private static (Fixture, TypeDef) Create(bool copy = true, bool sign = false, bool pair = false)
    {
        var f = new Fixture(Result.Void);
        TypeDef type = Define(f, "Reason");
        f.Caller.Parameters[0].Type = f.Interface.Sig;
        f.Caller.Parameters[1].Type = type.Sig;
        f.Stage.Parameters[0].Type = type.Sig;
        f.Invoke.Parameters[0].Type = type.Sig;
        Node first = f.Function.Params[1];
        if (copy)
        {
            first = f.Insert(f.Dispatch, Op.Trunc, VT.I32, first);
            first = f.Insert(f.Dispatch, sign ? Op.SExt : Op.ZExt, VT.I64, first);
        }
        f.Dispatch.In[2] = first;
        if (pair)
        {
            TypeDef second = Define(f, "Status");
            f.Caller.Parameters[2].Type = second.Sig; f.Invoke.Parameters[1].Type = second.Sig;
            Node bits = f.Insert(f.Dispatch, Op.Trunc, VT.I32, f.Function.Params[2]);
            f.Dispatch.In[3] = f.Insert(f.Dispatch, Op.ZExt, VT.I64, bits);
        }
        return (f, type);
    }

    private static TypeDef Define(Fixture f, string name)
    {
        var type = new TypeDef { Index = f.Model.Types.Length, Assembly = f.Host.Assembly,
            Namespace = "Fixture", Name = name, Flags = 1 | TypeDef.Sealed,
            IsValueType = true, IsEnum = true, Sizes = new RawTypeSizes(20, 4, 0, 0),
            EnumUnderlyingType = f.Model.Sigs.Primitive(Il2CppTypeEnum.I4) };
        type.Sig = f.Model.Sigs.TypeDef(type);
        var field = new FieldDef { Index = f.Model.Fields.Length, DeclaringType = type,
            Name = "value__", Type = type.EnumUnderlyingType!, Offset = 16, Attrs = 6 };
        type.Fields = [field]; type.Assembly.Types.Add(type);
        f.Model.Types = [.. f.Model.Types, type]; f.Model.Fields = [.. f.Model.Fields, field];
        return type;
    }

    private static void Refused(Fixture f, string name)
    {
        string before = f.IrSnapshot(); HMethod body = f.Build();
        Program.Check(before == f.IrSnapshot(), name + ": original MIR stays unchanged");
        Program.Check(!Program.Expressions(body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Invoke)) &&
            Program.Expressions(body).OfType<HOpaque>().Any(x => x.Text == "call_indirect"),
            name + ": original call gap remains visible");
    }
}
