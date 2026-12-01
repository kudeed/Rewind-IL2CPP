using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class FloatingReturnReceiverCases
{
    internal static void Run()
    {
        foreach (string shape in new[] { "Single", "Double", "Hfa", "DoubleHfa", "Mixed", "Integer", "Reference", "ReadThis", "WrongTransfer" })
            Pipeline(shape);
    }

    private static void Pipeline(string shape)
    {
        var fixture = new ReceiverFixture(Shape.NoGuard);
        fixture.Callee.DeclaringType = fixture.StateMachine;
        fixture.StateMachine.Methods = [fixture.Caller, fixture.Before, fixture.After, fixture.Callee];
        fixture.Owner.Methods = [];
        // Preserve this effectful producer and its unrelated typed result;
        // restoring the later receiver must not erase or duplicate the call.
        fixture.Before.ReturnType = fixture.Owner.Sig;
        TypeSig single = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.R4);
        TypeSig twice = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.R8);
        TypeSig integer = fixture.Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig result = shape switch
        {
            "Single" => single,
            "Double" => twice,
            "Integer" => integer,
            "Reference" => fixture.Owner.Sig,
            _ => Aggregate(fixture, shape == "DoubleHfa" ? twice : single, shape == "Mixed" ? integer : null)
        };
        fixture.Callee.ReturnType = result;
        var abi = fixture.Analysis.Abi.For(fixture.Callee, [], []);
        bool expected = shape is "Single" or "Double" or "Hfa" or "DoubleHfa";
        Program.Check(abi.Known, shape + ": actual managed ABI is known");
        Program.Check((abi.Return is ReturnKind.Float or ReturnKind.Double or ReturnKind.FloatAggregate) ==
            (expected || shape is "ReadThis" or "WrongTransfer"), shape + ": exact return register-bank classification");
        var writeInstruction = typeof(ReceiverImage).GetMethod("Put", ReceiverFixture.Private)!;
        void Put(ulong at, uint word) => writeInstruction.Invoke(fixture.Image, [at, word]);
        Put(ReceiverFixture.Target, shape == "ReadThis" ? 0xAA0003E1u : 0x1E220820u);
        Put(ReceiverFixture.Target + 4, 0x1E222820u);
        Put(ReceiverFixture.Target + 8, 0x1E220C20u);
        Put(ReceiverFixture.Target + 12, 0x1E223820u);
        Put(ReceiverFixture.Target + 16, 0xD65F03C0u);
        if (shape == "WrongTransfer")
            Put(ReceiverFixture.CallSite, 0x94000000u |
                ((uint)(ReceiverFixture.Target + 4 - ReceiverFixture.CallSite) >> 2 & 0x03FFFFFFu));
        HMethod body = fixture.Build();
        var expressions = Expressions(body);
        var calls = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, fixture.Callee)).ToArray();
        Program.Check(calls.Length == 1, shape + ": one original target call remains");
        Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Before)) == 1 &&
            expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.After)) == 1,
            shape + ": producer and following effects remain exactly once");
        Program.Check(ReferenceEquals(fixture.Call.In[0], fixture.Stale), shape + ": SSA input is not rewritten");
        if (expected)
        {
            Program.Check(body.Problems.Count == 0, shape + ": clean HIR: " + string.Join(";", body.Problems));
            Program.Check(calls[0].This is HArg { Index: -1 } &&
                ReferenceEquals(calls[0].ReceiverIndependentTarget, fixture.Callee),
                shape + ": proven same-class receiver retains exact target permission");
            Program.Check(!expressions.OfType<HOpaque>().Any(), shape + ": no replacement marker");
        }
        else
        {
            Program.Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)),
                shape + ": failed native or ABI proof remains explicit");
            Program.Check(calls[0].ReceiverIndependentTarget == null, shape + ": no unproved receiver permission");
        }
    }

    private static TypeSig Aggregate(ReceiverFixture fixture, TypeSig element, TypeSig? last)
    {
        int stride = element is PrimitiveSig { Element: Il2CppTypeEnum.R8 } ? 8 : 4;
        var type = new TypeDef { Index = fixture.Model.Types.Length, Name = "FloatingResult", Namespace = "Fixture",
            Assembly = fixture.StateMachine.Assembly, IsValueType = true, Flags = TypeDef.SequentialLayout | 1,
            Sizes = new RawTypeSizes((uint)(16 + stride * 4), stride * 4, 0, 0) };
        type.Sig = fixture.Model.Sigs.TypeDef(type);
        type.Fields = Enumerable.Range(0, 4).Select(i => new FieldDef { Index = fixture.Model.Fields.Length + i,
            Name = "F" + i, DeclaringType = type, Type = i == 3 && last != null ? last : element,
            Offset = 16 + stride * i, Attrs = 6 }).ToArray();
        fixture.Model.Types = [.. fixture.Model.Types, type];
        fixture.Model.Fields = [.. fixture.Model.Fields, .. type.Fields];
        type.Assembly.Types = [.. type.Assembly.Types, type];
        return type.Sig;
    }

    private static List<HExpr> Expressions(HMethod method)
    {
        Type visitor = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.FinallyFolding", true)!;
        MethodInfo visit = visitor.GetMethod("Visit", BindingFlags.Static | BindingFlags.NonPublic,
            null, [typeof(HStmt), typeof(Action<HExpr>)], null)!;
        var result = new List<HExpr>();
        Action<HExpr> add = result.Add;
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements)) visit.Invoke(null, [statement, add]);
        return result;
    }
}
