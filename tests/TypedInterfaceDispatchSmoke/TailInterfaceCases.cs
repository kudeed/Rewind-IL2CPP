using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Runtime;

internal static class TailInterfaceCases
{
    private static void Check(bool value, string message) => Program.Check(value, message);

    // Use the existing complete retained-search fixture. Tail calls are
    // terminators; remove the old ordinary-call projections and continuation.
    private static Fixture Tail(Result result)
    {
        var f = new Fixture(result);
        f.Caller.ReturnType = f.Invoke.ReturnType;
        int index = f.Join.Nodes.IndexOf(f.Dispatch);
        foreach (Node n in f.Join.Nodes.Skip(index + 1)) n.Dead = true;
        f.Join.Nodes.RemoveRange(index + 1, f.Join.Nodes.Count - index - 1);
        f.Dispatch.Op = Op.TailCall;
        return f;
    }

    private static bool Typed(Fixture f, HMethod body) =>
        Program.Expressions(body).OfType<HCall>().Any(c =>
            ReferenceEquals(c.Method, f.Invoke) && c.Virtual);

    internal static void Run()
    {
        int positive = 0, negative = 0;
        foreach (Result result in new[] { Result.Scalar, Result.Void, Result.Floating })
        {
            Fixture f = Tail(result);
            string before = f.IrSnapshot();
            Check(RetainedInterfaceSearchProof.Find(f.Dispatch, f.Analysis.Klass, f.Analysis.Helpers.KindAt) != null,
                result + ": complete retained search recognized for original tail transfer");
            HMethod body = f.Build();
            Check(before == f.IrSnapshot(), result + ": no native CFG or effect rewritten");
            Check(Typed(f, body), result + ": original interface target and receiver bound");
            Check(Program.Expressions(body).OfType<HOpaque>().Any(o => o.Text == "native_0x1F4D06C"),
                result + ": original miss effect retained");
            HReturn ret = body.Blocks.Single(b => b.Id == f.Join.Id).Statements.OfType<HReturn>().Single();
            Check(result == Result.Void ? ret.Value == null :
                ret.Value is HCall returned && ReferenceEquals(returned.Method, f.Invoke),
                result + ": native tail transfer becomes exact managed return");
            positive++;
        }

        foreach (var (name, make, mutate) in new (string, Func<Fixture>, Action<Fixture>)[]
        {
            ("different-return-type", () => Tail(Result.Scalar),
                f => f.Caller.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.U8)),
            ("discarded-tail-return", () => Tail(Result.Scalar),
                f => f.Caller.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void)),
            ("different-fp-return", () => Tail(Result.Floating),
                f => f.Caller.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.R4)),
            ("aggregate-tail-return", () => Tail(Result.Pair), _ => {}),
            ("descriptor-offset", () => Tail(Result.Scalar), f => f.Descriptor.In[0].In[1].Imm = 16),
            ("wrong-receiver-type", () => Tail(Result.Scalar), f => f.Caller.Parameters[0].Type = f.Object.Sig)
        })
        {
            Fixture f = make(); mutate(f);
            string before = f.IrSnapshot(); HMethod body = f.Build();
            Check(before == f.IrSnapshot(), name + ": rejection leaves native IR unchanged");
            Check(!Typed(f, body) && body.Problems.Count > 0, name + ": explicit gap retained");
            negative++;
        }

        // Malformed/nonterminal tails must not even pass the structural gate.
        foreach (string name in new[] { "tail-continuation", "tail-eh-scope", "tail-extra-successor" })
        {
            Fixture f = Tail(Result.Scalar);
            if (name == "tail-continuation") f.Join.Nodes.Add(f.First);
            if (name == "tail-eh-scope") f.Join.Scope = 0;
            if (name == "tail-extra-successor") f.Join.Succs.Add(f.Start);
            Check(RetainedInterfaceSearchProof.Find(f.Dispatch, f.Analysis.Klass, f.Analysis.Helpers.KindAt) == null,
                name + ": malformed tail rejected");
            negative++;
        }
        Console.WriteLine($"TAIL_INTERFACE_PREPARED_PASS positive={positive} negative={negative}");
    }
}
