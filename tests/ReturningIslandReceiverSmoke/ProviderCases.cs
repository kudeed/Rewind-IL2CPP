using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

// Provider identity and retention protocol only; actual native callers are checked by the separate selected stage.
internal static class ProviderCases
{
    private static readonly MethodInfo Resolve = typeof(BodyEmitter).GetMethod("OriginalRecoveredBody",
        BindingFlags.Instance | BindingFlags.NonPublic) ?? throw new MissingMethodException("OriginalRecoveredBody");

    private static HMethod? Body(BodyEmitter writer, MethodDef method)
    {
        try { return (HMethod?)Resolve.Invoke(writer, [method]); }
        catch (TargetInvocationException error) when (error.InnerException != null)
        { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(error.InnerException).Throw(); throw; }
    }

    internal static void Run()
    {
        var fixture = new ReceiverFixture(Shape.Captured);
        BodyEmitter Writer() => new(new AssemblyEmitter(fixture.Model), fixture.Model);
        var writer = Writer();
        int calls = 0;
        writer.RegisterRecoveredBodyProvider(method =>
        {
            Program.Check(ReferenceEquals(method, fixture.Callee), "Provider receives the exact original MethodDef");
            calls++;
            return new HMethod { Method = method };
        });
        HMethod first = Body(writer, fixture.Callee) ?? throw new InvalidDataException("Missing original body");
        HMethod second = Body(writer, fixture.Callee) ?? throw new InvalidDataException("Missing original body");
        Program.Check(calls == 2 && !ReferenceEquals(first, second), "Provider bodies are not accumulated in the emitter");
        bool duplicate = false;
        try { writer.RegisterRecoveredBodyProvider(_ => null); }
        catch (InvalidDataException) { duplicate = true; }
        Program.Check(duplicate, "Replacing an existing original-body provider fails explicitly");
        var manual = Writer();
        manual.RegisterRecoveredBody(fixture.Callee, first);
        manual.RegisterRecoveredBodyProvider(_ => throw new InvalidDataException("Must use the exact registered body"));
        Program.Check(ReferenceEquals(Body(manual, fixture.Callee), first), "An explicit original body retains its identity");
        var wrong = Writer();
        wrong.RegisterRecoveredBodyProvider(_ => new HMethod { Method = fixture.Caller });
        bool mismatch = false;
        try { Body(wrong, fixture.Callee); }
        catch (InvalidDataException error) when (error.Message.Contains("different method", StringComparison.Ordinal)) { mismatch = true; }
        Program.Check(mismatch, "A wrong-method body fails instead of becoming a missing or successful companion");
        var absent = Writer(); absent.RegisterRecoveredBodyProvider(_ => null);
        Program.Check(Body(absent, fixture.Callee) == null, "An unavailable selected body remains unavailable");
        var invalid = Writer(); bool nullProvider = false;
        try { invalid.RegisterRecoveredBodyProvider(null!); }
        catch (ArgumentNullException) { nullProvider = true; }
        Program.Check(nullProvider, "A null provider is an invalid required parameter");
    }
}
