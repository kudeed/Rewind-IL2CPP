using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;
using R = RetainedStoreRuntimeFixtures;

internal static class RetainedMethodInfoStoreRuntime
{
    internal static int Verify(RetainedMethodInfoStoreCases.Case c, HMethod body)
    {
        Fixture f = c.F;
        Program.Check(body.Problems.Count == 0 && !Program.Expressions(body).OfType<HOpaque>().Any(),
            "retained source runtime uses the complete normally rebuilt body");
        string name = "RetainedWord_" + Guid.NewGuid().ToString("N");
        using var generated = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(R.Probe).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = generated.MainModule;
        var host = new TypeDefinition("Generated", "RetainedWordHost", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Int64);
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(R.IReceiver))));
        method.Parameters.Add(new ParameterDefinition("number", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(R.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition Of(Type t) => fixtures.MainModule.GetType(t.FullName!);
        TypeDefinition iface = Of(typeof(R.IReceiver)), concrete = Of(typeof(R.Receiver)), payload = Of(typeof(R.Payload));
        TypeDefinition control = Of(typeof(R.Control)), probeType = Of(typeof(R.Probe));
        TypeDefinition pair = Of(c.Generic ? typeof(R.Carrier<>) : typeof(R.Pair));
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Interface, iface); types.Add(f.Receiver, concrete); types.Add(f.Payload, payload);
        types.Add(f.Pair, pair); types.Add(c.Control, control);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, concrete.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, probeType.Methods.Single(m => m.Name == "Stage"));
        methods.Add(c.Original.ConsumerMethod, payload.Methods.Single(m => m.Name == c.Original.ConsumerMethod.Name));
        if (c.Pair is { } returnedPair)
        {
            methods.Add(returnedPair.ObserverMethod, probeType.Methods.Single(m => m.Name == returnedPair.ObserverMethod.Name));
            fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "Source"));
            fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Token"));
        }
        foreach (FieldDef field in c.PayloadFields) fields.Add(field, payload.Fields.Single(x => x.Name == field.Name));
        fields.Add(c.FlagField, control.Fields.Single(x => x.Name == "Flag"));
        if (c.Caught is { } caught)
        {
            types.Add(caught.Parameters[0].Type.Definition!, core.MainModule.GetType("System.Exception"));
            methods.Add(caught, probeType.Methods.Single(m => m.Name == "Caught"));
        }
        EmittedFragment.AddMarkerLibrary(f, core, types, methods);
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, "whole retained-source body emits: " + error);
        var calls = method.Body.Instructions.Where(i => i.Operand is MethodReference).ToArray();
        Program.Check(calls.Count(i => ((MethodReference)i.Operand).Name == "Stage") == 1 &&
            calls.Count(i => ((MethodReference)i.Operand).Name == "Invoke" && i.OpCode.Code == Code.Callvirt) == 1 &&
            calls.Count(i => ((MethodReference)i.Operand).Name == c.Original.ConsumerMethod.Name) == 1 &&
            method.Body.Instructions.Count(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference field && field.Name == "Selected") == 1 &&
            !calls.Any(i => ((MethodReference)i.Operand).DeclaringType.Name == "__Rewind"),
            "complete IL keeps one original selected-word Store and every original effectful call");
        Program.Check(method.Body.ExceptionHandlers.Count == (c.Protected ? 1 : 0),
            "whole emitted exception handler matches the real input region");
        using var stream = new MemoryStream(); generated.Write(stream);
        MethodInfo run = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.RetainedWordHost", true)!.GetMethod("Probe")!;
        object[] receivers = [new R.Receiver(), new R.OtherReceiver()];
        var source = new R.Payload { Value = 19 };
        var value = new R.Payload { Value = 7, Source = source, Control = new R.Control() };
        int runtime = 0;
        foreach (int implementation in new[] { 0, 1 })
        foreach (long number in new[] { -7L, 0L, 5L, 1L << 40 })
        foreach (bool flag in new[] { false, true })
        foreach (bool flip in new[] { false, true })
        foreach (short token in c.Pair == null ? new[] { (short)5 } : new[] { short.MinValue, short.MaxValue })
        {
            Reset(flag); value.Token = token; R.Probe.FlipInInvoke = flip;
            long actual = (long)run.Invoke(null, [receivers[implementation], number, value])!;
            long selected = number == 0 ? Choice(flag ^ flip) : Initial;
            long expected = number + 11 + (implementation == 0 ? value.Value : -value.Value) +
                (c.Pair == null ? 0 : source.Value * 257 + token);
            Program.Check(actual == expected && value.Selected == selected && R.Probe.SelectionAtConsume == selected &&
                value.Count == 1 && ReferenceEquals(R.Probe.Receiver, receivers[implementation]) &&
                ReferenceEquals(R.Probe.Consumer, value) && R.Probe.CaughtException == null &&
                R.Probe.Events.SequenceEqual(Events(number)),
                "retained word follows the original branch and observes alias mutation after the interface call");
            if (c.Pair != null) Program.Check(ReferenceEquals(R.Probe.Source, source) && R.Probe.Token == token,
                "retaining source never discards either actual returned pair lane");
            runtime++;
        }
        // A load which is only on the bypass arm must not become speculative.
        Reset(); value.Control = null;
        Exception nullControl = Failure(run, c.Protected, receivers[0], 0, value);
        Program.Check(nullControl is NullReferenceException && value.Selected == Initial && value.Count == 0 &&
            R.Probe.Events.SequenceEqual(c.Protected ? ["Stage:0", "Invoke:11", "Caught"] : ["Stage:0", "Invoke:11"]),
            "null source field still throws before the original Store and consumer"); runtime++;
        Reset(); value.Control = null;
        long skipped = (long)run.Invoke(null, [receivers[0], 5L, value])!;
        Program.Check(skipped == 16 + value.Value + (c.Pair == null ? 0 : source.Value * 257 + value.Token) &&
            value.Selected == Initial && value.Count == 1 && R.Probe.Events.SequenceEqual(Events(5)),
            "skipped source arm neither reads the null field nor writes the selected word"); runtime++;

        foreach (int phase in Enumerable.Range(0, c.Pair == null ? 3 : 4))
        {
            Reset(); var failure = new InvalidOperationException("retained source phase " + phase);
            switch (phase)
            {
                case 0: R.Probe.StageFailure = failure; break;
                case 1: R.Probe.InvokeFailure = failure; break;
                case 2: R.Probe.ConsumerFailure = failure; break;
                case 3: R.Probe.ObserveFailure = failure; break;
            }
            Exception actual = Failure(run, c.Protected, receivers[0], 0, value);
            string[] expected = Events(0).Take(phase + 1).Concat(c.Protected ? new[] { "Caught" } : []).ToArray();
            Program.Check(ReferenceEquals(actual, failure) && R.Probe.Events.SequenceEqual(expected) &&
                value.Selected == (phase >= 2 ? Choice(false) : Initial) && value.Count == (phase >= 2 ? 1 : 0),
                "original source Store, callback effects and exception identity remain in order"); runtime++;
        }
        Reset();
        Program.Check(Failure(run, c.Protected, null, 0, value) is NullReferenceException && value.Selected == Initial &&
            R.Probe.Events.SequenceEqual(c.Protected ? ["Stage:0", "Caught"] : ["Stage:0"]),
            "null interface receiver fails before any source read"); runtime++;
        foreach (long number in new[] { 0L, 5L })
        {
            Reset();
            Program.Check(Failure(run, c.Protected, receivers[0], number, null) is NullReferenceException &&
                R.Probe.Events.SequenceEqual(new[] { "Stage:" + number, "Invoke:" + (number + 11) }
                    .Concat(c.Protected ? new[] { "Caught" } : [])),
                "null consumer receiver retains source-arm and direct-call ordering"); runtime++;
        }
        R.Probe.Reset(); return runtime;

        void Reset(bool flag = false)
        {
            R.Probe.Reset(); value.Value = 7; value.Count = 0; value.Selected = Initial;
            value.Source = source; value.Token = 5; value.Control = new R.Control { Flag = flag };
        }
        string[] Events(long n) => c.Pair == null ? ["Stage:" + n, "Invoke:" + (n + 11), "Consume"] :
            ["Stage:" + n, "Invoke:" + (n + 11), "Produce", "Observe"];
    }
    private const long Initial = -991;
    private static long Choice(bool flag) => flag ? RetainedMethodInfoStoreCases.Case.ChoiceFalse : RetainedMethodInfoStoreCases.Case.ChoiceTrue;
    private static Exception Failure(MethodInfo method, bool handled, object? receiver, long number, R.Payload? payload)
    {
        try
        {
            object? result = method.Invoke(null, [receiver, number, payload]);
            if (handled && result is long value && value == R.Probe.CaughtResult && R.Probe.CaughtException is { } caught) return caught;
        }
        catch (TargetInvocationException error) when (!handled && error.InnerException != null) { return error.InnerException; }
        throw new InvalidOperationException("Expected original whole-body exception path");
    }
}

namespace RetainedStoreRuntimeFixtures
{
    public interface IReceiver { long Invoke(long number, Payload? payload); }
    public sealed class Receiver : IReceiver
    { public long Invoke(long number, Payload? payload) { Probe.Record(this, number, payload); return number + (payload?.Value ?? 0); } }
    public sealed class OtherReceiver : IReceiver
    { public long Invoke(long number, Payload? payload) { Probe.Record(this, number, payload); return number - (payload?.Value ?? 0); } }
    public sealed class Control { public bool Flag; }
    public struct Pair { public Payload? Source; public short Token; }
    public struct Carrier<T> { public T Source; public short Token; }
    public sealed class Payload
    {
        public long Value; public Payload? Source; public short Token; public Control? Control; public long Selected; public int Count;
        public void Consume() => Before("Consume");
        public Pair ProducePair() { Before("Produce"); return new Pair { Source = Source, Token = Token }; }
        public Carrier<Payload?> ProduceGeneric() { Before("Produce"); return new Carrier<Payload?> { Source = Source, Token = Token }; }
        private void Before(string name)
        {
            Count++; Probe.Consumer = this; Probe.SelectionAtConsume = Selected; Probe.Events.Add(name);
            if (Probe.ConsumerFailure != null) throw Probe.ConsumerFailure;
        }
    }
    public static class Probe
    {
        public const long CaughtResult = -900;
        public static readonly List<string> Events = [];
        public static object? Receiver; public static Payload? Consumer, Source;
        public static short Token; public static long? SelectionAtConsume; public static bool FlipInInvoke;
        public static Exception? StageFailure, InvokeFailure, ConsumerFailure, ObserveFailure, CaughtException;
        public static void Reset()
        {
            Events.Clear(); Receiver = null; Consumer = Source = null; Token = 0; SelectionAtConsume = null; FlipInInvoke = false;
            StageFailure = InvokeFailure = ConsumerFailure = ObserveFailure = CaughtException = null;
        }
        public static long Stage(long value)
        { Events.Add("Stage:" + value); if (StageFailure != null) throw StageFailure; return value + 11; }
        public static void Record(object receiver, long number, Payload? payload)
        {
            Events.Add("Invoke:" + number); Receiver = receiver; if (InvokeFailure != null) throw InvokeFailure;
            if (FlipInInvoke && payload?.Control is { } control) control.Flag = !control.Flag;
        }
        public static long ObservePair(Pair value) => Observe(value.Source, value.Token);
        public static long ObserveGeneric(Carrier<Payload?> value) => Observe(value.Source, value.Token);
        private static long Observe(Payload? source, short token)
        {
            Events.Add("Observe"); Source = source; Token = token; if (ObserveFailure != null) throw ObserveFailure;
            return (source?.Value ?? -23) * 257 + token;
        }
        public static long Caught(Exception error) { CaughtException = error; Events.Add("Caught"); return CaughtResult; }
    }
}
