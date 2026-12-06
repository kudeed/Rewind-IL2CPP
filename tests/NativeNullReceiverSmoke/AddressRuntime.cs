using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class AddressRuntime
{
    internal static int Verify(AddressFixture f, HMethod body, bool nested = false,
        Action<HCall>? mutate = null, string? rejected = null)
    {
        HCall invocation = Fixture.Calls(body).Single(c => c.UnusedAddressReceiver != null || ReferenceEquals(c.Method, f.F.Target));
        if (nested)
        {
            Program.Check(f.Mode == "byref", "nested expression case retains an existing byref result");
            invocation.This = new HCall { Method = f.Receiver, Type = f.Receiver.ReturnType,
                Arguments = [new HArg(0) { Type = f.Receiver.ReturnType }] };
            invocation.Arguments = [new HCall { Method = f.Argument, Type = f.Payload.Type,
                Arguments = [new HArg(1) { Type = f.Payload.Type }] }];
        }
        mutate?.Invoke(invocation);
        string name = "NativeAddressReceiver_" + Guid.NewGuid().ToString("N");
        using var output = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var fixtures = AssemblyDefinition.ReadAssembly(typeof(NativeAddressReceiverRuntime.Probe).Assembly.Location);
        var module = output.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Class, module.TypeSystem.Object);
        var independent = new TypeDefinition("Generated", "Independent", Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Class, module.TypeSystem.Object);
        module.Types.Add(host); module.Types.Add(independent);
        TypeDefinition holder = fixtures.MainModule.GetType("NativeAddressReceiverRuntime.Holder");
        TypeDefinition probe = fixtures.MainModule.GetType("NativeAddressReceiverRuntime.Probe");
        TypeReference Type(TypeSig t) => t switch
        {
            ByRefSig r => new ByReferenceType(Type(r.ElementType)),
            PointerSig r => new PointerType(Type(r.ElementType)),
            TypeDefSig when ReferenceEquals(t.Definition, f.Holder) => module.ImportReference(holder),
            _ => t.IsVoid ? module.TypeSystem.Void : module.TypeSystem.Int32,
        };
        MethodDefinition Method(MethodDef source, TypeDefinition owner)
        {
            var m = new MethodDefinition(source.Name, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.HideBySig |
                (source.IsStatic ? Mono.Cecil.MethodAttributes.Static : 0), Type(source.ReturnType)) { HasThis = !source.IsStatic };
            foreach (var p in source.Parameters) m.Parameters.Add(new ParameterDefinition(p.Name, Mono.Cecil.ParameterAttributes.None, Type(p.Type)));
            owner.Methods.Add(m); return m;
        }
        var run = Method(f.Caller, host); var target = Method(f.F.Target, independent); var leaf = Method(f.F.Leaf, independent);
        var emitter = new AssemblyEmitter(f.F.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        types.Add(f.F.Host, host); types.Add(f.F.TargetOwner, independent); types.Add(f.F.ProbeOwner, probe); types.Add(f.Holder, holder);
        methods.Add(f.Caller, run); methods.Add(f.F.Target, target); methods.Add(f.F.Leaf, leaf);
        foreach (var m in new[] { f.F.Before, f.F.After, f.F.Observe, f.Receiver, f.Argument })
            methods.Add(m, probe.Methods.Single(x => x.Name == m.Name));
        fields.Add(f.Payload, holder.Fields.Single(x => x.Name == "Value"));
        if (rejected != null)
        {
            string? problem = new BodyEmitter(emitter, f.F.Model).Emit(f.Caller, body);
            Program.Check(problem != null && problem.Contains(rejected, StringComparison.Ordinal), "emission rejects " + rejected + ": " + problem);
            return 1;
        }
        foreach (var method in new[] { f.F.Leaf, f.F.Target })
        {
            HMethod h = f.F.Build(method);
            Program.Check(h.Problems.Count == 0, "complete address-case callee has no gap");
            Program.Check(new BodyEmitter(emitter, f.F.Model).Emit(method, h) == null, "production emitter accepts callee");
        }
        string? error = new BodyEmitter(emitter, f.F.Model).Emit(f.Caller, body);
        Program.Check(error == null, "production emitter accepts retained address: " + error);
        Instruction exact = run.Body.Instructions.Single(i => i.Operand is MethodReference m && m.Name == f.F.Target.Name);
        Program.Check(exact.OpCode.Code == Code.Call, "address certificate emits exact direct call");
        var il = run.Body.Instructions;
        Program.Check(il.Any(i => i.OpCode.Code == Code.Pop && i.Next?.OpCode.Code == Code.Ldnull), "address evaluation has explicit pop then null");
        using var bytes = new MemoryStream(); output.Write(bytes);
        MethodInfo entry = System.Reflection.Assembly.Load(bytes.ToArray()).GetType("Generated.Host", true)!.GetMethod("Run")!;
        var events = NativeAddressReceiverRuntime.Probe.Events;
        if (f.ReferenceReturn)
        {
            int count = 0;
            foreach (var value in new NativeAddressReceiverRuntime.Holder?[]
                { null, new() { Value = 13 }, new() { Value = -9 } })
            {
                NativeAddressReceiverRuntime.Probe.Reset();
                object? result = entry.Invoke(null, new object?[] { 37, value });
                Program.Check(ReferenceEquals(result, value), "exact reference argument/return identity including null");
                Program.Check(events.SequenceEqual(new[] { "before", "observe-holder", "after" }),
                    "reference-return target retains effect order"); count++;
            }
            NativeAddressReceiverRuntime.Probe.Reset(); return count;
        }
        object? First(bool nullHolder = false) => f.Mode == "field" ?
            (nullHolder ? null : new NativeAddressReceiverRuntime.Holder { Value = 37 }) : 37;
        object? Invoke(object? first, int value)
        {
            if (f.Mode == "pointer") return InvokePointer(entry, value);
            return entry.Invoke(null, [first, value]);
        }
        Exception Failure(object? first, int value)
        {
            try { Invoke(first, value); }
            catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
            throw new Exception("Expected original failure");
        }
        int cases = 0;
        foreach (int value in new[] { -9, 0, 5, int.MaxValue })
        {
            NativeAddressReceiverRuntime.Probe.Reset();
            Program.Check(Invoke(First(), value) is int n && n == unchecked(value + 7), "retained-address whole method preserves result");
            string[] expected = nested ? ["before", "receiver", "argument:" + value, "observe:" + value, "after"] :
                ["before", "observe:" + value, "after"];
            Program.Check(events.SequenceEqual(expected), "receiver -> argument -> call -> later effects, each exactly once"); cases++;
        }
        var before = new InvalidOperationException("before");
        NativeAddressReceiverRuntime.Probe.Reset(); NativeAddressReceiverRuntime.Probe.BeforeFailure = before;
        Program.Check(ReferenceEquals(Failure(First(), 5), before) && events.SequenceEqual(new[] { "before" }), "before exception preserves order"); cases++;
        var callee = new InvalidOperationException("callee");
        NativeAddressReceiverRuntime.Probe.Reset(); NativeAddressReceiverRuntime.Probe.ObserveFailure = callee;
        Program.Check(ReferenceEquals(Failure(First(), 5), callee) &&
            events.SequenceEqual(nested ? new[] { "before", "receiver", "argument:5", "observe:5" } : new[] { "before", "observe:5" }),
            "callee exception is unchanged and later effect absent"); cases++;
        if (nested)
        {
            var receiver = new InvalidOperationException("receiver");
            NativeAddressReceiverRuntime.Probe.Reset(); NativeAddressReceiverRuntime.Probe.ReceiverFailure = receiver;
            Program.Check(ReferenceEquals(Failure(First(), 5), receiver) && events.SequenceEqual(new[] { "before", "receiver" }),
                "receiver exception prevents argument and callee"); cases++;
            var argument = new InvalidOperationException("argument");
            NativeAddressReceiverRuntime.Probe.Reset(); NativeAddressReceiverRuntime.Probe.ArgumentFailure = argument;
            Program.Check(ReferenceEquals(Failure(First(), 5), argument) && events.SequenceEqual(new[] { "before", "receiver", "argument:5" }),
                "argument exception follows receiver and prevents callee"); cases++;
        }
        NativeAddressReceiverRuntime.Probe.Reset(); return cases;
    }

    private static unsafe object? InvokePointer(MethodInfo entry, int value)
    {
        int receiver = 37;
        return entry.Invoke(null, [System.Reflection.Pointer.Box(&receiver, typeof(int*)), value]);
    }
}

namespace NativeAddressReceiverRuntime
{
    public sealed class Holder { public int Value; }
    public static class Probe
    {
        public static readonly List<string> Events = [];
        public static Exception? BeforeFailure, ReceiverFailure, ArgumentFailure, ObserveFailure, AfterFailure;
        public static void Reset() { Events.Clear(); BeforeFailure = ReceiverFailure = ArgumentFailure = ObserveFailure = AfterFailure = null; }
        public static void Before() { Events.Add("before"); if (BeforeFailure != null) throw BeforeFailure; }
        public static ref int Receiver(ref int receiver) { Events.Add("receiver"); if (ReceiverFailure != null) throw ReceiverFailure; return ref receiver; }
        public static int Argument(int value) { Events.Add("argument:" + value); if (ArgumentFailure != null) throw ArgumentFailure; return value; }
        public static int Observe(int value) { Events.Add("observe:" + value); if (ObserveFailure != null) throw ObserveFailure; return unchecked(value + 7); }
        public static Holder? ObserveHolder(Holder? holder) { Events.Add("observe-holder"); if (ObserveFailure != null) throw ObserveFailure; return holder; }
        public static void After() { Events.Add("after"); if (AfterFailure != null) throw AfterFailure; }
    }
}
