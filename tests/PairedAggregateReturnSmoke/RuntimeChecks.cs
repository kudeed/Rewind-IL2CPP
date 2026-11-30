using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal static class RuntimeChecks
{
    internal static int Verify(ThreeWayGraph graph, HMethod original)
    {
        Fixture f = graph.F;
        // Reuse the actual recovered call, copies and return. Only the retained
        // native interface search is outside this managed fragment; no stand-in
        // claims to prove that unresolved search or the game's class initializer.
        var clones = original.Blocks.ToDictionary(b => b, b => new HBlock { Id = b.Id, Scope = b.Scope });
        // HIR block IDs follow the function's current block order, not MIR IDs;
        // cleanup can also renumber them. Bind this fragment to the original PCs
        // and exact recovered producers instead of reinterpreting those IDs.
        static bool CallAt(HStmt statement, MethodDef method, ulong address) =>
            statement.Address == address && Program.Expressions(statement).OfType<HCall>()
                .Any(c => ReferenceEquals(c.Method, method));
        ulong stageAddress = f.Argument.In[0].Addr;
        HBlock nativeStart = original.Blocks.Single(b => b.Statements.Any(s => CallAt(s, f.Stage, stageAddress)));
        HBlock nativeInvoke = original.Blocks.Single(b => b.Statements.Any(s => CallAt(s, f.Invoke, f.Dispatch.Addr)));
        HBlock nativeEntry = original.Blocks.Single(b => b.Statements.Any(s =>
            s is HBranch && s.Address == graph.Entry.Terminator!.Addr));
        Program.Check(ReferenceEquals(nativeEntry, original.Blocks[0]), "fragment starts at the actual recovered entry branch");
        Program.Check(nativeStart.Statements.Count(s => CallAt(s, f.Stage, stageAddress)) == 1,
            "fragment preserves the single original argument producer at its native PC");
        int invocationAt = nativeInvoke.Statements.FindIndex(s => CallAt(s, f.Invoke, f.Dispatch.Addr));
        Program.Check(invocationAt >= 0, "fragment uses the actual typed interface invocation");
        foreach (HBlock block in original.Blocks)
        {
            IEnumerable<HStmt> statements = block.Statements;
            if (ReferenceEquals(block, nativeStart))
                statements = block.Statements.Where(s => CallAt(s, f.Stage, stageAddress)).Append(new HJump(nativeInvoke));
            if (ReferenceEquals(block, nativeInvoke)) statements = block.Statements.Skip(invocationAt);
            foreach (HStmt statement in statements)
            {
                HStmt copy = statement switch
                {
                    HJump jump => new HJump(clones[jump.Target]),
                    HBranch branch => new HBranch(branch.Condition, clones[branch.WhenTrue], clones[branch.WhenFalse]),
                    HSwitch choice => new HSwitch(choice.Value, choice.Targets.Select(t => clones[t]).ToArray(), clones[choice.Default]),
                    _ => statement
                };
                copy.Address = statement.Address; clones[block].Statements.Add(copy);
            }
        }
        var blocks = new List<HBlock>(); var seen = new HashSet<HBlock>(); var pending = new Queue<HBlock>();
        pending.Enqueue(clones[nativeEntry]);
        while (pending.TryDequeue(out HBlock? block))
        {
            if (!seen.Add(block)) continue;
            blocks.Add(block);
            foreach (HStmt statement in block.Statements)
            {
                if (statement is HJump jump) pending.Enqueue(jump.Target);
                if (statement is HBranch branch) { pending.Enqueue(branch.WhenTrue); pending.Enqueue(branch.WhenFalse); }
                if (statement is HSwitch choice) { foreach (HBlock target in choice.Targets) pending.Enqueue(target); pending.Enqueue(choice.Default); }
            }
        }
        var fragment = new HMethod { Method = f.Caller, Locals = original.Locals, Blocks = blocks };
        Program.Check(!Program.Expressions(fragment).OfType<HOpaque>().Any(), "managed return fragment has no invented lane or placeholder");
        string name = "CompletePair_" + Guid.NewGuid().ToString("N");
        using var emitted = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(PairRuntime.Pair).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = emitted.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            module.ImportReference(typeof(PairRuntime.Pair)));
        method.Parameters.Add(new ParameterDefinition("receiver", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(PairRuntime.Receiver))));
        method.Parameters.Add(new ParameterDefinition("selector", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int64));
        method.Parameters.Add(new ParameterDefinition("payload", Mono.Cecil.ParameterAttributes.None, module.ImportReference(typeof(PairRuntime.Payload))));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Fixture.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Fixture.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Fixture.Private)!.GetValue(emitter)!;
        TypeDefinition pair = source.MainModule.GetType("PairRuntime.Pair"), iface = source.MainModule.GetType("PairRuntime.IReceiver"),
            receiver = source.MainModule.GetType("PairRuntime.Receiver"), payload = source.MainModule.GetType("PairRuntime.Payload"),
            provider = source.MainModule.GetType("PairRuntime.Provider");
        types.Add(f.Object, core.MainModule.GetType("System.Object")); types.Add(f.Host, host);
        types.Add(f.Pair, pair); types.Add(f.Interface, iface); types.Add(f.Receiver, receiver);
        types.Add(f.Payload, payload); types.Add(graph.Provider, provider);
        methods.Add(f.Caller, method); methods.Add(f.Invoke, iface.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Implementation, receiver.Methods.Single(m => m.Name == "Invoke"));
        methods.Add(f.Stage, provider.Methods.Single(m => m.Name == "Stage"));
        methods.Add(graph.FromFailure, provider.Methods.Single(m => m.Name == "FromFailure"));
        fields.Add(f.PairFields[0], pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.PairFields[1], pair.Fields.Single(x => x.Name == "Second"));
        fields.Add(graph.Completed, provider.Fields.Single(x => x.Name == "Completed"));
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, fragment);
        Program.Check(error == null, "production emitter accepts the complete return: " + error);
        Program.Check(!method.Body.Instructions.Any(i => i.Operand is FieldReference field && field.DeclaringType.FullName == pair.FullName),
            "emitted return has no access to the external private readonly pair fields");
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Callvirt && i.Operand is MethodReference m && m.Name == "Invoke") == 1,
            "emitted return has one actual interface callvirt");
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Ldsfld && i.Operand is FieldReference field && field.Name == "Completed") == 1,
            "the static branch reads its original complete value once");
        using var stream = new MemoryStream(); emitted.Write(stream);
        MethodInfo probe = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
        var actualReceiver = new PairRuntime.Receiver(); var actualPayload = new PairRuntime.Payload();
        int cases = 0;
        foreach (short token in new short[] { short.MinValue, 0, short.MaxValue })
        {
            PairRuntime.Provider.Reset(); PairRuntime.Receiver.Token = token;
            PairRuntime.Pair actual = Invoke(probe, actualReceiver, 0, actualPayload);
            Program.Check(ReferenceEquals(actual.Source, actualPayload) && actual.Token == token,
                "interface result source and all 16 payload bits survive the whole phi");
            Program.Check(PairRuntime.Provider.Events.SequenceEqual(new[] { "Stage:0", "Invoke:11" }),
                "argument producer and interface producer stay once and in order");
            cases++;
        }
        PairRuntime.Provider.Reset();
        PairRuntime.Pair failureResult = Invoke(probe, actualReceiver, 1, actualPayload);
        Program.Check(ReferenceEquals(failureResult.Source, actualPayload) && failureResult.Token == -301 &&
            PairRuntime.Provider.Events.SequenceEqual(new[] { "FromFailure:1" }), "exception-result branch keeps its own nonzero pair"); cases++;
        PairRuntime.Provider.Reset();
        PairRuntime.Pair completed = Invoke(probe, actualReceiver, 2, actualPayload);
        Program.Check(ReferenceEquals(completed.Source, PairRuntime.Provider.Completed.Source) && completed.Token == 73 &&
            PairRuntime.Provider.Events.SequenceEqual(new[] { "Stage:2" }), "static branch keeps the original value and preceding effect"); cases++;
        foreach (string point in new[] { "stage", "invoke", "failure" })
        {
            PairRuntime.Provider.Reset(); var exception = new InvalidOperationException(point);
            long selector = point == "failure" ? 1 : 0;
            if (point == "stage") PairRuntime.Provider.StageFailure = exception;
            if (point == "invoke") PairRuntime.Provider.InvokeFailure = exception;
            if (point == "failure") PairRuntime.Provider.FromFailureException = exception;
            Exception actual;
            try { Invoke(probe, actualReceiver, selector, actualPayload); throw new Exception("fixture expected an exception"); }
            catch (TargetInvocationException ex) when (ex.InnerException != null) { actual = ex.InnerException; }
            Program.Check(ReferenceEquals(actual, exception), "original " + point + " exception identity survives");
            string[] expected = point == "stage" ? ["Stage:0"] : point == "invoke" ? ["Stage:0", "Invoke:11"] : ["FromFailure:1"];
            Program.Check(PairRuntime.Provider.Events.SequenceEqual(expected), "failure does not execute a later producer or return assignment");
            cases++;
        }
        PairRuntime.Provider.Reset(); return cases;
    }
    private static PairRuntime.Pair Invoke(MethodInfo method, PairRuntime.Receiver receiver, long selector, PairRuntime.Payload payload) =>
        (PairRuntime.Pair)method.Invoke(null, [receiver, selector, payload])!;
}

namespace PairRuntime
{
    public sealed class Payload { }
    public readonly struct Pair
    {
        private readonly Payload First;
        private readonly short Second;
        public Pair(Payload source, short token) { First = source; Second = token; }
        public Payload Source => First;
        public short Token => Second;
    }
    public interface IReceiver { Pair Invoke(long number, Payload payload); }
    public sealed class Receiver : IReceiver
    {
        public static short Token;
        public Pair Invoke(long number, Payload payload)
        {
            Provider.Events.Add("Invoke:" + number);
            if (Provider.InvokeFailure != null) throw Provider.InvokeFailure;
            return new Pair(payload, Token);
        }
    }
    public static class Provider
    {
        public static readonly Pair Completed = new(new Payload(), 73);
        public static readonly List<string> Events = [];
        public static Exception? StageFailure, InvokeFailure, FromFailureException;
        public static long Stage(long number)
        {
            Events.Add("Stage:" + number);
            if (StageFailure != null) throw StageFailure;
            return number + 11;
        }
        public static Pair FromFailure(long number, Payload payload)
        {
            Events.Add("FromFailure:" + number);
            if (FromFailureException != null) throw FromFailureException;
            return new Pair(payload, -301);
        }
        public static void Reset() { Events.Clear(); StageFailure = InvokeFailure = FromFailureException = null; }
    }
}
