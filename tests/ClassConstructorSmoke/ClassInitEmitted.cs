using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Output;

internal sealed class ClassInitEmitted : IDisposable
{
    private readonly AssemblyDefinition _assembly;
    private readonly AssemblyDefinition _core = AssemblyDefinition.ReadAssembly(typeof(System.Runtime.CompilerServices.RuntimeHelpers).Assembly.Location);
    private readonly ExternalFrameworkReferences _framework = FrameworkReferenceCases.HostCatalog;
    private readonly Dictionary<string, string> _cases = [];

    internal ClassInitEmitted()
    {
        string name = "ClassConstructor_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
    }

    internal void Add(string mode, ClassInitFixture f, HMethod body)
    {
        ModuleDefinition module = _assembly.MainModule;
        string suffix = _cases.Count.ToString();
        var host = new TypeDefinition("Fixture", "Host" + suffix, Mono.Cecil.TypeAttributes.Public, module.TypeSystem.Object);
        var target = new TypeDefinition("Fixture", "Initialized" + suffix,
            Mono.Cecil.TypeAttributes.Public | (mode == "before-field-init" ? Mono.Cecil.TypeAttributes.BeforeFieldInit : 0),
            module.TypeSystem.Object);
        module.Types.Add(host); module.Types.Add(target); _cases[mode] = host.FullName;
        var trace = new FieldDefinition("Trace", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        var attempts = new FieldDefinition("Attempts", Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static, module.TypeSystem.Int32);
        host.Fields.Add(trace); host.Fields.Add(attempts);
        var probe = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
        host.Methods.Add(probe);
        var emitter = new AssemblyEmitter(f.Model, _framework);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        types[f.Owner] = host; types[f.Target] = target;
        types[f.ObjectRoot] = _core.MainModule.GetType("System.Object");
        types[f.RuntimeOwner] = _core.MainModule.GetType("System.Runtime.CompilerServices.RuntimeHelpers");
        types[f.Handle] = _core.MainModule.GetType("System.RuntimeTypeHandle");
        if (f.Model.FindType("System.Exception") is { } exception)
            types[exception] = _core.MainModule.GetType("System.Exception");
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        methods[f.Caller] = probe;
        if (mode != "stripped-method")
            methods[f.Run] = types[f.RuntimeOwner].Methods.Single(m => m.Name == "RunClassConstructor" && m.IsStatic &&
                m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.RuntimeTypeHandle");
        void Append(ILProcessor il, int digit)
        {
            il.Emit(OpCodes.Ldsfld, trace); il.Emit(OpCodes.Ldc_I4, 10); il.Emit(OpCodes.Mul);
            il.Emit(OpCodes.Ldc_I4, digit); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, trace);
        }
        foreach (MethodDef model in new[] { f.Before, f.After })
        {
            bool before = ReferenceEquals(model, f.Before);
            var method = new MethodDefinition(model.Name, Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static, module.TypeSystem.Void);
            host.Methods.Add(method); methods[model] = method;
            ILProcessor il = method.Body.GetILProcessor(); Append(il, before ? 1 : 3);
            if (mode == (before ? "before-throw" : "after-throw"))
            {
                il.Emit(OpCodes.Newobj, module.ImportReference(typeof(ArgumentException).GetConstructor(Type.EmptyTypes)!));
                il.Emit(OpCodes.Throw);
            }
            else il.Emit(OpCodes.Ret);
        }
        if (mode != "no-cctor")
        {
            var cctor = new MethodDefinition(".cctor", Mono.Cecil.MethodAttributes.Private | Mono.Cecil.MethodAttributes.Static |
                Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName, module.TypeSystem.Void);
            target.Methods.Add(cctor); ILProcessor il = cctor.Body.GetILProcessor();
            il.Emit(OpCodes.Ldsfld, attempts); il.Emit(OpCodes.Ldc_I4_1); il.Emit(OpCodes.Add); il.Emit(OpCodes.Stsfld, attempts);
            Append(il, 2);
            if (mode == "throwing")
            {
                il.Emit(OpCodes.Newobj, module.ImportReference(typeof(InvalidOperationException).GetConstructor(Type.EmptyTypes)!));
                il.Emit(OpCodes.Throw);
            }
            else il.Emit(OpCodes.Ret);
        }
        string? error = new BodyEmitter(emitter, f.Model).Emit(f.Caller, body);
        Program.Check(error == null, mode + ": production IL emitter accepts retained initialization: " + error);
        Instruction[] instructions = probe.Body.Instructions.ToArray();
        Instruction[] initializerCalls = instructions.Where(i => i.OpCode.Code == Code.Call &&
            i.Operand is MethodReference { Name: "RunClassConstructor" }).ToArray();
        Program.Check(initializerCalls.Length == (mode == "duplicate" ? 2 : 1) &&
            instructions.Count(i => i.OpCode.Code == Code.Ldtoken) == initializerCalls.Length,
            mode + ": every retained request emits an exact token and public runtime operation");
        int beforeAt = Array.FindIndex(instructions, i => i.OpCode.Code == Code.Call && i.Operand is MethodReference { Name: "Before" });
        int afterAt = Array.FindIndex(instructions, i => i.OpCode.Code == Code.Call && i.Operand is MethodReference { Name: "After" });
        Program.Check(initializerCalls.All(i => Array.IndexOf(instructions, i) > beforeAt && Array.IndexOf(instructions, i) < afterAt),
            mode + ": original observable effects still surround initialization");
        Program.Check(target.IsBeforeFieldInit == (mode == "before-field-init"), "fixture's BeforeFieldInit metadata is retained");
    }

    internal int Run()
    {
        using var bytes = new MemoryStream(); _assembly.Write(bytes);
        Assembly assembly = Assembly.Load(bytes.ToArray()); int runs = 0;
        foreach (var (mode, name) in _cases)
        {
            Type host = assembly.GetType(name, true)!; MethodInfo probe = host.GetMethod("Probe")!;
            for (int invocation = 0; invocation < 2; invocation++)
            {
                Exception? failure = null;
                try { probe.Invoke(null, null); }
                catch (TargetInvocationException e) { failure = e.InnerException; }
                runs++;
                Program.Check(mode switch
                {
                    "throwing" => failure is TypeInitializationException { InnerException: InvalidOperationException },
                    "before-throw" or "after-throw" => failure is ArgumentException,
                    _ => failure == null
                }, mode + ": original/cached initializer failure has the correct managed exception shape");
                int trace = (int)host.GetField("Trace")!.GetValue(null)!;
                int attempts = (int)host.GetField("Attempts")!.GetValue(null)!;
                int expected = mode switch
                {
                    "throwing" => invocation == 0 ? 12 : 121,
                    "before-throw" => invocation == 0 ? 1 : 11,
                    "no-cctor" => invocation == 0 ? 13 : 1313,
                    _ => invocation == 0 ? 123 : 12313
                };
                Program.Check(trace == expected, mode + ": initialization remains between prior and subsequent effects");
                Program.Check(attempts == (mode is "before-throw" or "no-cctor" ? 0 : 1),
                    mode + ": successful and throwing constructors both execute at most once");
            }
        }
        return runs;
    }

    public void Dispose() { _assembly.Dispose(); _core.Dispose(); }
}
