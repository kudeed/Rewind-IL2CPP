using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class OpaqueStructConstructionCases
{
    private static int _checks, _runtime;
    private static void Check(bool ok, string why)
    { _checks++; if (!ok) throw new InvalidOperationException(why); }

    internal static void Run()
    {
        foreach (var spec in new[]
        {
            (Name: "dead-frame", Live: false, Kind: "frame", Ctor: false, Throws: false),
            (Name: "dead-undefined-nested", Live: false, Kind: "undefined", Ctor: false, Throws: false),
            (Name: "dead-declared-local", Live: false, Kind: "declared-local", Ctor: false, Throws: false),
            (Name: "dead-nested-declared-local", Live: false, Kind: "declared-nested", Ctor: false, Throws: false),
            (Name: "live-frame-nested", Live: true, Kind: "frame", Ctor: false, Throws: true),
            (Name: "live-opaque-in-call", Live: true, Kind: "call-frame", Ctor: false, Throws: true),
            (Name: "dead-effectful-opaque", Live: false, Kind: "effect", Ctor: false, Throws: true),
            (Name: "explicit-constructor-unchanged", Live: false, Kind: "explicit", Ctor: true, Throws: true)
        })
        {
            var f = new StructFixture(spec.Live, spec.Kind);
            HExpr original = f.Value;
            StructFolding.Run(f.Body, f.Context.Analysis, f.Context.Pipeline);
            Check(Expressions(f.Body).OfType<HNewObject>().Count(n => ReferenceEquals(n.Constructor, f.Constructor)) == (spec.Ctor ? 1 : 0),
                spec.Name + ": no constructor synthesized from an unresolved argument");
            if (!spec.Ctor)
                Check(Expressions(f.Body).Any(x => ReferenceEquals(x, original)), spec.Name + ": original value retained before liveness cleanup");
            DeadStores.Run(f.Body);
            Check(Expressions(f.Body).OfType<HOpaque>().Any() == spec.Throws,
                spec.Name + ": dead pure store disappears, but live/observable unresolved work remains");
            if (spec.Kind == "explicit")
                Check(Expressions(f.Body).OfType<HNewObject>().Any(n => ReferenceEquals(n, f.Explicit)),
                    "the new gate never erases an original explicit constructor");
            MethodInfo method = Emit(f, spec.Ctor);
            ConstructorOpaqueRuntime.Hooks.Reset();
            if (spec.Throws)
            {
                Exception failure = Failure(method);
                Check(failure is NotSupportedException, spec.Name + ": unresolved execution still throws explicitly");
                Check(ConstructorOpaqueRuntime.Hooks.Events.SequenceEqual(spec.Kind == "effect"
                    ? new[] { "before", "token:7" } : new[] { "before" }),
                    spec.Name + ": original argument effects execute once and later effects stay after failure");
            }
            else
            {
                Check((int)method.Invoke(null, ["source", (short)7])! == 42, spec.Name + ": dead frame data is never evaluated");
                Check(ConstructorOpaqueRuntime.Hooks.Events.SequenceEqual(new[] { "before", "after" }),
                    spec.Name + ": surrounding effects retain order");
            }
            _runtime++;
        }

        foreach (string kind in new[] { "complete", "complete-call", "complete-conversion" })
        {
            var f = new StructFixture(true, kind);
            StructFolding.Run(f.Body, f.Context.Analysis, f.Context.Pipeline);
            Check(Expressions(f.Body).OfType<HNewObject>().Count(n => ReferenceEquals(n.Constructor, f.Constructor)) == 1,
                kind + ": complete arguments still synthesize one constructor");
            DeadStores.Run(f.Body);
            MethodInfo method = Emit(f, true);
            foreach (short token in new short[] { short.MinValue, 7, short.MaxValue })
            {
                string source = new string('x', 3);
                ConstructorOpaqueRuntime.Hooks.Reset();
                var result = (ConstructorOpaqueRuntime.Pair)method.Invoke(null, [source, token])!;
                Check(ReferenceEquals(result.First, source) && result.Second == token, kind + ": exact reference and scalar fields");
                Check(ConstructorOpaqueRuntime.Hooks.Events.SequenceEqual(kind == "complete-call"
                    ? new[] { "before", "token:" + token, "after" } : new[] { "before", "after" }),
                    kind + ": producer is not duplicated or moved");
                _runtime++;
            }
            if (kind != "complete-call") continue;
            foreach (string stage in new[] { "before", "token", "after" })
            {
                ConstructorOpaqueRuntime.Hooks.Reset();
                var expected = new InvalidOperationException(stage);
                ConstructorOpaqueRuntime.Hooks.FailAt = stage; ConstructorOpaqueRuntime.Hooks.Failure = expected;
                Check(ReferenceEquals(Failure(method), expected), stage + ": exact original exception object retained");
                Check(ConstructorOpaqueRuntime.Hooks.Events.SequenceEqual(stage switch
                {
                    "before" => new[] { "before" },
                    "token" => new[] { "before", "token:7" },
                    _ => new[] { "before", "token:7", "after" }
                }), stage + ": exception timing and call order retained");
                _runtime++;
            }
        }
        int argumentCases = ConstructorArgumentCases.Run();
        _checks += argumentCases;
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "opaque-struct-constructor-corrective", checks = _checks, runtime_cases = _runtime,
            unresolved_cases = 8, complete_cases = 3, argument_checks = argumentCases, native_models = 0
        }));
    }

    private static IEnumerable<HExpr> Expressions(HMethod method)
    {
        var result = new List<HExpr>();
        foreach (HStmt s in method.Blocks.SelectMany(b => b.Statements)) FinallyFolding.Visit(s, result.Add);
        return result;
    }

    private static Exception Failure(MethodInfo method)
    {
        try { method.Invoke(null, ["source", (short)7]); }
        catch (TargetInvocationException ex) when (ex.InnerException != null) { return ex.InnerException; }
        throw new InvalidOperationException("Expected original failure");
    }

    private sealed class StructFixture
    {
        internal readonly FixtureContext Context = new();
        internal readonly TypeDef Pair, Wrapper, Host, Hooks;
        internal readonly FieldDef First, Second, Task;
        internal readonly MethodDef Constructor, Caller, Before, Token, After;
        internal readonly HMethod Body;
        internal readonly HExpr Value;
        internal readonly HNewObject? Explicit;
        internal readonly bool Live;
        internal StructFixture(bool live, string kind)
        {
            Live = live;
            TypeSig shortType = Context.Model.Sigs.Primitive(Il2CppTypeEnum.I2),
                longType = Context.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Pair = Context.NewType("Pair", "ConstructorOpaqueRuntime");
            Wrapper = Context.NewType("Wrapper", "ConstructorOpaqueRuntime");
            Host = Context.NewType("Host", "Generated");
            Hooks = Context.NewType("Hooks", "ConstructorOpaqueRuntime");
            Pair.IsValueType = Wrapper.IsValueType = true;
            Pair.Flags = Wrapper.Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed;
            Pair.Sizes = Wrapper.Sizes = new RawTypeSizes(32, 16, 0, 0);
            First = new FieldDef { Index = 0, DeclaringType = Pair, Name = "First", Type = Context.String, Offset = 16, Attrs = 6 };
            Second = new FieldDef { Index = 1, DeclaringType = Pair, Name = "Second", Type = shortType, Offset = 24, Attrs = 6 };
            Task = new FieldDef { Index = 2, DeclaringType = Wrapper, Name = "Task", Type = Pair.Sig, Offset = 16, Attrs = 6 };
            Pair.Fields = [First, Second]; Wrapper.Fields = [Task];
            Constructor = new MethodDef
            {
                Index = 0, Name = ".ctor", DeclaringType = Pair, ReturnType = Context.Void,
                Flags = 6 | MethodDef.SpecialName | MethodDef.RtSpecialName, Slot = MethodDef.InvalidSlot,
                Parameters = [new() { Position = 0, Name = "source", Type = Context.String }, new() { Position = 1, Name = "token", Type = shortType }]
            };
            Pair.Methods = [Constructor];
            Caller = new MethodDef
            {
                Index = 1, Name = "Probe", DeclaringType = Host, ReturnType = live ? Pair.Sig : Context.Int,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
                Parameters = Constructor.Parameters
            };
            MethodDef Helper(int index, string name, TypeSig result, params ParamDef[] args) => new()
            { Index = index, Name = name, DeclaringType = Hooks, ReturnType = result, Parameters = args, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot };
            Before = Helper(2, "Before", Context.Void);
            Token = Helper(3, "Token", shortType, new ParamDef { Position = 0, Name = "token", Type = shortType });
            After = Helper(4, "After", Context.Void);
            Context.Model.Types = [Pair, Wrapper, Host, Hooks];
            Context.Model.Methods = [Constructor, Caller, Before, Token, After];
            Context.Model.Fields = [First, Second, Task];

            HExpr Arg(int index) => new HArg(index) { Type = Constructor.Parameters[index].Type };
            HExpr Field(HExpr owner, FieldDef field) => new HField
            { Object = owner, Field = field, DeclaringType = field.DeclaringType.Sig, Type = field.Type };
            var self = new HArg(-1) { Type = Pair.Sig };
            var constructorBody = new HMethod
            {
                Method = Constructor, Blocks = [new HBlock { Id = 0, Statements =
                    [new HAssign(Field(self, First), Arg(0)), new HAssign(Field(self, Second), Arg(1)), new HReturn(null)] }]
            };
            // This fixture isolates production constructor matching from native lifting.
            // The cached contract is exactly the two field writes implemented by the CLR Pair.
            Context.Pipeline.Kept.Constructors[((Constructor, ""), RecoveryCache.Whole)] = new RecoveryCache.Body(constructorBody, 0, false);
            Body = new HMethod { Method = Caller, Blocks = [new HBlock { Id = 0 }] };
            HVar local = Body.NewLocal(Wrapper.Sig, "awaiter");
            HExpr place = Field(new HLocal(local) { Type = Wrapper.Sig }, Task);
            HExpr Unknown(string name) => new HOpaque(name) { Type = longType };
            HExpr Narrow(HExpr operand) => new HConv(HConvKind.I2, operand) { Type = shortType };
            HExpr Producer(HExpr arg) => new HCall { Method = Token, Arguments = [arg], Type = shortType };
            Value = kind switch
            {
                "frame" or "explicit" => Narrow(new HBinary(HBinaryOp.Xor, Unknown("frame"), new HConst(0L, longType)) { Type = longType }),
                "undefined" => Narrow(new HBinary(HBinaryOp.Add, Unknown("undefined"), new HConst(1L, longType)) { Type = longType }),
                "call-frame" => Producer(Narrow(Unknown("frame"))),
                "effect" => new HOpaque("native_token", Producer(Arg(1))) { Type = shortType },
                "complete-call" => Producer(Arg(1)),
                "complete-conversion" => Narrow(new HConv(HConvKind.I8, Arg(1)) { Type = longType }),
                _ => Arg(1)
            };
            List<HStmt> s = Body.Blocks[0].Statements;
            HExpr source = Arg(0);
            if (kind is "declared-local" or "declared-nested")
            {
                HVar raw = Body.NewLocal(longType, "rawReferenceBits");
                s.Add(new HAssign(new HLocal(raw) { Type = longType }, new HConst(123L, longType)));
                HExpr mismatched = new HLocal(raw) { Type = Context.String };
                source = kind == "declared-local" ? mismatched :
                    new HSelect(new HConst(true, Context.Bool), mismatched, source) { Type = Context.String };
            }
            s.Add(new HEval(new HCall { Method = Before, Type = Context.Void }));
            if (kind == "explicit")
            {
                Explicit = new HNewObject { Constructor = Constructor, Arguments = [Arg(0), Value], Type = Pair.Sig };
                s.Add(new HAssign(place, Explicit));
            }
            else
            {
                s.Add(new HAssign(Field(place, First), source));
                s.Add(new HAssign(Field(place, Second), Value));
            }
            s.Add(new HEval(new HCall { Method = After, Type = Context.Void }));
            s.Add(new HReturn(live ? place : new HConst(42, Context.Int)));
        }
    }

    private static MethodInfo Emit(StructFixture f, bool constructor)
    {
        string name = "OpaqueStruct_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(ConstructorOpaqueRuntime.Pair).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("Generated", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            f.Live ? module.ImportReference(typeof(ConstructorOpaqueRuntime.Pair)) : module.TypeSystem.Int32);
        method.Parameters.Add(new ParameterDefinition("source", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String));
        method.Parameters.Add(new ParameterDefinition("token", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int16));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Context.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Program.Private)!.GetValue(emitter)!;
        TypeDefinition pair = source.MainModule.GetType("ConstructorOpaqueRuntime.Pair"),
            wrapper = source.MainModule.GetType("ConstructorOpaqueRuntime.Wrapper"),
            hooks = source.MainModule.GetType("ConstructorOpaqueRuntime.Hooks");
        types.Add(f.Host, host); types.Add(f.Pair, pair); types.Add(f.Wrapper, wrapper); types.Add(f.Hooks, hooks);
        methods.Add(f.Caller, method); methods.Add(f.Constructor, pair.Methods.Single(m => m.Name == ".ctor"));
        methods.Add(f.Before, hooks.Methods.Single(m => m.Name == "Before"));
        methods.Add(f.Token, hooks.Methods.Single(m => m.Name == "Token"));
        methods.Add(f.After, hooks.Methods.Single(m => m.Name == "After"));
        fields.Add(f.First, pair.Fields.Single(x => x.Name == "First"));
        fields.Add(f.Second, pair.Fields.Single(x => x.Name == "Second"));
        fields.Add(f.Task, wrapper.Fields.Single(x => x.Name == "Task"));
        TypeDef exception = f.Context.NewType("NotSupportedException", "System", true);
        var ctor = new MethodDef
        {
            Name = ".ctor", DeclaringType = exception, ReturnType = f.Context.Void, Flags = 6,
            Slot = MethodDef.InvalidSlot, Parameters = [new() { Position = 0, Name = "message", Type = f.Context.String }]
        };
        exception.Methods = [ctor];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(f.Context.Model)!;
        names.Add(exception.FullName, exception);
        TypeDef objectRoot = f.Context.NewType("Object", "System", true);
        names.Add(objectRoot.FullName, objectRoot);
        types.Add(objectRoot, core.MainModule.GetType("System.Object"));
        TypeDefinition realException = core.MainModule.GetType("System.NotSupportedException");
        types.Add(exception, realException);
        methods.Add(ctor, realException.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 &&
            m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
        string? error = new BodyEmitter(emitter, f.Context.Model).Emit(f.Caller, f.Body);
        Check(error == null, "production BodyEmitter accepts corrective HIR: " + error);
        Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Newobj && i.Operand is MethodReference m &&
            m.DeclaringType.FullName == pair.FullName) == (constructor ? 1 : 0), "actual IL constructor count");
        using var stream = new MemoryStream(); assembly.Write(stream);
        return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Generated.Host", true)!.GetMethod("Probe")!;
    }
}

namespace ConstructorOpaqueRuntime
{
    public struct Pair
    {
        public string First;
        public short Second;
        public Pair(string source, short token) { First = source; Second = token; }
    }
    public struct Wrapper { public Pair Task; }
    public static class Hooks
    {
        public static readonly List<string> Events = [];
        public static string? FailAt;
        public static Exception? Failure;
        public static void Reset() { Events.Clear(); FailAt = null; Failure = null; }
        private static void Hit(string stage, string text)
        { Events.Add(text); if (FailAt == stage) throw Failure!; }
        public static void Before() => Hit("before", "before");
        public static short Token(short value) { Hit("token", "token:" + value); return value; }
        public static void After() => Hit("after", "after");
    }
}
