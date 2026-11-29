using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class PartsStructConstructionCases
{
    private static int _checks, _runtime;
    private static void Check(bool ok, string why)
    { _checks++; if (!ok) throw new InvalidOperationException(why); }

    internal static void Run()
    {
        string[] routes = ["parts", "inline-readonly", "inline-cleared"];
        string[] kinds = ["foreign-internal", "foreign-private", "hidden-owner", "false-local",
            "false-arg", "nested-mismatch", "nested-opaque", "public", "same-assembly", "narrow"];
        foreach (string route in routes)
            foreach (string kind in kinds)
            {
                var fixture = new Fixture(route, kind, live: true);
                RunChain(fixture);
            }

        foreach (string route in routes)
        {
            // A readonly struct's public constructor is the only operation that writes its
            // fields in these emitted positive cases. The actual imported CLR fields are readonly.
            var complete = new Fixture(route, "public", live: true);
            RunChain(complete);
            MethodInfo method = Emit(complete, constructor: true);
            foreach (short token in new short[] { short.MinValue, 7, short.MaxValue })
            {
                string source = new string('s', 4);
                ConstructorPartsRuntime.Hooks.Reset();
                var pair = (ConstructorPartsRuntime.Pair)method.Invoke(null, [source, token])!;
                Check(ReferenceEquals(pair.Source, source) && pair.Token == token, route + ": actual IL preserves reference and scalar");
                Check(ConstructorPartsRuntime.Hooks.Events.SequenceEqual(new[] { "before", "after" }), route + ": surrounding calls keep order");
                _runtime++;
            }
            var narrowed = new Fixture(route, "narrow", live: true);
            RunChain(narrowed);
            method = Emit(narrowed, constructor: true);
            ConstructorPartsRuntime.Hooks.Reset();
            var narrowResult = (ConstructorPartsRuntime.Pair)method.Invoke(null, ["source", short.MinValue])!;
            Check(narrowResult.Token == short.MinValue, route + ": explicit numeric narrowing stays valid through the later pass");
            Check(ConstructorPartsRuntime.Hooks.Events.SequenceEqual(new[] { "before", "after" }), route + ": narrowing does not move calls");
            _runtime++;

            foreach (string kind in new[] { "false-local", "nested-opaque" })
            {
                var dead = new Fixture(route, kind, live: false);
                RunChain(dead);
                DeadStores.Run(dead.Body);
                Check(ConstructorCount(dead) == 0, route + "/" + kind + ": liveness does not retain a synthesized constructor");
                Check(!Expressions(dead.Body).OfType<HOpaque>().Any(), route + "/" + kind + ": original dead opaque data stays dead");
                if (dead.Raw != null)
                    Check(!Expressions(dead.Body).OfType<HLocal>().Any(l => ReferenceEquals(l.Variable, dead.Raw)),
                        route + "/" + kind + ": no raw integer local is newly read");
                method = Emit(dead, constructor: false);
                ConstructorPartsRuntime.Hooks.Reset();
                Check((int)method.Invoke(null, ["source", (short)7])! == 42, route + "/" + kind + ": emitted dead stores neither throw nor read invalid data");
                Check(ConstructorPartsRuntime.Hooks.Events.SequenceEqual(new[] { "before", "after" }), route + "/" + kind + ": original calls still execute");
                _runtime++;
            }
        }

        foreach (string route in routes)
        {
            var copy = new Fixture(route, "foreign-internal", live: true);
            copy.UseWholeCopy();
            StructFolding.Run(copy.Body, copy.Context.Analysis, copy.Context.Pipeline);
            new InlineFolding(copy.Context.Pipeline, copy.Context.Analysis).Run(copy.Body);
            StructFromParts.Run(copy.Body, copy.Context.Analysis, copy.Context.Pipeline);
            Check(ConstructorCount(copy) == 0, route + ": inaccessible constructor does not block an existing whole copy");
            Check(Expressions(copy.Body).OfType<HArg>().Any(a => a.Index == 2), route + ": copy retains its original whole source");
        }

        foreach (bool explicitCall in new[] { false, true })
        {
            var original = new Fixture("inline-readonly", "foreign-internal", live: true);
            HExpr expression = original.UseExplicitConstructor(explicitCall);
            StructFolding.Run(original.Body, original.Context.Analysis, original.Context.Pipeline);
            new InlineFolding(original.Context.Pipeline, original.Context.Analysis).Run(original.Body);
            StructFromParts.Run(original.Body, original.Context.Analysis, original.Context.Pipeline);
            Check(Expressions(original.Body).Any(e => ReferenceEquals(e, expression)),
                "an original explicit " + (explicitCall ? "constructor call" : "newobj") + " is not governed by the summary synthesis gate");
        }
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "parts-and-flow-constructor-corrective", checks = _checks, runtime_cases = _runtime,
            structural_routes = routes.Length, argument_and_access_cases = routes.Length * kinds.Length,
            native_models = 0, old_opaque_group_reexecuted = false
        }));
    }

    private static void RunChain(Fixture f)
    {
        bool allowed = f.Kind is "public" or "same-assembly" or "narrow";
        int originalStores = StoreCount(f);
        Check(originalStores == 2, f.Label + ": fixture starts with the original field stores");
        if (f.Route != "inline-cleared")
        {
            // These are actual production passes in their existing order. Rejected cases
            // have a single-block ConstructorBody, so the preceding C2 guard is exercised.
            // Positive cases expose only a multi-block CoreBody, forcing a later path.
            StructFolding.Run(f.Body, f.Context.Analysis, f.Context.Pipeline);
            Check(ConstructorCount(f) == 0, f.Label + ": the earlier pass cannot mask later-pass coverage");
        }
        // Cleared-flow cases enter this production stage directly, preserving the explicit
        // clear that distinguishes Constructors from the readonly StructWrittenWhole path.
        new InlineFolding(f.Context.Pipeline, f.Context.Analysis).Run(f.Body);
        Check(ConstructorCount(f) == (allowed && f.Route != "parts" ? 1 : 0),
            f.Label + ": the actual inline flow route accepts only accessible declared arguments");
        StructFromParts.Run(f.Body, f.Context.Analysis, f.Context.Pipeline);
        Check(ConstructorCount(f) == (allowed ? 1 : 0), f.Label + ": the later parts pass cannot revive a rejected constructor");
        if (!allowed)
        {
            // FieldForwarding/MergedInlineArguments may perform independent rewrites.
            // Check the relevant stores and producers, not an unrelated whole-HIR freeze.
            Check(StoreCount(f) == originalStores, f.Label + ": rejected synthesis retains the original field writes");
            Check(!Expressions(f.Body).OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.Constructor)),
                f.Label + ": no implicit constructor call replaces the stores either");
            if (f.Raw != null)
                Check(Expressions(f.Body).OfType<HLocal>().Any(l => ReferenceEquals(l.Variable, f.Raw)),
                    f.Label + ": the original raw producer remains for existing liveness checks");
            if (f.Kind == "nested-opaque")
                Check(Expressions(f.Body).OfType<HOpaque>().Any(o => o.Text == "frame"), f.Label + ": a live unresolved operand is preserved");
        }
        Check(f.Context.Pipeline.NothingUnderWay, f.Label + ": no recovery was left underway");
    }

    private static int StoreCount(Fixture f) => f.Body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Count(a =>
        a.Target is HField field && (ReferenceEquals(field.Field, f.Source) || ReferenceEquals(field.Field, f.Token)));
    private static int ConstructorCount(Fixture f) =>
        Expressions(f.Body).OfType<HNewObject>().Count(n => ReferenceEquals(n.Constructor, f.Constructor));
    private static IEnumerable<HExpr> Expressions(HMethod method)
    {
        var result = new List<HExpr>();
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements)) FinallyFolding.Visit(statement, result.Add);
        return result;
    }

    private sealed class Fixture
    {
        internal readonly FixtureContext Context = new();
        internal readonly string Route, Kind;
        internal string Label => Route + "/" + Kind;
        internal readonly bool Live;
        internal readonly TypeDef Pair, Wrapper, Host, Hooks;
        internal readonly FieldDef Source, Token, Task;
        internal readonly MethodDef Constructor, Caller, Before, After;
        internal readonly HMethod Body;
        internal readonly HExpr Place;
        internal HVar? Raw;
        private readonly TypeSig _short, _long;

        internal Fixture(string route, string kind, bool live)
        {
            Route = route; Kind = kind; Live = live;
            _short = Context.Model.Sigs.Primitive(Il2CppTypeEnum.I2); _long = Context.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Pair = Context.NewType("Pair", "ConstructorPartsRuntime");
            Wrapper = Context.NewType("Wrapper", "ConstructorPartsRuntime");
            Host = Context.NewType("Host", "GeneratedParts");
            Hooks = Context.NewType("Hooks", "ConstructorPartsRuntime");
            Pair.IsValueType = Wrapper.IsValueType = true;
            Pair.Flags = Wrapper.Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed;
            Pair.Sizes = Wrapper.Sizes = new RawTypeSizes(32, 16, 0, 0);
            Source = new FieldDef { Index = 0, DeclaringType = Pair, Name = "Source", Type = Context.String, Offset = 16, Attrs = 6 | FieldDef.InitOnly };
            Token = new FieldDef { Index = 1, DeclaringType = Pair, Name = "Token", Type = _short, Offset = 24, Attrs = 6 | FieldDef.InitOnly };
            Task = new FieldDef { Index = 2, DeclaringType = Wrapper, Name = "Task", Type = Pair.Sig, Offset = 16, Attrs = 6 };
            Pair.Fields = [Source, Token]; Wrapper.Fields = [Task];
            Constructor = new MethodDef
            {
                Index = 0, Address = 0x1000, Name = ".ctor", DeclaringType = Pair, ReturnType = Context.Void,
                Flags = 6 | MethodDef.SpecialName | MethodDef.RtSpecialName, Slot = MethodDef.InvalidSlot,
                Parameters = [new() { Position = 0, Type = Context.String }, new() { Position = 1, Type = _short }]
            };
            Pair.Methods = [Constructor];
            Caller = new MethodDef
            {
                Index = 1, Name = "Probe", DeclaringType = Host, ReturnType = live ? Pair.Sig : Context.Int,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
                Parameters = [new() { Position = 0, Type = Context.String }, new() { Position = 1, Type = _short }]
            };
            Before = new MethodDef { Index = 2, Name = "Before", DeclaringType = Hooks, ReturnType = Context.Void, Flags = 6 | MethodDef.Static };
            After = new MethodDef { Index = 3, Name = "After", DeclaringType = Hooks, ReturnType = Context.Void, Flags = 6 | MethodDef.Static };
            Context.Model.Types = [Pair, Wrapper, Host, Hooks];
            Context.Model.Methods = [Constructor, Caller, Before, After]; Context.Model.Fields = [Source, Token, Task];
            if (kind is "foreign-internal" or "same-assembly")
                Constructor.Flags = (ushort)((Constructor.Flags & ~MethodDef.AccessMask) | 3);
            if (kind == "foreign-private") Constructor.Flags = (ushort)((Constructor.Flags & ~MethodDef.AccessMask) | 1);
            if (kind == "same-assembly") Pair.Assembly = Host.Assembly;
            if (kind == "hidden-owner") Pair.Flags &= ~TypeDef.VisibilityMask;

            var self = new HArg(-1) { Type = Pair.Sig };
            var finish = new HBlock { Id = 1, Statements = [new HAssign(Field(self, Token), Arg(1)), new HReturn(null)] };
            var flow = new HMethod { Method = Constructor, Blocks =
                [new HBlock { Id = 0, Statements = [new HAssign(Field(self, Source), Arg(0)), new HJump(finish)] }, finish] };
            var single = new HMethod { Method = Constructor, Blocks =
                [new HBlock { Id = 0, Statements = [new HAssign(Field(self, Source), Arg(0)),
                    new HAssign(Field(self, Token), Arg(1)), new HReturn(null)] }] };
            bool allowed = kind is "public" or "same-assembly" or "narrow";
            Context.Pipeline.Kept.Constructors[((Constructor, ""), RecoveryCache.Whole)] =
                new RecoveryCache.Body(allowed ? flow : single, 0, false);
            Context.Pipeline.Kept.Methods[(Constructor, RecoveryCache.Whole)] = new RecoveryCache.Body(flow, 0, false);
            // Use the production flow-template builder and cache protocol. No native model
            // is loaded and no fabricated template shape bypasses MakeFlow's checks.
            object? template = typeof(InlineFolding).GetMethod("MakeFlow", BindingFlags.Static | BindingFlags.NonPublic)!
                .Invoke(null, [Constructor, flow]);
            Check(template != null, Label + ": production MakeFlow accepts the exact two-field constructor contract");
            Context.Pipeline.Kept.Templates[Constructor] = template;
            Body = new HMethod { Method = Caller, Blocks = [new HBlock { Id = 0 }] };
            Place = route == "parts"
                ? Field(Local(Body.NewLocal(Wrapper.Sig, "destination")), Task)
                : Local(Body.NewLocal(Pair.Sig, "destination"));
            HExpr source = Arg(0), token = Arg(1);
            var statements = Body.Blocks[0].Statements;
            if (kind is "false-local" or "nested-mismatch")
            {
                Raw = Body.NewLocal(_long, "rawReference");
                statements.Add(new HAssign(Local(Raw), new HConst(123L, _long)));
                HExpr mismatch = Local(Raw, Context.String);
                source = kind == "false-local" ? mismatch :
                    new HSelect(new HConst(true, Context.Bool), mismatch, source) { Type = Context.String };
            }
            if (kind == "false-arg") Caller.Parameters[0].Type = _long;
            if (kind == "nested-opaque")
                token = new HConv(HConvKind.I2, new HBinary(HBinaryOp.Xor,
                    new HOpaque("frame") { Type = _long }, new HConst(0L, _long)) { Type = _long }) { Type = _short };
            if (kind == "narrow")
                token = new HConv(HConvKind.I2, new HConv(HConvKind.I8, Arg(1)) { Type = _long }) { Type = _short };
            statements.Add(new HEval(new HCall { Method = Before, Type = Context.Void }));
            if (route == "inline-cleared")
                statements.Add(new HAssign(Place, new HTypeExpr(HTypeOp.Default, Pair.Sig, null) { Type = Pair.Sig }));
            statements.Add(new HAssign(Field(Place, Source), source));
            statements.Add(new HAssign(Field(Place, Token), token));
            statements.Add(new HEval(new HCall { Method = After, Type = Context.Void }));
            statements.Add(new HReturn(live ? Place : new HConst(42, Context.Int)));
        }

        private HExpr Arg(int index) => new HArg(index) { Type = Constructor.Parameters[index].Type };
        private static HExpr Local(HVar variable, TypeSig? annotation = null) => new HLocal(variable) { Type = annotation ?? variable.Type };
        private static HExpr Field(HExpr owner, FieldDef field) => new HField
        { Object = owner, Field = field, DeclaringType = field.DeclaringType.Sig, Type = field.Type };

        internal void UseWholeCopy()
        {
            Caller.Parameters = [.. Caller.Parameters, new ParamDef { Position = 2, Type = Pair.Sig }];
            HExpr from = new HArg(2) { Type = Pair.Sig };
            Body.Blocks[0].Statements =
                [new HAssign(Field(Place, Source), Field(from, Source)),
                 new HAssign(Field(Place, Token), Field(from, Token)), new HReturn(Place)];
        }

        internal HExpr UseExplicitConstructor(bool call)
        {
            HExpr expression = call
                ? new HCall { Method = Constructor, This = Place, Arguments = [Arg(0), Arg(1)], Type = Context.Void }
                : new HNewObject { Constructor = Constructor, Arguments = [Arg(0), Arg(1)], Type = Pair.Sig };
            Body.Blocks[0].Statements =
                [call ? new HEval(expression) : new HAssign(Place, expression), new HReturn(Place)];
            return expression;
        }
    }

    private static MethodInfo Emit(Fixture f, bool constructor)
    {
        Check(f.Kind is "public" or "narrow" or "false-local" or "nested-opaque", "CLR fixture only uses the exact public runtime constructor contract");
        string name = "PartsStruct_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(ConstructorPartsRuntime.Pair).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("GeneratedParts", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method = new MethodDefinition("Probe", Mono.Cecil.MethodAttributes.Public | Mono.Cecil.MethodAttributes.Static,
            f.Live ? module.ImportReference(typeof(ConstructorPartsRuntime.Pair)) : module.TypeSystem.Int32);
        method.Parameters.Add(new ParameterDefinition("source", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String));
        method.Parameters.Add(new ParameterDefinition("token", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int16));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Context.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Program.Private)!.GetValue(emitter)!;
        TypeDefinition pair = source.MainModule.GetType("ConstructorPartsRuntime.Pair"),
            wrapper = source.MainModule.GetType("ConstructorPartsRuntime.Wrapper"),
            hooks = source.MainModule.GetType("ConstructorPartsRuntime.Hooks");
        Check(pair.Fields.Where(x => !x.IsStatic).All(x => x.IsInitOnly), "the CLR positive payload really has readonly fields");
        types.Add(f.Host, host); types.Add(f.Pair, pair); types.Add(f.Wrapper, wrapper); types.Add(f.Hooks, hooks);
        methods.Add(f.Caller, method); methods.Add(f.Constructor, pair.Methods.Single(m => m.Name == ".ctor"));
        methods.Add(f.Before, hooks.Methods.Single(m => m.Name == "Before")); methods.Add(f.After, hooks.Methods.Single(m => m.Name == "After"));
        fields.Add(f.Source, pair.Fields.Single(x => x.Name == "Source"));
        fields.Add(f.Token, pair.Fields.Single(x => x.Name == "Token"));
        fields.Add(f.Task, wrapper.Fields.Single(x => x.Name == "Task"));
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(f.Context.Model)!;
        TypeDef objectRoot = f.Context.NewType("Object", "System", true);
        names.Add(objectRoot.FullName, objectRoot); types.Add(objectRoot, core.MainModule.GetType("System.Object"));
        TypeDef exception = f.Context.NewType("NotSupportedException", "System", true);
        var ctor = new MethodDef { Name = ".ctor", DeclaringType = exception, ReturnType = f.Context.Void, Flags = 6,
            Slot = MethodDef.InvalidSlot, Parameters = [new() { Position = 0, Type = f.Context.String }] };
        exception.Methods = [ctor]; names.Add(exception.FullName, exception);
        TypeDefinition realException = core.MainModule.GetType("System.NotSupportedException");
        types.Add(exception, realException);
        methods.Add(ctor, realException.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 &&
            m.Parameters[0].ParameterType.MetadataType == MetadataType.String));
        string? error = new BodyEmitter(emitter, f.Context.Model).Emit(f.Caller, f.Body);
        Check(error == null, f.Label + ": production BodyEmitter accepts final HIR: " + error);
        Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Newobj && i.Operand is MethodReference m &&
            m.DeclaringType.FullName == pair.FullName) == (constructor ? 1 : 0), f.Label + ": actual IL contains exactly the expected constructor calls");
        using var stream = new MemoryStream(); assembly.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType("GeneratedParts.Host", true)!.GetMethod("Probe")!;
    }
}

namespace ConstructorPartsRuntime
{
    public readonly struct Pair
    {
        public readonly string Source;
        public readonly short Token;
        public Pair(string source, short token) { Source = source; Token = token; }
    }
    public struct Wrapper { public Pair Task; }
    public static class Hooks
    {
        public static readonly List<string> Events = [];
        public static void Reset() => Events.Clear();
        public static void Before() => Events.Add("before");
        public static void After() => Events.Add("after");
    }
}
