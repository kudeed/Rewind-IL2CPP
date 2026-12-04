using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using RuntimeEffects = FactoryStructRuntime.Effects;
using RuntimeToken = FactoryStructRuntime.Token;

internal static class EffectfulStructConstructorCases
{
    private static int _checks, _positive, _negative, _runtime;
    private static readonly string[] Names =
    [
        "StateLoading.InstantiateScene", "StateLoading.CreateContainer",
        "StateLoading.CreateVehicle", "StateLoading.SetupContext", "StateLoading.FinalizeScene"
    ];
    private static void Check(bool ok, string message)
    {
        _checks++;
        if (!ok) throw new InvalidOperationException(message);
    }

    internal static void Run()
    {
        foreach (bool templateLocalCommit in new[] { false, true })
        {
            foreach (string source in new[] { "argument", "literal", "null", "local" })
            {
                var fixture = new Fixture(source, localCommit: templateLocalCommit);
                Accept(fixture);
                var emitted = Emit(fixture);
                string? supplied = source == "null" ? null : "dynamic-name";
                string? actualName = source == "literal" ? "literal-name" : supplied;
                RuntimeEffects.Reset();
                RuntimeToken expected = RuntimeEffects.Reference(actualName, false);
                string[] trace = RuntimeEffects.Trace.ToArray();
                RuntimeEffects.Reset();
                var actual = (RuntimeToken)emitted.Probe!.Invoke(null, [supplied])!;
                Check(actual.Value == expected.Value && RuntimeEffects.Calls == 1, source + ": complete emitted method returns the original handle once");
                Check(RuntimeEffects.Trace.SequenceEqual(trace), source + ": exact original before/factory/after order");
                _runtime++;
                RuntimeEffects.Reset(1);
                Exception failure = RuntimeEffects.Failure!;
                Check(ReferenceEquals(InvokeFailure(emitted.Probe!, supplied), failure), source + ": exact producer exception object");
                Check(RuntimeEffects.Trace.SequenceEqual(new[] { "before", "make:" + (actualName ?? "<null>") }) &&
                    RuntimeEffects.Calls == 1, source + ": failing producer is once and later effects do not execute");
                _runtime++;
            }

            // Native AddressTaken is true in all five original locals. Only an actual
            // HIR address escape refuses; the native flag alone must not hide the rule.
            var protectedFixture = new Fixture("argument", protect: true, localCommit: templateLocalCommit);
            Accept(protectedFixture);
            var protectedMethod = Emit(protectedFixture).Probe!;
            foreach (int fail in new[] { 0, 1, 2 })
            {
                RuntimeEffects.Reset(fail);
                Exception? expectedError = null;
                RuntimeToken expected = default;
                try { expected = RuntimeEffects.Reference("replacement", true); }
                catch (Exception e) { expectedError = e; }
                string[] expectedTrace = RuntimeEffects.Trace.ToArray();
                RuntimeEffects.Reset(fail);
                Exception failure = RuntimeEffects.Failure!;
                if (expectedError != null)
                    Check(ReferenceEquals(InvokeFailure(protectedMethod, "replacement"), failure), "seed failure remains before the original try region");
                else
                {
                    var actual = (RuntimeToken)protectedMethod.Invoke(null, ["replacement"])!;
                    Check(actual.Value == expected.Value, "a throwing replacement retains the preexisting whole value");
                    Check((fail == 2) == ReferenceEquals(RuntimeEffects.CaughtException, failure),
                        "the original catch receives the exact factory exception");
                }
                Check(RuntimeEffects.Trace.SequenceEqual(expectedTrace), "protected caller keeps original call/store/exception order");
                _runtime++;
            }

            foreach (int fail in new[] { 0, 1, 3, 5 })
            {
                var five = new Fixture("five", localCommit: templateLocalCommit);
                Accept(five);
                var emitted = Emit(five);
                RuntimeEffects.Reset(fail);
                try { RuntimeEffects.ReferenceFive(Names); }
                catch (InvalidOperationException) when (fail != 0) { }
                string[] trace = RuntimeEffects.Trace.ToArray();
                nint[] stored = RuntimeEffects.Stored.ToArray();
                RuntimeEffects.Reset(fail);
                Exception failure = RuntimeEffects.Failure!;
                try
                {
                    System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(emitted.Host.TypeHandle);
                    Check(fail == 0, "a selected initializer factory failure must be observed");
                }
                catch (TypeInitializationException error) when (fail != 0)
                {
                    Check(ReferenceEquals(error.InnerException, failure), "first static initialization preserves the factory exception");
                }
                Check(RuntimeEffects.Trace.SequenceEqual(trace) && RuntimeEffects.Stored.SequenceEqual(stored),
                    "five independent factory calls and static writes retain their exact order");
                Check(RuntimeEffects.Calls == (fail == 0 ? 5 : fail), "the five-site initializer neither drops nor duplicates a factory call");
                if (fail == 0)
                    for (int i = 0; i < 5; i++)
                        Check(((RuntimeToken)emitted.Host.GetField("Marker" + i)!.GetValue(null)!).Value == stored[i],
                            "actual emitted static marker field " + i + " holds its corresponding handle");
                int before = RuntimeEffects.Trace.Count;
                try { System.Runtime.CompilerServices.RuntimeHelpers.RunClassConstructor(emitted.Host.TypeHandle); }
                catch (TypeInitializationException) when (fail != 0) { }
                Check(RuntimeEffects.Trace.Count == before, "CLR first-initialization or failed-initialization state is preserved");
                _runtime++;
            }
        }

        void RejectOne(string name, Action<Fixture> mutate, bool localCommit)
        {
            var f = new Fixture("argument", localCommit: localCommit);
            name += localCommit ? " [local-to-this]" : " [direct-this]";
            mutate(f);
            HBlock[] blocks = f.Body.Blocks.ToArray();
            HStmt[][] statements = blocks.Select(b => b.Statements.ToArray()).ToArray();
            string[] notes = f.Body.Notes.ToArray();
            StructFolding.Run(f.Body, f.Context.Analysis, f.Context.Pipeline);
            Check(Creations(f.Body).Count == 0, name + ": no unproved constructor");
            Check(f.Body.Blocks.SequenceEqual(blocks) && blocks.Select((b, i) =>
                b.Statements.SequenceEqual(statements[i])).All(x => x), name + ": rejection is atomic");
            Check(f.Body.Notes.SequenceEqual(notes), name + ": no success note for a refused proof");
            _negative++;
        }
        void Reject(string name, Action<Fixture> mutate)
        {
            RejectOne(name, mutate, false);
            RejectOne(name, mutate, true);
        }
        void RejectLocal(string name, Action<Fixture> mutate) => RejectOne(name, mutate, true);
        Reject("category changed", f => f.Actual.Arguments[1] = new HConst(2, f.UShort));
        Reject("flags changed", f => f.Actual.Arguments[2] = new HConst(2, f.Flags.Sig));
        Reject("metadata count changed", f => f.Actual.Arguments[3] = new HConst(1, f.Context.Int));
        Reject("constant declared type changed", f => f.Actual.Arguments[1].Type = f.Context.Int);
        Reject("enum literal has arbitrary integer declaration", f => f.Actual.Arguments[2].Type = f.UShort);
        Reject("matching but out-of-range enum", f =>
        {
            f.Actual.Arguments[2] = new HConst(65536, f.Flags.Sig);
            f.Formula.Arguments[2] = new HConst(65536, f.Flags.Sig);
        });
        Reject("wrong exact callee", f => f.Actual.Method = f.OtherFactory());
        Reject("virtual factory call", f => f.Actual.Virtual = true);
        Reject("factory receiver", f => f.Actual.This = new HConst(null, f.Context.Object));
        Reject("constrained factory", f => f.Actual.Constrained = f.Token.Sig);
        Reject("generic method arguments", f => f.Actual.MethodArguments = [f.Context.String]);
        Reject("callee alternatives", f => f.Actual.Alternatives.Add(f.Factory));
        Reject("receiver-independent permission", f => f.Actual.ReceiverIndependentTarget = f.Factory);
        Reject("foreign declaring annotation", f => f.Actual.DeclaringType = f.Host.Sig);
        Reject("factory return annotation", f => f.Actual.Type = f.Context.Int);
        Reject("factory declared return type", f => f.Factory.ReturnType = f.Context.Int);
        Reject("missing factory argument", f => f.Actual.Arguments = f.Actual.Arguments[..3]);
        Reject("private constructor", f => f.Constructor.Flags = (ushort)((f.Constructor.Flags & ~MethodDef.AccessMask) | 1));
        Reject("constructor belongs to another owner", f => f.Constructor.DeclaringType = f.Host);
        Reject("constructor has nonvoid signature", f => f.Constructor.ReturnType = f.NativeInt);
        Reject("unnameable owner", f => f.Token.Flags &= ~TypeDef.VisibilityMask);
        Reject("unproved type initializer", f => f.Token.HasStaticConstructor = true);
        Reject("byref-like value", f => f.Token.IsByRefLike = true);
        Reject("non-readonly field", f => f.Handle.Attrs &= unchecked((ushort)~FieldDef.InitOnly));
        Reject("incomplete two-field value", f =>
            f.Token.Fields = [f.Handle, new FieldDef { Index = 99, Name = "Other", DeclaringType = f.Token, Type = f.NativeInt, Offset = 24 }]);
        Reject("padded complete value", f => f.Token.Sizes = new RawTypeSizes(32, 16, 0, 0));
        Reject("false local annotation", f => f.Place.Type = f.Context.Object);
        Reject("false declared name argument", f => f.Caller.Parameters[0].Type = f.Context.Int);
        Reject("false declared name local", f =>
        {
            var raw = f.Body.NewLocal(f.NativeInt, "raw");
            f.Actual.Arguments[0] = new HLocal(raw) { Type = f.Context.String };
        });
        Reject("opaque argument", f => f.Actual.Arguments[0] = new HOpaque("unknown-name") { Type = f.Context.String });
        Reject("nested argument effect", f => f.Actual.Arguments[0] =
            new HCall { Method = new MethodDef { Name = "Name", DeclaringType = f.Hooks, ReturnType = f.Context.String, Flags = 6 | MethodDef.Static }, Type = f.Context.String });
        Reject("receiver value used as factory input", f => f.Actual.Arguments[0] = new HLocal(f.Local) { Type = f.Context.String });
        Reject("actual address escape", f =>
            f.Body.Blocks[0].Statements.Insert(0, new HEval(new HAddressOf(f.Place) { Type = f.Context.Model.Sigs.ByRef(f.Token.Sig) })));
        Reject("held producer must not move", f =>
        {
            var ptr = f.Body.NewLocal(f.NativeInt, "pointer");
            int at = f.Body.Blocks[0].Statements.IndexOf(f.Store);
            f.Body.Blocks[0].Statements.Insert(at, new HAssign(new HLocal(ptr) { Type = f.NativeInt }, f.Actual));
            f.Store.Value = new HLocal(ptr) { Type = f.NativeInt };
        });
        Reject("constructor does extra work", f => f.Template.Blocks[0].Statements.Insert(1, f.Call(f.After)));
        Reject("constructor has a problem", f => f.Template.Problems.Add("fixture unresolved constructor"));
        Reject("constructor has a site problem", f => f.Template.SiteProblems.Add("fixture unresolved constructor site"));
        Reject("constructor has another field", f =>
        {
            var other = new FieldDef { Index = 100, Name = "Other", DeclaringType = f.Token, Type = f.NativeInt };
            f.Template.Blocks[0].Statements.Insert(1, new HAssign(f.Field(new HArg(-1) { Type = f.Token.Sig }, other), new HConst(0L, f.NativeInt)));
        });
        Reject("template belongs to a different method", f => f.Template.Method = f.Caller);
        Reject("formula contains an extra argument read", f => f.Formula.Arguments[0] =
            new HField { Field = f.Handle, Object = new HArg(-1) { Type = f.Token.Sig }, Type = f.NativeInt });
        Reject("formula has wrong callee", f => f.Formula.Method = f.OtherFactory());
        Reject("formula is virtual", f => f.Formula.Virtual = true);
        Reject("formula has no complete return", f => f.Template.Blocks[0].Statements.RemoveAt(1));
        Reject("missing constructor template", f =>
            f.Context.Pipeline.Kept.Constructors[((f.Constructor, ""), RecoveryCache.Whole)] = new RecoveryCache.Body(null, 0, false));
        RejectLocal("temporary read before whole commit", f => f.Template.Blocks[0].Statements.Insert(1,
            new HEval(new HLocal(f.TemplateLocal) { Type = f.Token.Sig })));
        RejectLocal("temporary address escapes", f => f.Template.Blocks[0].Statements.Insert(1,
            new HEval(new HAddressOf(new HLocal(f.TemplateLocal) { Type = f.Token.Sig })
                { Type = f.Context.Model.Sigs.ByRef(f.Token.Sig) })));
        RejectLocal("temporary field written twice", f => f.Template.Blocks[0].Statements.Insert(1,
            new HAssign(f.Field(new HLocal(f.TemplateLocal) { Type = f.Token.Sig }, f.Handle),
                new HConst(42L, f.NativeInt))));
        RejectLocal("different local committed", f =>
        {
            var other = f.Template.NewLocal(f.Token.Sig, "other");
            f.TemplateCommit.Value = new HLocal(other) { Type = f.Token.Sig };
        });
        RejectLocal("unregistered temporary", f => f.Template.Locals.Clear());
        RejectLocal("duplicate temporary registration", f => f.Template.Locals.Add(f.TemplateLocal));
        RejectLocal("temporary declared type differs", f => f.TemplateLocal.Type = f.Context.Object);
        RejectLocal("temporary field receiver annotation differs", f =>
            ((HField)((HAssign)f.Template.Blocks[0].Statements[0]).Target).Object!.Type = f.Context.Object);
        RejectLocal("committed value annotation differs", f => f.TemplateCommit.Value.Type = f.Context.Object);
        RejectLocal("this annotation differs", f => f.TemplateCommit.Target.Type = f.Context.Object);
        RejectLocal("commit is another parameter", f =>
            f.TemplateCommit.Target = new HArg(0) { Type = f.Token.Sig });
        RejectLocal("factory reads temporary", f =>
            f.Formula.Arguments[0] = new HLocal(f.TemplateLocal) { Type = f.Context.String });
        RejectLocal("commit precedes construction", f =>
        {
            var statements = f.Template.Blocks[0].Statements;
            (statements[0], statements[1]) = (statements[1], statements[0]);
        });
        RejectLocal("commit is a default instead of the completed local", f =>
            f.TemplateCommit.Value = new HTypeExpr(HTypeOp.Default, f.Token.Sig, null) { Type = f.Token.Sig });
        Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(new
        {
            suite = "single-call-struct-constructor", positive = _positive, negative = _negative,
            runtime_cases = _runtime, checks = _checks, native_models = 0,
            original_shaped_initializer_sites = 5
        }));
    }

    private static List<HNewObject> Creations(HMethod body)
    {
        var result = new List<HNewObject>();
        foreach (HStmt s in body.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(s, e => { if (e is HNewObject made) result.Add(made); });
        return result;
    }
    private static void Accept(Fixture f)
    {
        int count = f.Five ? 5 : 1;
        StructFolding.Run(f.Body, f.Context.Analysis, f.Context.Pipeline);
        Check(Creations(f.Body).Count == count + (f.Protect ? 1 : 0), "production StructFolding restores the complete original factory/store sites");
        Check(f.Body.Notes.Count(x => x.StartsWith("single-call struct constructor ", StringComparison.Ordinal)) == count,
            "every actually accepted site has its own success note");
        Check(f.Body.Notes.Count(x => x.Contains("original constructor local-to-this commit", StringComparison.Ordinal)) ==
            (f.LocalCommit ? count : 0), "the actual original constructor template route is recorded");
        foreach (ulong pc in f.StorePCs)
            Check(f.Body.Notes.Any(n => n.Contains("at 0x" + pc.ToString("X") + " ", StringComparison.Ordinal)),
                "the success note names the original field-store PC");
        var fields = new List<HField>();
        foreach (var s in f.Body.Blocks.SelectMany(b => b.Statements))
            FinallyFolding.Visit(s, e => { if (e is HField field && ReferenceEquals(field.Field, f.Handle)) fields.Add(field); });
        Check(fields.Count == 0, "the emitted caller does not retain access to the external private readonly field");
        Check(f.Body.Problems.Count == 0 && f.Body.SiteProblems.Count == 0, "no gap markers or manufactured diagnostics");
        _positive++;
    }
    private static Exception InvokeFailure(MethodInfo method, string? name)
    {
        try { method.Invoke(null, [name]); }
        catch (TargetInvocationException e) when (e.InnerException != null) { return e.InnerException; }
        throw new InvalidOperationException("Expected factory failure");
    }

    private sealed class Fixture
    {
        internal readonly FixtureContext Context = new();
        internal readonly TypeDef Token, Flags, Host, Hooks;
        internal readonly TypeSig NativeInt, UShort;
        internal readonly FieldDef Handle;
        internal readonly MethodDef Constructor, Factory, Caller, Before, After, Record, Caught;
        internal readonly HMethod Body, Template;
        internal readonly HCall Formula;
        internal readonly List<FieldDef> Statics = [];
        internal readonly List<ulong> StorePCs = [];
        internal readonly bool Five, Protect, LocalCommit;
        internal HVar TemplateLocal = null!;
        internal HAssign TemplateCommit = null!;
        internal HCall Actual = null!;
        internal HAssign Store = null!;
        internal HLocal Place = null!;
        internal HVar Local = null!;
        internal Fixture(string source, bool protect = false, bool localCommit = false)
        {
            Five = source == "five"; Protect = protect; LocalCommit = localCommit;
            NativeInt = Context.Model.Sigs.Primitive(Il2CppTypeEnum.I);
            UShort = Context.Model.Sigs.Primitive(Il2CppTypeEnum.U2);
            Token = Context.NewType("Token", "FactoryStructRuntime");
            Flags = Context.NewType("Options", "FactoryStructRuntime");
            Host = Context.NewType("Host", "GeneratedFactoryStruct");
            Hooks = Context.NewType("Effects", "FactoryStructRuntime");
            Token.IsValueType = Flags.IsValueType = true; Flags.IsEnum = true; Flags.EnumUnderlyingType = UShort;
            Token.Flags = Flags.Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed;
            Token.Sizes = new RawTypeSizes(24, 8, 0, 0); Flags.Sizes = new RawTypeSizes(18, 2, 0, 0);
            Handle = new FieldDef { Index = 0, Name = "_handle", DeclaringType = Token, Type = NativeInt, Offset = 16, Attrs = 1 | FieldDef.InitOnly };
            Token.Fields = [Handle];
            Constructor = new MethodDef { Index = 0, Name = ".ctor", DeclaringType = Token, ReturnType = Context.Void,
                Flags = 6 | MethodDef.SpecialName | MethodDef.RtSpecialName, Slot = MethodDef.InvalidSlot, Address = 0x1000,
                Parameters = [new ParamDef { Position = 0, Name = "name", Type = Context.String }] };
            Factory = Helper(1, "Make", NativeInt, Context.String, UShort, Flags.Sig, Context.Int);
            Caller = new MethodDef { Index = 2, Name = Five ? ".cctor" : "Probe", DeclaringType = Host,
                ReturnType = Five ? Context.Void : Token.Sig,
                Flags = (ushort)(MethodDef.Static | (Five ? 1 | MethodDef.SpecialName | MethodDef.RtSpecialName : 6)),
                Parameters = Five ? [] : [new ParamDef { Position = 0, Name = "name", Type = Context.String }] };
            Before = Helper(3, "Before", Context.Void); After = Helper(4, "After", Context.Void);
            Record = Helper(5, "Record", Context.Void, Token.Sig, Context.Int);
            Caught = Helper(6, "Caught", Context.Void, Context.Exception);
            Token.Methods = [Constructor]; Host.Methods = [Caller]; Hooks.Methods = [Factory, Before, After, Record, Caught];
            Context.Model.Types = [Token, Flags, Host, Hooks, Context.Exception.Definition!];
            Context.Model.Methods = [Constructor, Factory, Caller, Before, After, Record, Caught];
            Context.Model.Fields = [Handle];
            Formula = FactoryCall(new HArg(0) { Type = Context.String });
            Template = new HMethod { Method = Constructor, Blocks = [new HBlock { Id = 0, Statements =
                [new HAssign(Field(new HArg(-1) { Type = Token.Sig }, Handle), Formula), new HReturn(null)] }] };
            if (LocalCommit)
            {
                TemplateLocal = Template.NewLocal(Token.Sig, "constructorValue");
                TemplateLocal.AddressTaken = true;
                var construction = (HAssign)Template.Blocks[0].Statements[0];
                construction.Target = Field(new HLocal(TemplateLocal) { Type = Token.Sig }, Handle);
                construction.Address = 0x1010;
                TemplateCommit = new HAssign(new HArg(-1) { Type = Token.Sig },
                    new HLocal(TemplateLocal) { Type = Token.Sig }) { Address = 0x1014 };
                Template.Blocks[0].Statements.Insert(1, TemplateCommit);
                Template.Blocks[0].Statements[^1].Address = 0x1020;
            }
            Context.Pipeline.Kept.Constructors[((Constructor, ""), RecoveryCache.Whole)] = new RecoveryCache.Body(Template, 0, false);
            Body = new HMethod { Method = Caller };
            var entry = new HBlock { Id = 0 }; Body.Blocks.Add(entry);
            entry.Statements.Add(Call(Before));
            var places = new List<HLocal>();
            for (int i = 0; i < (Five ? 5 : 1); i++)
            {
                var local = Body.NewLocal(Token.Sig, "s"); local.AddressTaken = true;
                var place = new HLocal(local) { Type = Token.Sig }; places.Add(place);
                entry.Statements.Add(new HAssign(place, new HTypeExpr(HTypeOp.Default, Token.Sig, null) { Type = Token.Sig }));
            }
            Place = places[0]; Local = Place.Variable;
            HExpr name = source == "literal" ? new HConst("literal-name", Context.String) :
                source == "null" ? new HConst(null, Context.String) : new HArg(0) { Type = Context.String };
            if (source == "local")
            {
                var text = Body.NewLocal(Context.String, "name");
                entry.Statements.Add(new HAssign(new HLocal(text) { Type = Context.String }, name));
                name = new HLocal(text) { Type = Context.String };
            }
            HBlock stores = entry;
            HBlock? finish = null;
            if (Protect)
            {
                entry.Statements.Add(new HAssign(Place, new HNewObject { Constructor = Constructor,
                    Arguments = [new HConst("seed", Context.String)], Type = Token.Sig }));
                stores = new HBlock { Id = 1, Scope = 0 };
                var handler = new HBlock { Id = 2, Scope = 1 };
                finish = new HBlock { Id = 3 };
                var caught = Body.NewLocal(Context.Exception, "caught");
                entry.Statements.Add(new HJump(stores));
                handler.Statements.Add(Call(Caught, new HLocal(caught) { Type = Context.Exception }));
                handler.Statements.Add(new HJump(finish));
                Body.Blocks.AddRange([stores, handler, finish]);
                Body.TryRegions.Add(0, new HTryRegion { Index = 0, Entry = stores, HandlerEntry = handler, Exception = caught });
            }
            for (int i = 0; i < places.Count; i++)
            {
                HCall value = FactoryCall(Five ? new HConst(Names[i], Context.String) : name);
                ulong pc = (ulong)(0x2100 + i * 0x20);
                var assignment = new HAssign(Field(places[i], Handle), value) { Address = pc };
                stores.Statements.Add(assignment); StorePCs.Add(pc);
                if (i == 0) { Actual = value; Store = assignment; }
                if (!Five) continue;
                var target = new FieldDef { Index = 10 + i, Name = "Marker" + i, DeclaringType = Host,
                    Type = Token.Sig, Attrs = 6 | FieldDef.Static | FieldDef.InitOnly, Offset = i * 8 };
                Statics.Add(target);
                var staticPlace = new HField { Field = target, Type = Token.Sig };
                stores.Statements.Add(new HAssign(staticPlace, places[i]) { Address = pc + 4 });
                stores.Statements.Add(Call(Record, staticPlace, new HConst(i, Context.Int)));
            }
            Host.Fields = Statics.ToArray();
            Context.Model.Fields = new[] { Handle }.Concat(Statics).ToArray();
            if (finish != null) stores.Statements.Add(new HJump(finish));
            var last = finish ?? stores;
            last.Statements.Add(Call(After)); last.Statements.Add(new HReturn(Five ? null : Place));
        }
        internal HField Field(HExpr owner, FieldDef field) =>
            new() { Object = owner, Field = field, DeclaringType = field.DeclaringType.Sig, Type = field.Type };
        internal HEval Call(MethodDef method, params HExpr[] args) =>
            new(new HCall { Method = method, Arguments = args, Type = method.ReturnType });
        private HCall FactoryCall(HExpr name) => new() { Method = Factory, Arguments =
            [name, new HConst(1, UShort), new HConst(0, Flags.Sig), new HConst(0, Context.Int)], Type = NativeInt };
        private MethodDef Helper(int index, string name, TypeSig result, params TypeSig[] args) => new()
        {
            Index = index, Name = name, DeclaringType = Hooks, ReturnType = result, Flags = 6 | MethodDef.Static,
            Parameters = args.Select((t, i) => new ParamDef { Position = i, Name = "p" + i, Type = t }).ToArray()
        };
        internal MethodDef OtherFactory() => Helper(90, "Make", NativeInt, Context.String, UShort, Flags.Sig, Context.Int);
    }

    private sealed record Emitted(Type Host, MethodInfo? Probe);
    private static Emitted Emit(Fixture f)
    {
        string name = "FactoryStruct_" + Guid.NewGuid().ToString("N");
        using var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        using var source = AssemblyDefinition.ReadAssembly(typeof(RuntimeToken).Assembly.Location);
        using var core = AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        var module = assembly.MainModule;
        var host = new TypeDefinition("GeneratedFactoryStruct", "Host", Mono.Cecil.TypeAttributes.Public |
            Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var flags = Mono.Cecil.MethodAttributes.Static | Mono.Cecil.MethodAttributes.HideBySig |
            (f.Five ? Mono.Cecil.MethodAttributes.Private | Mono.Cecil.MethodAttributes.SpecialName | Mono.Cecil.MethodAttributes.RTSpecialName : Mono.Cecil.MethodAttributes.Public);
        var method = new MethodDefinition(f.Caller.Name, flags, f.Five ? module.TypeSystem.Void : module.ImportReference(typeof(RuntimeToken)));
        if (!f.Five) method.Parameters.Add(new ParameterDefinition("name", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String));
        host.Methods.Add(method);
        var emitter = new AssemblyEmitter(f.Context.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        var fields = (Dictionary<FieldDef, FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields", Program.Private)!.GetValue(emitter)!;
        var token = source.MainModule.GetType("FactoryStructRuntime.Token");
        var hooks = source.MainModule.GetType("FactoryStructRuntime.Effects");
        types.Add(f.Token, token); types.Add(f.Flags, source.MainModule.GetType("FactoryStructRuntime.Options"));
        types.Add(f.Hooks, hooks); types.Add(f.Host, host);
        types.Add(f.Context.Exception.Definition!, core.MainModule.GetType("System.Exception"));
        methods.Add(f.Caller, method); methods.Add(f.Constructor, token.Methods.Single(x => x.Name == ".ctor"));
        foreach (MethodDef helper in new[] { f.Factory, f.Before, f.After, f.Record, f.Caught })
            methods.Add(helper, hooks.Methods.Single(x => x.Name == helper.Name));
        fields.Add(f.Handle, token.Fields.Single(x => x.Name == "_handle"));
        foreach (FieldDef item in f.Statics)
        {
            var field = new FieldDefinition(item.Name, Mono.Cecil.FieldAttributes.Public | Mono.Cecil.FieldAttributes.Static |
                Mono.Cecil.FieldAttributes.InitOnly, module.ImportReference(typeof(RuntimeToken)));
            host.Fields.Add(field); fields.Add(item, field);
        }
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(f.Context.Model)!;
        TypeDef objectType = f.Context.NewType("Object", "System", true);
        names.Add(objectType.FullName, objectType); types.Add(objectType, core.MainModule.GetType("System.Object"));
        TypeDef missing = f.Context.NewType("NotSupportedException", "System", true);
        names.Add(missing.FullName, missing);
        var missingCtor = new MethodDef { Name = ".ctor", DeclaringType = missing, ReturnType = f.Context.Void, Flags = 6,
            Parameters = [new ParamDef { Position = 0, Name = "message", Type = f.Context.String }] };
        missing.Methods = [missingCtor]; types.Add(missing, core.MainModule.GetType("System.NotSupportedException"));
        methods.Add(missingCtor, core.MainModule.GetType("System.NotSupportedException").Methods.Single(x =>
            x.Name == ".ctor" && x.Parameters.Count == 1 && x.Parameters[0].ParameterType.MetadataType == MetadataType.String));
        string? error = new BodyEmitter(emitter, f.Context.Model).Emit(f.Caller, f.Body);
        Check(error == null, "production BodyEmitter emits the entire constructor-corrected caller: " + error);
        int count = (f.Five ? 5 : 1) + (f.Protect ? 1 : 0);
        Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Newobj && i.Operand is MethodReference m &&
            m.DeclaringType.FullName == token.FullName) == count, "actual IL has exactly the proved constructor count");
        Check(!method.Body.Instructions.Any(i => i.OpCode.Code == Code.Stfld && i.Operand is FieldReference field &&
            field.DeclaringType.FullName == token.FullName), "actual generated IL never writes the foreign private field");
        Check(!method.Body.Instructions.Any(i => i.OpCode.Code == Code.Call && i.Operand is MethodReference m &&
            m.DeclaringType.FullName == hooks.FullName && m.Name == "Make"), "factory executes only inside the exact public constructor");
        Check(method.Body.ExceptionHandlers.Count == (f.Protect ? 1 : 0), "the complete original caller EH structure is retained");
        if (f.Five) Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Stsfld) == 5, "all five original static stores remain");
        using var stream = new MemoryStream(); assembly.Write(stream);
        Type actualHost = System.Reflection.Assembly.Load(stream.ToArray()).GetType("GeneratedFactoryStruct.Host", true)!;
        return new Emitted(actualHost, f.Five ? null : actualHost.GetMethod("Probe"));
    }
}
