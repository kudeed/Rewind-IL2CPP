using System.Reflection;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using static RewindTestFixtures.NativeUnwindFixture;

public static class ViewOracle
{
    public static int Trace, Constructors;
    public static bool ThrowBefore, ThrowAfter, ThrowConstructor;
    public static object? Original;
    public static readonly List<object?> Seen = [];
    public static void Remember(object? value) => Original = value;
    public static void Mark(int digit)
    {
        Trace = Trace * 10 + digit;
        if (digit == 1 && ThrowBefore || digit == 3 && ThrowAfter)
            throw new InvalidOperationException("original effect");
    }
    public static void Constructed(object? value)
    {
        Constructors++;
        Seen.Add(value);
        if (ThrowConstructor) throw new InvalidOperationException("original constructor effect");
    }
}

internal static class Program
{
    internal const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int checks, clr;
    internal static void Check(bool condition, string reason)
    {
        checks++;
        if (!condition) throw new InvalidOperationException(reason);
    }

    private static void Main()
    {
        foreach (string mode in new[] { "local", "direct-constructor", "direct-call", "local-two-consumers", "local-mutated-storage" })
        {
            using var f = new Fixture();
            var h = f.Body(mode);
            AccessorFolding.Run(h, f.Analysis);
            Check(h.Problems.Count == 0, mode + ": no expression gap");
            Check(f.GetterCalls(h) == 1, mode + ": one actual declared getter call");
            Check(h.Notes.Any(n => n.StartsWith("restored static getter public", StringComparison.Ordinal)), mode + ": proof applied");
            if (mode == "local")
            {
                Check(ReferenceEquals(h.Locals[0].Type, f.Base.Sig), "local changed to declared public type");
                Check(h.Blocks[0].Statements[1] is HAssign { Address: 0x1104, PreserveEvaluation: true, Value: HCall },
                    "definition preserves original effect position/address/evaluation flag");
                Check(f.LocalExpressions(h).Where(x => ReferenceEquals(x.Variable, h.Locals[0]))
                    .All(x => ReferenceEquals(x.Type, f.Base.Sig)), "every local occurrence retyped");
            }
            foreach (bool nullValue in new[] { false, true })
                Execute(mode, nullValue, false, false);
        }
        foreach (var (before, after) in new[] { (true, false), (false, true) })
            Execute("local", false, before, after);
        Execute("local", false, false, false, true);
        foreach (string mode in new[]
        {
            "duplicate-definition", "address-flag", "address-expression", "alias", "cross-block",
            "derived-consumer", "mixed-consumer", "shared-good-return", "opaque-use", "use-before-definition",
            "implicit-catch-variable", "foreign-owner", "missing-class-args", "extra-class-args",
            "foreign-class-parameter", "method-parameter", "method-consumer", "method-args",
            "unrelated-consumer", "value-consumer", "byref-consumer", "short-args", "extra-args",
            "malformed-delegate-cache"
        })
        {
            using var f = new Fixture();
            HMethod h = f.Body(mode);
            HVar local = h.Locals[0];
            HAssign definition = h.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .First(a => a.Target is HLocal target && ReferenceEquals(target.Variable, local));
            HExpr original = definition.Value;
            RunLocalProofOnly(h, f.Analysis);
            Check(ReferenceEquals(local.Type, f.Derived.Sig), mode + ": no partial type mutation");
            Check(ReferenceEquals(definition.Value, original), mode + ": no partial definition mutation");
            Check(f.LocalExpressions(h).Where(x => ReferenceEquals(x.Variable, local)).All(x => ReferenceEquals(x.Type, f.Derived.Sig)),
                mode + ": rejected shared/use nodes unchanged");
            if (mode == "implicit-catch-variable")
                Check(ReferenceEquals(h.TryRegions[0].Exception.Type, f.Derived.Sig), "catch implicit definition/type remains narrow");
        }
        foreach (string mode in new[] { "foreign-owner", "missing-class-args", "extra-class-args",
            "foreign-class-parameter", "method-parameter", "unrelated-consumer", "value-consumer",
            "byref-consumer", "short-args", "extra-args" })
        {
            using var f = new Fixture();
            HMethod h = f.Body(mode);
            var create = (HNewObject)h.Blocks[0].Statements.OfType<HAssign>().Last().Value;
            create.Arguments[1] = new HField { Field = f.Cache, Type = f.Cache.Type };
            h.Blocks[0].Statements.RemoveAt(1);
            h.Locals.RemoveAt(0);
            AccessorFolding.Run(h, f.Analysis);
            Check(f.GetterCalls(h) == 0, mode + ": direct argument does not gain permission");
            if (mode == "byref-consumer")
                Check(create.Arguments[1] is HField place && ReferenceEquals(place.Field, f.Cache),
                    "byref remains the original storage place rather than a getter value");
            else
                Check(h.Problems.Any(p => p.Contains("getter return type cannot preserve field read", StringComparison.Ordinal)),
                    mode + ": direct rejection preserves explicit expression gap");
        }
        foreach (string mode in new[] { "virtual", "private-getter", "private-owner", "private-return",
            "wrong-field", "effectful-getter", "auto-wrong-field", "auto-effectful-getter" })
        {
            using var f = new Fixture(mode);
            HMethod h = f.Body("local");
            RunLocalProofOnly(h, f.Analysis);
            Check(ReferenceEquals(h.Locals[0].Type, f.Derived.Sig), mode + ": body/name/access does not grant public view");
            Check(f.GetterCalls(h) == 0, mode + ": no replacement call");
        }
        using (var f = new Fixture())
        {
            var getter = new MethodPipeline(f.Analysis).Recover(f.Getter);
            Check(getter.Problems.Count == 0 && getter.Blocks.Count == 1 &&
                getter.Blocks[0].Statements is [HReturn { Value: HField field }] &&
                ReferenceEquals(field.Field, f.Cache), "positive uses real recovered native field-return body");
        }
        Console.WriteLine($"STATIC_GETTER_PUBLIC_VIEW_PASS checks={checks} clr={clr}");
    }

    private static void RunLocalProofOnly(HMethod body, ProgramAnalysis analysis) =>
        typeof(AccessorFolding).Assembly.GetType("Rewind.Analysis.Recover.StaticGetterPublicView", true)!
            .GetMethod("RetypeLocals", BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null, [body, analysis]);

    private static void Execute(string mode, bool nullValue, bool throwBefore, bool throwAfter, bool throwConstructor = false)
    {
        using var f = new Fixture();
        HMethod h = f.Body(mode);
        AccessorFolding.Run(h, f.Analysis);
        f.EmitScaffolding(nullValue);
        string? error = new BodyEmitter(f.Emitter, f.Model).Emit(f.Caller, h);
        Check(error == null, "production BodyEmitter accepts public view: " + error);
        var emitted = f.Emitter[f.Caller];
        Check(emitted.Body.Instructions.Count(i => i.Operand is Mono.Cecil.MethodReference m && m.Name == f.Getter.Name) == 1,
            "IL contains exactly one original public getter");
        Check(!emitted.Body.Instructions.Any(i => i.OpCode.Code == Code.Castclass), "IL has no subtype cast");
        Check(emitted.Body.Variables.All(v => !v.VariableType.FullName.Contains("PrivateDerived", StringComparison.Ordinal)),
            "emitted locals do not name inaccessible private subtype");
        using var stream = new MemoryStream();
        f.Emitter.Assemblies[f.Assembly].Write(stream);
        var assembly = System.Reflection.Assembly.Load(stream.ToArray());
        Type owner = assembly.GetType("Fixture.Owner", true)!;
        MethodInfo call = assembly.GetType("Fixture.Caller", true)!.GetMethod("Run")!;
        ViewOracle.Trace = ViewOracle.Constructors = 0;
        ViewOracle.Original = null; ViewOracle.Seen.Clear();
        ViewOracle.ThrowBefore = throwBefore; ViewOracle.ThrowAfter = throwAfter; ViewOracle.ThrowConstructor = throwConstructor;
        try
        {
            for (int run = 0; run < 2; run++)
            {
                // Observe a previously initialized field only in the mutation case. Reading
                // an uninitialized owner here would itself run its cctor before Before().
                object? capturedBefore = mode == "local-mutated-storage" && run > 0
                    ? owner.GetField("Cache", BindingFlags.Static | BindingFlags.NonPublic)!.GetValue(null) : null;
                object? result = null; Exception? failure = null;
                try { result = call.Invoke(null, null); }
                catch (TargetInvocationException ex) { failure = ex.InnerException; }
                clr++;
                if (throwBefore || throwAfter || throwConstructor)
                {
                    Check(failure is InvalidOperationException, "original surrounding failure propagates");
                    Check(ViewOracle.Constructors == (throwBefore ? 0 : run + 1), "constructor observes original effect order");
                }
                else
                {
                    Check(failure == null && result != null, "real CLR executes emitted body");
                    object? expected = mode == "local-mutated-storage" && run > 0 ? capturedBefore : ViewOracle.Original;
                    object? actual = result!.GetType().GetField("Value")!.GetValue(result);
                    int capacity = (int)result.GetType().GetField("Capacity")!.GetValue(result)!;
                    Check(ReferenceEquals(actual, expected) && (run != 0 || (actual == null) == nullValue),
                        "same exact originally read field object/null reaches constructor");
                    int perRun = mode == "local-two-consumers" ? 2 : 1;
                    Check(capacity == 256 && ViewOracle.Constructors == (run + 1) * perRun,
                        "constructor arguments and exactly-once evaluation per original consumer");
                    Check(ViewOracle.Seen.TakeLast(perRun).All(seen => ReferenceEquals(seen, expected)),
                        "all consumers receive the one held value");
                    if (mode == "local-mutated-storage")
                        Check(!ReferenceEquals(owner.GetField("Cache", BindingFlags.Static | BindingFlags.NonPublic)!.GetValue(null), expected),
                            "later storage mutation does not move or repeat the original getter");
                    if (actual != null)
                    {
                        int expectedNumber = mode == "local-mutated-storage" && run > 0 ? 9 : 7;
                        Check((int)actual.GetType().GetField("Number")!.GetValue(actual)! + capacity == 256 + expectedNumber,
                            "original numeric result");
                    }
                }
                int trace = throwBefore ? run == 0 ? 1 : 11 :
                    throwConstructor ? run == 0 ? 12 : 121 : run == 0 ? 123 : 12313;
                Check(ViewOracle.Trace == trace, $"{mode} null={nullValue} before={throwBefore} after={throwAfter} ctorThrow={throwConstructor} run={run}: class initialization trace={ViewOracle.Trace}, expected={trace}");
            }
        }
        finally { ViewOracle.ThrowBefore = ViewOracle.ThrowAfter = ViewOracle.ThrowConstructor = false; }
    }

    private sealed class Fixture : IDisposable
    {
        internal readonly Il2CppModel Model;
        internal readonly AssemblyModel Assembly;
        internal readonly AssemblyEmitter Emitter;
        private readonly Mono.Cecil.AssemblyDefinition core;
        internal readonly ProgramAnalysis Analysis;
        internal readonly TypeDef Owner, Base, Derived, Face, Box, CallerType;
        internal readonly FieldDef Cache, Other, Number, Capacity, Value;
        internal readonly MethodDef Getter, Caller, Constructor, Before, After, Consume, BaseCtor, DerivedCtor, Init, Mutate, RequiresDerived;
        internal readonly TypeSig String, Integer, Void, BoxString;
        private readonly GenericParam faceParameter, boxParameter;

        internal Fixture(string mode = "")
        {
            var layout = Rewind.Analysis.Runtime.KlassLayout.For(MetaVersion.V31_1, 8);
            uint[] getterWords = [Page(0x1000, 0x4000, 8), Memory(8, 8, 0, load: true),
                Memory(8, 8, layout.StaticFields, load: true),
                Memory(0, 8, mode.Contains("wrong-field", StringComparison.Ordinal) ? 8 : 0, load: true), 0xD65F03C0];
            if (mode.Contains("effectful", StringComparison.Ordinal))
                getterWords = [0xA9BF7BFD, Call(0x1004, 0x1200), .. getterWords, 0xA8C17BFD, 0xD65F03C0];
            if (mode.Contains("effectful", StringComparison.Ordinal))
                getterWords[6] = 0xD503201F; // replace the leaf RET before restoring LR
            var native = new RewindTestFixtures.NativeUnwindFixture.Fixture(mutate: b =>
            {
                Array.Clear(b, 0x1000, 0x2000);
                // TypeInfo cells are writable loader/runtime state, never readonly constants.
                // Keep the original fixture's .rodata separate from this initialized .data.
                U16(b, 60, 7);
                int section = 0x5000 + 6 * 64;
                U32(b, section, 128); U32(b, section + 4, 1);
                U64(b, section + 8, 3); U64(b, section + 16, 0x4000);
                U64(b, section + 24, 0x4000); U64(b, section + 32, 0x800);
                U64(b, section + 48, 8);
                System.Text.Encoding.ASCII.GetBytes(".data" + (char)0).CopyTo(b, 0x4880);
                U64(b, 0x5000 + 5 * 64 + 32, 256);
                U64(b, 0x4000, 0x4200);
                U64(b, 0x4200 + layout.StaticFields, 0x4400);
                U64(b, 0x4400, 0x4600); U64(b, 0x4408, 0x4700);
                U32(b, 0x208, 1);
                U32(b, 0x420 + 12, (uint)getterWords.Length * 4);
                for (int i = 0; i < getterWords.Length; i++) U32(b, 0x1000 + i * 4, getterWords[i]);
                U32(b, 0x1100, 0xD65F03C0); U32(b, 0x1200, 0xD61F0200);
            });
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Hidden, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 31, MetaVersion.V31_1]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Hidden, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([native.Image, MetaVersion.V31_1]);
            Model = new Il2CppModel(native.Image, metadata, binary);
            Assembly = new AssemblyModel { Name = "PublicView_" + Guid.NewGuid().ToString("N") };
            Assembly.ImageName = Assembly.Name + ".dll";
            TypeDef Type(string name, uint flags = 1)
            {
                var t = new TypeDef { Index = Assembly.Types.Count, Token = 0x02000001U + (uint)Assembly.Types.Count,
                    Assembly = Assembly, Namespace = "Fixture", Name = name, Flags = flags, Sizes = new RawTypeSizes(32, 16, 16, 0) };
                t.Sig = Model.Sigs.TypeDef(t); Assembly.Types.Add(t); return t;
            }
            Owner = Type("Owner", mode == "private-owner" ? 0U : 1U);
            Base = Type("PublicBase", mode == "private-return" ? 0U : 1U);
            Derived = Type("PrivateDerived", 3); Derived.Namespace = ""; Derived.DeclaringType = Owner; Owner.NestedTypes.Add(Derived);
            Face = Type("IValue" + (char)96 + "1", 1 | TypeDef.Interface | TypeDef.Abstract);
            Box = Type("Box" + (char)96 + "1"); CallerType = Type("Caller");
            faceParameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Face };
            boxParameter = new GenericParam { Index = 1, Position = 0, Name = "T", OwnerType = Box };
            Face.GenericParameters = [faceParameter]; Box.GenericParameters = [boxParameter];
            String = Model.Sigs.Primitive(Il2CppTypeEnum.String); Integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
            Void = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            BoxString = Model.Sigs.GenericInst(Box, [String]);
            Base.Interfaces = [Model.Sigs.GenericInst(Face, [String])];
            Derived.BaseType = Base.Sig;
            var fields = new List<FieldDef>();
            FieldDef Field(TypeDef owner, string name, TypeSig type, int offset, ushort flags)
            {
                var f = new FieldDef { Index = fields.Count, Token = 0x04000001U + (uint)fields.Count, DeclaringType = owner,
                    Name = name, Type = type, Offset = offset, Attrs = flags };
                fields.Add(f); owner.Fields = [.. owner.Fields, f]; return f;
            }
            Cache = Field(Owner, mode.StartsWith("auto-", StringComparison.Ordinal) ? "<Current>k__BackingField" : "Cache",
                Derived.Sig, 0, FieldDef.Static | 1);
            Other = Field(Owner, "Other", Derived.Sig, 8, FieldDef.Static | 1);
            Number = Field(Base, "Number", Integer, 16, 6);
            Capacity = Field(Box, "Capacity", Integer, 16, 6);
            Value = Field(Box, "Value", Model.Sigs.GenericInst(Face, [Model.Sigs.GenericParam(boxParameter)]), 24, 6);
            var methods = new List<MethodDef>();
            MethodDef Method(TypeDef owner, string name, TypeSig result, ushort flags, TypeSig[] args, ulong address = 0)
            {
                var m = new MethodDef { Index = methods.Count, Token = 0x06000001U + (uint)methods.Count,
                    DeclaringType = owner, Name = name, ReturnType = result, Flags = flags, Slot = MethodDef.InvalidSlot,
                    Parameters = args.Select((t, i) => new ParamDef { Position = i, Name = "arg" + i, Type = t }).ToArray(), Address = address };
                owner.Methods = [.. owner.Methods, m]; methods.Add(m); return m;
            }
            Getter = Method(Owner, "get_Current", Base.Sig,
                (ushort)(MethodDef.Static | (mode == "private-getter" ? 1 : 6) | (mode == "virtual" ? MethodDef.Virtual : 0)), [], 0x1000);
            Constructor = Method(Box, ".ctor", Void, 6 | MethodDef.SpecialName | MethodDef.RtSpecialName, [Integer, Value.Type]);
            Caller = Method(CallerType, "Run", BoxString, 6 | MethodDef.Static, [], 0x1100);
            Before = Method(CallerType, "Before", Void, 6 | MethodDef.Static, [], 0x1200);
            After = Method(CallerType, "After", Void, 6 | MethodDef.Static, []);
            Consume = Method(CallerType, "Consume", BoxString, 6 | MethodDef.Static, [Integer, Model.Sigs.GenericInst(Face, [String])]);
            Mutate = Method(Owner, "Mutate", Void, 6 | MethodDef.Static, []);
            RequiresDerived = Method(Owner, "RequiresDerived", Void, 1 | MethodDef.Static, [Derived.Sig]);
            BaseCtor = Method(Base, ".ctor", Void, 6 | MethodDef.SpecialName | MethodDef.RtSpecialName, []);
            DerivedCtor = Method(Derived, ".ctor", Void, 6 | MethodDef.SpecialName | MethodDef.RtSpecialName, []);
            Init = Method(Owner, ".cctor", Void, 1 | MethodDef.Static | MethodDef.SpecialName | MethodDef.RtSpecialName, []);
            Owner.HasStaticConstructor = true;
            if (mode.StartsWith("auto-", StringComparison.Ordinal))
                Owner.Properties = [new PropertyDef { DeclaringType = Owner, Name = "Current", Getter = Getter }];
            Model.Types = Assembly.Types.ToArray(); Model.Assemblies = [Assembly]; Model.Methods = methods.ToArray(); Model.Fields = fields.ToArray();
            foreach (MethodDef m in Model.Methods.Where(m => m.Address != 0)) Model.MethodsByAddress[m.Address] = [m];
            Emitter = new AssemblyEmitter(Model);
            core = EmissionCoreLibrary.Attach(Model, Emitter);
            foreach (TypeDef t in Model.Types.Where(t => !t.IsInterface && t.BaseType == null)) t.BaseType = Model.FindType("System.Object")!.Sig;
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Check(Analysis.Klass.StaticFields == layout.StaticFields, "fixture uses actual measured static field ABI");
            Check(native.Image.SectionAt(0x4000) is { IsWritable: true, IsExecutable: false },
                "metadata slot is in a writable data section");
            Analysis.Defaults.Slots[0x4000] = Owner;
        }

        internal HMethod Body(string mode)
        {
            var body = new HMethod { Method = Caller };
            var block = new HBlock { Id = 0 }; body.Blocks.Add(block);
            HVar held = body.NewLocal(Derived.Sig, "held"), box = body.NewLocal(BoxString, "box");
            HLocal Read() => new(held) { Type = held.Type };
            HField Storage() => new() { Field = Cache, Type = Cache.Type };
            HExpr[] args = [new HConst(256, Integer), Read()];
            var create = new HNewObject { Constructor = Constructor, DeclaringType = BoxString, Arguments = args, Type = BoxString };
            block.Statements.Add(new HEval(new HCall { Method = Before, Type = Void }));
            block.Statements.Add(new HAssign(Read(), Storage()) { Address = 0x1104, PreserveEvaluation = true });
            HExpr value = mode == "direct-call"
                ? new HCall { Method = Consume, Arguments = [new HConst(256, Integer), Storage()], Type = BoxString }
                : create;
            if (mode == "direct-constructor") create.Arguments[1] = Storage();
            if (mode.StartsWith("direct-", StringComparison.Ordinal))
            {
                block.Statements.RemoveAt(1);
                body.Locals.Remove(held);
            }
            block.Statements.Add(new HAssign(new HLocal(box) { Type = box.Type }, value));
            block.Statements.Add(new HEval(new HCall { Method = After, Type = Void }));
            block.Statements.Add(new HReturn(new HLocal(box) { Type = box.Type }));
            switch (mode)
            {
                case "local-two-consumers":
                    block.Statements.Insert(2, new HEval(new HCall { Method = Consume,
                        Arguments = [new HConst(0, Integer), Read()], Type = BoxString })); break;
                case "local-mutated-storage":
                    block.Statements.Insert(2, new HEval(new HCall { Method = Mutate, Type = Void })); break;
                case "duplicate-definition": block.Statements.Insert(2, new HAssign(Read(), Storage())); break;
                case "address-flag": held.AddressTaken = true; break;
                case "address-expression": block.Statements.Insert(2, new HEval(new HAddressOf(Read()) { Type = Model.Sigs.ByRef(Derived.Sig) })); break;
                case "alias": block.Statements.Insert(2, new HAssign(new HLocal(body.NewLocal(Derived.Sig)) { Type = Derived.Sig }, Read())); break;
                case "cross-block":
                    var other = new HBlock { Id = 1 }; other.Statements.AddRange(block.Statements.Skip(2)); block.Statements.RemoveRange(2, 3);
                    block.Statements.Add(new HJump(other)); body.Blocks.Add(other); break;
                case "use-before-definition": block.Statements.Insert(0, new HEval(new HNewObject { Constructor = Constructor, DeclaringType = BoxString, Arguments = [new HConst(0, Integer), Read()], Type = BoxString })); break;
                case "derived-consumer": Constructor.Parameters[1].Type = Derived.Sig; break;
                case "mixed-consumer":
                    block.Statements.Insert(3, new HEval(new HCall { Method = RequiresDerived, Arguments = [Read()], Type = Void })); break;
                case "shared-good-return": ((HReturn)block.Statements[^1]).Value = args[1]; break;
                case "opaque-use": block.Statements.Insert(3, new HEval(new HOpaque("unknown", Read()) { Type = Void })); break;
                case "implicit-catch-variable":
                    body.TryRegions[0] = new HTryRegion { Index = 0, Entry = block, HandlerEntry = block, Exception = held };
                    break;
                case "foreign-owner": create.DeclaringType = Model.Sigs.GenericInst(Face, [String]); break;
                case "missing-class-args": create.DeclaringType = null; break;
                case "extra-class-args": create.DeclaringType = Model.Sigs.GenericInst(Box, [String, String]); break;
                case "foreign-class-parameter":
                    Constructor.Parameters[1].Type = Model.Sigs.GenericInst(Face, [Model.Sigs.GenericParam(faceParameter)]); break;
                case "method-parameter":
                    var gp = new GenericParam { Index = 10, Name = "T", Position = 0, IsMethodParameter = true, OwnerMethod = Consume };
                    Constructor.Parameters[1].Type = Model.Sigs.GenericInst(Face, [Model.Sigs.GenericParam(gp)]); break;
                case "method-consumer":
                case "method-args":
                    Consume.GenericParameters = mode == "method-consumer" ? [new GenericParam { Index = 11, Name = "T", Position = 0, IsMethodParameter = true, OwnerMethod = Consume }] : [];
                    ((HAssign)block.Statements[2]).Value = new HCall { Method = Consume, Arguments = args, MethodArguments = [String], Type = BoxString };
                    break;
                case "unrelated-consumer": Constructor.Parameters[1].Type = Owner.Sig; break;
                case "value-consumer": Constructor.Parameters[1].Type = Integer; break;
                case "byref-consumer": Constructor.Parameters[1].Type = Model.Sigs.ByRef(Base.Sig); break;
                case "short-args":
                    Constructor.Parameters = [.. Constructor.Parameters, new ParamDef { Position = 2, Name = "missing", Type = Integer }]; break;
                case "extra-args": create.Arguments = [.. args, new HConst(9, Integer)]; break;
                case "malformed-delegate-cache":
                    block.Statements.Insert(3, new HEval(new HCachedDelegate(new HField { Field = Cache, Object = Read(), Type = Cache.Type }, create) { Type = BoxString })); break;
            }
            return body;
        }

        internal IEnumerable<HLocal> LocalExpressions(HMethod h)
        {
            var list = new List<HLocal>();
            var visit = typeof(AccessorFolding).Assembly.GetType("Rewind.Analysis.Recover.FinallyFolding", true)!
                .GetMethod("Visit", BindingFlags.NonPublic | BindingFlags.Static, null, [typeof(HStmt), typeof(Action<HExpr>)], null)!;
            foreach (HStmt s in h.Blocks.SelectMany(b => b.Statements))
                visit.Invoke(null, [s, (Action<HExpr>)(e => { if (e is HLocal l) list.Add(l); })]);
            return list;
        }
        internal int GetterCalls(HMethod h)
        {
            int count = 0;
            var visit = typeof(AccessorFolding).Assembly.GetType("Rewind.Analysis.Recover.FinallyFolding", true)!
                .GetMethod("Visit", BindingFlags.NonPublic | BindingFlags.Static, null, [typeof(HStmt), typeof(Action<HExpr>)], null)!;
            foreach (HStmt s in h.Blocks.SelectMany(b => b.Statements))
                visit.Invoke(null, [s, (Action<HExpr>)(e => { if (e is HCall c && ReferenceEquals(c.Method, Getter)) count++; })]);
            return count;
        }

        internal void EmitScaffolding(bool nullValue)
        {
            Emitter.Build();
            void Body(MethodDef method, Action<ILProcessor> emit)
            {
                var m = Emitter[method]; m.Body = new Mono.Cecil.Cil.MethodBody(m); emit(m.Body.GetILProcessor());
            }
            var module = Emitter[Caller].Module;
            var objectCtor = module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!);
            Body(BaseCtor, il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, objectCtor); il.Emit(OpCodes.Ret); });
            Body(DerivedCtor, il => { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, Emitter[BaseCtor]); il.Emit(OpCodes.Ret); });
            HMethod nativeGetter = new MethodPipeline(Analysis).Recover(Getter);
            Check(nativeGetter.Problems.Count == 0, "native getter has no recovery problems");
            string? getterRefusal = new BodyEmitter(Emitter, Model).Emit(Getter, nativeGetter);
            Check(getterRefusal == null, "actual recovered getter emits: " + getterRefusal);
            Body(Init, il =>
            {
                il.Emit(OpCodes.Ldc_I4_2); il.Emit(OpCodes.Call, module.ImportReference(typeof(ViewOracle).GetMethod(nameof(ViewOracle.Mark))!));
                if (nullValue) il.Emit(OpCodes.Ldnull);
                else
                {
                    il.Emit(OpCodes.Newobj, Emitter[DerivedCtor]); il.Emit(OpCodes.Dup); il.Emit(OpCodes.Ldc_I4_7);
                    il.Emit(OpCodes.Stfld, Emitter[Number]);
                }
                il.Emit(OpCodes.Dup);
                il.Emit(OpCodes.Call, module.ImportReference(typeof(ViewOracle).GetMethod(nameof(ViewOracle.Remember))!));
                il.Emit(OpCodes.Stsfld, Emitter[Cache]); il.Emit(OpCodes.Ret);
            });
            Body(Mutate, il =>
            {
                il.Emit(OpCodes.Newobj, Emitter[DerivedCtor]); il.Emit(OpCodes.Dup); il.Emit(OpCodes.Ldc_I4, 9);
                il.Emit(OpCodes.Stfld, Emitter[Number]); il.Emit(OpCodes.Stsfld, Emitter[Cache]); il.Emit(OpCodes.Ret);
            });
            foreach (var (m, digit) in new[] { (Before, 1), (After, 3) })
                Body(m, il => { il.Emit(OpCodes.Ldc_I4, digit); il.Emit(OpCodes.Call, module.ImportReference(typeof(ViewOracle).GetMethod(nameof(ViewOracle.Mark))!)); il.Emit(OpCodes.Ret); });
            Body(Constructor, il =>
            {
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Call, objectCtor);
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Stfld, Emitter[Capacity]);
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_2); il.Emit(OpCodes.Stfld, Emitter[Value]);
                il.Emit(OpCodes.Ldarg_2);
                il.Emit(OpCodes.Call, module.ImportReference(typeof(ViewOracle).GetMethod(nameof(ViewOracle.Constructed))!)); il.Emit(OpCodes.Ret);
            });
            Body(Consume, il =>
            {
                il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1);
                var ctor = Emitter.ImportMethod(module, Constructor, BoxString);
                il.Emit(OpCodes.Newobj, ctor); il.Emit(OpCodes.Ret);
            });
        }

        public void Dispose() { core.Dispose(); foreach (var a in Emitter.Assemblies.Values) a.Dispose(); }
    }
}
