using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;
using CMethodAttributes = Mono.Cecil.MethodAttributes;
using CTypeAttributes = Mono.Cecil.TypeAttributes;

internal static class Program
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _positive, _negative;
    internal static void Check(bool condition, string message)
    {
        _checks++;
        if (!condition) throw new InvalidOperationException(message);
    }

    private static void Main(string[] args)
    {
        if (args is ["--single-call-struct-only"]) { EffectfulStructConstructorCases.Run(); return; }
        if (args is ["--opaque-struct-only"]) { OpaqueStructConstructionCases.Run(); return; }
        if (args is ["--parts-struct-only"]) { PartsStructConstructionCases.Run(); return; }
        var context = new FixtureContext();
        using var emitted = new EmittedFixtures();
        foreach (var spec in new[]
        {
            ("ActualTwoNames", 2, true, false),
            ("ActualThreeNames", 3, true, true),
            ("TrackedTwoConstants", 2, false, false),
            ("TrackedTwoLocals", 2, false, true),
            ("TrackedThreeLocals", 3, false, true)
        })
        {
            var fixture = new JoinFixture(context, spec.Item1, spec.Item2, spec.Item3, spec.Item4);
            Accept(fixture);
            emitted.Add(fixture);
        }

        // An already recovered single-path construction must not be changed by the join rule.
        var single = new JoinFixture(context, "ExistingSingleNewobj", 1, false, false);
        int singleAt = single.AllocationIndices[0];
        var rawSingle = (HAssign)single.Branches[0].Statements[singleAt];
        single.Branches[0].Statements[singleAt] = new HAssign(rawSingle.Target, new HNewObject
        {
            Constructor = single.Constructor, Arguments = [new HConst("edit", context.String)],
            Type = single.Target.Sig
        }) { Address = rawSingle.Address };
        single.Join.Statements.RemoveAt(0);
        HStmt[] singleBefore = single.Body.Blocks.SelectMany(b => b.Statements).ToArray();
        ConstructorFolding.Run(single.Body, context.Analysis, context.Pipeline);
        Check(single.Body.Blocks.SelectMany(b => b.Statements).SequenceEqual(singleBefore),
            "already recovered single-path newobj unchanged");
        _positive++;
        emitted.Add(single);

        var unrelated = new JoinFixture(context, "UnrelatedCatch", 2, true, false);
        unrelated.AddUnrelatedEh();
        Accept(unrelated);
        Check(unrelated.Body.TryRegions.Count == 1, "unrelated catch metadata retained");

        void Reject(string name, Action<JoinFixture> mutate, int branches = 2)
        {
            var fixture = new JoinFixture(context, name, branches, false, true);
            mutate(fixture);
            HBlock[] blocks = fixture.Body.Blocks.ToArray();
            HStmt[][] statements = blocks.Select(b => b.Statements.ToArray()).ToArray();
            ConstructorFolding.Run(fixture.Body, context.Analysis, context.Pipeline);
            Check(fixture.Body.Blocks.SequenceEqual(blocks), name + ": blocks unchanged");
            for (int i = 0; i < blocks.Length; i++)
                Check(blocks[i].Statements.SequenceEqual(statements[i]), name + ": atomic statement identity");
            Check(fixture.Join.Statements.Contains(fixture.ConstructorCall), name + ": constructor remains");
            _negative++;
        }

        Reject("SinglePredecessor", _ => { }, 1);
        Reject("LastOfThreeHasUnknownEffect", f => f.AfterAllocation(2,
            new HEval(new HOpaque("unknown_effect") { Type = context.Void })), 3);
        Reject("InterveningKnownCall", f => f.AfterAllocation(0, f.Log("between")));
        Reject("InterveningOpaque", f => f.AfterAllocation(0,
            new HEval(new HOpaque("unknown_effect") { Type = context.Void })));
        Reject("InterveningLoad", f => f.AfterAllocation(0,
            new HAssign(JoinFixture.L(f.SharedArgument), new HField { Field = f.ExternalField, Type = context.String })));
        Reject("InterveningStore", f => f.AfterAllocation(0,
            new HAssign(new HField { Field = f.ExternalField, Type = context.String },
                new HConst("published", context.String))));
        Reject("LateArgumentCall", f => f.Call.Arguments[0] = f.Prepare("late"));
        Reject("WrongArgumentType", f => f.Constructor.Parameters[0].Type = context.Int);
        Reject("UntypedArgument", f => f.Call.Arguments[0] = new HConst("label", null));
        Reject("VirtualCall", f => f.Call.Virtual = true);
        Reject("VirtualMethod", f => f.Constructor.Flags |= MethodDef.Virtual);
        Reject("StaticConstructor", f => f.Constructor.Flags |= MethodDef.Static);
        Reject("DifferentMethod", f => f.Constructor.Name = "Initialize");
        Reject("BaseConstructor", f => f.Constructor.DeclaringType = context.NewType("Base", "FixtureRuntime"));
        Reject("GenericOwner", f => f.Target.GenericParameters = [new GenericParam { Name = "T" }]);
        Reject("GenericConstructor", f => f.Constructor.GenericParameters = [new GenericParam { Name = "T" }]);
        Reject("AmbiguousTarget", f => f.Call.Alternatives.Add(f.Constructor));
        Reject("ReceiverPermission", f => f.Call.ReceiverIndependentTarget = f.Constructor);
        Reject("ConstrainedReceiver", f => f.Call.Constrained = f.Target.Sig);
        Reject("WrongAllocationType", f =>
            ((HTypeExpr)((HAssign)f.Branches[1].Statements[f.AllocationIndices[1]]).Value).Target = context.Object);
        Reject("WrongLocalType", f => f.SharedObject.Type = context.Object);
        Reject("FreshSourceRewrittenElsewhere", f => f.Entry.Statements.Insert(0,
            new HAssign(JoinFixture.L(f.Fresh[0]), new HConst(null, f.Target.Sig))));
        Reject("FreshSourceReadBeforeAllocation", f => f.Branches[0].Statements.Insert(0,
            new HEval(new HOpaque("escape", JoinFixture.L(f.Fresh[0])) { Type = context.Void })));
        Reject("TwoPathsShareFreshSource", f =>
        {
            ((HAssign)f.Branches[1].Statements[f.AllocationIndices[1]]).Target = JoinFixture.L(f.Fresh[0]);
            f.ReceiverMoves[1].Value = JoinFixture.L(f.Fresh[0]);
        });
        Reject("FreshExtraAlias", f =>
        {
            HVar alias = f.Body.NewLocal(f.Target.Sig, "alias");
            f.AfterAllocation(0, new HAssign(JoinFixture.L(alias), JoinFixture.L(f.Fresh[0])));
        });
        Reject("MissingFreshReceiver", f => f.ReceiverMoves[1].Value = new HConst(null, f.Target.Sig));
        Reject("ReceiverWrittenElsewhere", f => f.Entry.Statements.Insert(0,
            new HAssign(JoinFixture.L(f.SharedObject), new HConst(null, f.Target.Sig))));
        Reject("ArgumentAliasChain", f =>
        {
            HVar alias = f.Body.NewLocal(context.String, "alias");
            f.AfterAllocation(0, new HAssign(JoinFixture.L(alias), new HConst("aliased", context.String)));
            f.ArgumentMoves[0].Value = JoinFixture.L(alias);
        });
        Reject("ArgumentSourceOverwrittenAfterAllocation", f => f.AfterAllocation(0,
            new HAssign(JoinFixture.L(f.ArgumentSources[0]), new HConst("late", context.String))));
        Reject("DuplicatePhiWrite", f => f.AfterAllocation(0,
            new HAssign(JoinFixture.L(f.SharedArgument), new HConst("extra", context.String))));
        Reject("FreshAddressFlag", f => f.Fresh[0].AddressTaken = true);
        Reject("PhiAddressFlag", f => f.SharedArgument.AddressTaken = true);
        Reject("ArgumentSourceAddressFlag", f => f.ArgumentSources[0].AddressTaken = true);
        Reject("SyntacticAddressInBranch", f => f.AddEscapedTailSource("branch"));
        Reject("SyntacticAddressInReturn", f => f.AddEscapedTailSource("return"));
        Reject("SyntacticAddressInThrow", f => f.AddEscapedTailSource("throw"));
        Reject("SyntacticAddressInSwitch", f => f.AddEscapedTailSource("switch"));
        Reject("ProtectedJoin", f =>
        {
            foreach (HBlock branch in f.Branches) branch.Scope = 0;
            f.Join.Scope = 0;
            f.AddEh(f.Branches[0], false);
        });
        Reject("MixedScopes", f => f.Branches[1].Scope = 0);
        Reject("JoinIsHandler", f =>
        {
            foreach (HBlock branch in f.Branches) branch.Scope = 1;
            f.Join.Scope = 1;
            f.AddEh(f.Join, true);
        });
        Reject("ConditionalEdgeIntoJoin", f => f.Entry.Statements[^1] =
            new HBranch(new HConst(true, context.Bool), f.Branches[0], f.Join));
        Reject("SwitchEdgeIntoJoin", f => f.Entry.Statements[^1] =
            new HSwitch(new HArg(0) { Type = context.Int }, [f.Branches[0], f.Join], f.Branches[1]));
        Reject("JoinBackEdge", f => f.Join.Statements[^1] = new HJump(f.Branches[0]));
        Reject("EffectBeforeSharedConstructor", f => f.Join.Statements.Insert(0, f.Log("before-shared-ctor")));
        Reject("AliasExpressionTypeMismatch", f =>
            ((HLocal)f.ArgumentMoves[0].Value).Type = context.Int);

        int runtimeCases = emitted.Run();
        Console.WriteLine($"CONSTRUCTOR_JOIN_CALL_SMOKE_PASS checks={_checks} positive={_positive} negative={_negative} generated_il_runtime_cases={runtimeCases}");
    }

    private static void Accept(JoinFixture fixture)
    {
        HStmt[][] before = fixture.Branches.Select(b => b.Statements.ToArray()).ToArray();
        HStmt[] ending = fixture.Join.Statements.Skip(1).ToArray();
        ConstructorFolding.Run(fixture.Body, fixture.Context.Analysis, fixture.Context.Pipeline);
        Check(!fixture.Join.Statements.Contains(fixture.ConstructorCall), fixture.Name + ": one shared call removed");
        Check(fixture.Join.Statements.SequenceEqual(ending), fixture.Name + ": shared throw/return/effects retained");
        for (int i = 0; i < fixture.Branches.Length; i++)
        {
            HBlock branch = fixture.Branches[i];
            int at = fixture.AllocationIndices[i];
            Check(branch.Statements.Count == before[i].Length, fixture.Name + ": statement count retained");
            Check(branch.Statements[at] is HAssign
                {
                    Value: HNewObject { Constructor: var ctor }
                } && ReferenceEquals(ctor, fixture.Constructor), fixture.Name + ": exact own constructor");
            Check(branch.Statements[at].Address == before[i][at].Address, fixture.Name + ": allocation site retained");
            for (int j = 0; j < before[i].Length; j++)
                if (j != at)
                    Check(ReferenceEquals(branch.Statements[j], before[i][j]), fixture.Name + ": no motion of prefix or phi moves");
        }
        Check(fixture.Body.Problems.Count == 0, fixture.Name + ": no gap hidden");
        _positive++;
    }
}

internal sealed class FixtureContext
{
    private int _typeIndex = 100;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodPipeline Pipeline;
    internal readonly TypeSig Void, Object, String, Int, Bool, Exception;
    internal FixtureContext()
    {
        var image = new EmptyImage();
        var metadata = typeof(MetadataFile).GetConstructor(Program.Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(Program.Private, null,
            [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image,
            (MetadataFile)metadata.Invoke([System.Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        Analysis = new ProgramAnalysis(Model, new Helpers());
        Pipeline = new MethodPipeline(Analysis);
        Void = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        Object = Model.Sigs.Primitive(Il2CppTypeEnum.Object);
        String = Model.Sigs.Primitive(Il2CppTypeEnum.String);
        Int = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        Exception = NewType("Exception", "System", true).Sig;
    }
    internal TypeDef NewType(string name, string ns, bool core = false)
    {
        var type = new TypeDef
        {
            Index = _typeIndex++, Name = name, Namespace = ns, Flags = 1,
            Assembly = new AssemblyModel { Name = core ? "mscorlib" : "ConstructorJoinFixture" }
        };
        type.Sig = Model.Sigs.TypeDef(type);
        return type;
    }
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}

internal sealed class JoinFixture
{
    internal readonly FixtureContext Context;
    internal readonly string Name;
    internal readonly bool ActualException, LocalArguments;
    internal readonly string[] Names;
    internal readonly TypeDef Target;
    internal readonly MethodDef Caller, Constructor, BeforeMethod, PrepareMethod, AfterMethod;
    internal readonly FieldDef ExternalField;
    internal readonly HMethod Body;
    internal readonly HBlock Entry, Join;
    internal readonly HBlock[] Branches;
    internal readonly HVar SharedObject, SharedArgument;
    internal readonly HVar[] Fresh, ArgumentSources;
    internal readonly HAssign[] ReceiverMoves, ArgumentMoves;
    internal readonly int[] AllocationIndices;
    internal readonly HEval ConstructorCall;
    internal HCall Call => (HCall)ConstructorCall.Expression;

    internal JoinFixture(FixtureContext context, string name, int branches, bool actualException, bool localArguments)
    {
        Context = context; Name = name; ActualException = actualException; LocalArguments = localArguments;
        Names = Enumerable.Range(0, branches).Select(i => i switch { 0 => "edit", 1 => "isCommitted", _ => "modules" }).ToArray();
        Target = context.NewType(actualException ? "ArgumentNullException" : "Tracked",
            actualException ? "System" : "FixtureRuntime", actualException);
        TypeDef host = context.NewType("Host", "FixtureRuntime");
        Constructor = new MethodDef
        {
            DeclaringType = Target, Name = ".ctor", ReturnType = context.Void,
            Flags = 6 | MethodDef.SpecialName | MethodDef.RtSpecialName,
            Parameters = [new ParamDef { Position = 0, Name = "paramName", Type = context.String }]
        };
        Target.Methods = [Constructor];
        MethodDef Helper(string helperName, TypeSig result) => new()
        {
            DeclaringType = host, Name = helperName, ReturnType = result, Flags = MethodDef.Static | 6,
            Parameters = [new ParamDef { Position = 0, Name = "value", Type = context.String }]
        };
        BeforeMethod = Helper("Before", context.Void);
        PrepareMethod = Helper("Prepare", context.String);
        AfterMethod = Helper("After", context.Void);
        ExternalField = new FieldDef { DeclaringType = host, Name = "Published", Type = context.String, Attrs = 0x10 };
        Caller = new MethodDef
        {
            DeclaringType = host, Name = name, ReturnType = actualException ? context.Void : Target.Sig,
            Flags = MethodDef.Static | 6,
            Parameters = [new ParamDef { Position = 0, Name = "choice", Type = context.Int }]
        };
        Body = new HMethod { Method = Caller };
        SharedObject = Body.NewLocal(Target.Sig, "joined");
        SharedArgument = Body.NewLocal(context.String, "name");
        Fresh = new HVar[branches]; ArgumentSources = new HVar[branches];
        ReceiverMoves = new HAssign[branches]; ArgumentMoves = new HAssign[branches];
        AllocationIndices = new int[branches];
        Entry = new HBlock { Id = 0 };
        Join = new HBlock { Id = branches + 1 };
        Branches = Enumerable.Range(0, branches).Select(i => new HBlock { Id = i + 1 }).ToArray();
        Body.Blocks.Add(Entry); Body.Blocks.AddRange(Branches); Body.Blocks.Add(Join);
        HExpr choice = new HArg(0) { Type = context.Int };
        Entry.Statements.Add(branches == 1 ? new HJump(Branches[0]) :
            branches == 2 ? new HBranch(new HCompare(HCompareOp.Eq, choice, new HConst(0, context.Int)) { Type = context.Bool },
                Branches[0], Branches[1]) : new HSwitch(choice, Branches[..^1], Branches[^1]));
        for (int i = 0; i < branches; i++)
        {
            HBlock branch = Branches[i];
            Fresh[i] = Body.NewLocal(Target.Sig, "fresh");
            ArgumentSources[i] = Body.NewLocal(context.String, "arg");
            branch.Statements.Add(localArguments ?
                new HAssign(L(ArgumentSources[i]), Prepare(Names[i])) : Log("before:" + Names[i]));
            AllocationIndices[i] = branch.Statements.Count;
            branch.Statements.Add(new HAssign(L(Fresh[i]),
                new HTypeExpr(HTypeOp.Allocate, Target.Sig, null) { Type = Target.Sig })
                { Address = 0x1000UL + (ulong)i * 0x100 });
            ReceiverMoves[i] = new HAssign(L(SharedObject), L(Fresh[i]));
            ArgumentMoves[i] = new HAssign(L(SharedArgument),
                localArguments ? L(ArgumentSources[i]) : new HConst(Names[i], context.String));
            branch.Statements.Add(ReceiverMoves[i]); branch.Statements.Add(ArgumentMoves[i]);
            branch.Statements.Add(new HJump(Join));
        }
        ConstructorCall = new HEval(new HCall
        {
            Method = Constructor, This = L(SharedObject), Arguments = [L(SharedArgument)], Type = context.Void
        }) { Address = 0x2000 };
        Join.Statements.Add(ConstructorCall);
        if (actualException) Join.Statements.Add(new HThrow(L(SharedObject)));
        else
        {
            Join.Statements.Add(new HEval(new HCall
            {
                Method = AfterMethod, Arguments = [L(SharedArgument)], Type = context.Void
            }));
            Join.Statements.Add(new HReturn(L(SharedObject)));
        }
    }

    internal static HLocal L(HVar variable) => new(variable) { Type = variable.Type };
    internal HCall Prepare(string name) => new()
    {
        Method = PrepareMethod, Arguments = [new HConst(name, Context.String)], Type = Context.String
    };
    internal HStmt Log(string value) => new HEval(new HCall
    {
        Method = BeforeMethod, Arguments = [new HConst(value, Context.String)], Type = Context.Void
    });
    internal void AfterAllocation(int branch, HStmt statement) =>
        Branches[branch].Statements.Insert(AllocationIndices[branch] + 1, statement);

    internal void AddEh(HBlock boundary, bool handlerBoundary)
    {
        HBlock exit = new() { Id = Body.Blocks.Count + 2, Statements = [new HReturn(null)] };
        HBlock protectedEntry = handlerBoundary ? new HBlock { Id = Body.Blocks.Count, Scope = 0, Statements = [new HJump(exit)] } : boundary;
        HBlock handler = handlerBoundary ? boundary : new HBlock { Id = Body.Blocks.Count + 1, Scope = 1, Statements = [new HJump(exit)] };
        if (!Body.Blocks.Contains(protectedEntry)) Body.Blocks.Add(protectedEntry);
        if (!Body.Blocks.Contains(handler)) Body.Blocks.Add(handler);
        Body.Blocks.Add(exit);
        Body.TryRegions[0] = new HTryRegion
        {
            Index = 0, Outer = -1, Entry = protectedEntry, HandlerEntry = handler,
            Exception = Body.NewLocal(Context.Exception, "caught")
        };
    }

    internal void AddUnrelatedEh()
    {
        HBlock protectedEntry = new() { Id = Body.Blocks.Count, Scope = 0 };
        Body.Blocks.Add(protectedEntry);
        AddEh(protectedEntry, false);
        HBlock exit = Body.Blocks[^1];
        protectedEntry.Statements.Add(new HJump(exit));
    }

    internal void AddEscapedTailSource(string kind)
    {
        HVar source = Body.NewLocal(Context.Int, "sourceU"), merged = Body.NewLocal(Context.Int, "otherMerged");
        Branches[0].Statements.Insert(0, new HAssign(L(source), new HConst(7, Context.Int)));
        AllocationIndices[0]++;
        AfterAllocation(0, new HAssign(L(merged), L(source)));
        HExpr address = new HAddressOf(L(source)) { Type = Context.Model.Sigs.ByRef(Context.Int) };
        HExpr Capture(TypeSig result) => new HOpaque("capture_existing_address", address) { Type = result };
        HBlock escaped = new() { Id = Body.Blocks.Count };
        escaped.Statements.Add(kind switch
        {
            "branch" => new HBranch(Capture(Context.Bool), Entry, Entry),
            "return" => new HReturn(Capture(Target.Sig)),
            "throw" => new HThrow(Capture(Context.Object)),
            "switch" => new HSwitch(Capture(Context.Int), [Entry], Entry),
            _ => throw new InvalidOperationException(kind)
        });
        Body.Blocks.Add(escaped);
        Program.Check(!source.AddressTaken, "syntactic escape fixture deliberately leaves summary flag false");
    }
}

public static class RuntimeProbe
{
    public static readonly List<string> Events = [];
    public static string? ThrowInConstructor, ThrowPreparing, ThrowBefore;
    public static int Constructed;
    public static void Reset()
    {
        Events.Clear(); Constructed = 0;
        ThrowInConstructor = null; ThrowPreparing = null; ThrowBefore = null;
    }
    public static void Before(string value)
    {
        Events.Add(value);
        if (value == ThrowBefore) throw new ArgumentPreparationFailure(value);
    }
    public static string Prepare(string value)
    {
        Events.Add("arg:" + value);
        if (value == ThrowPreparing) throw new ArgumentPreparationFailure(value);
        return value;
    }
    public static void Construct(string value)
    {
        Constructed++; Events.Add("ctor:" + value);
        if (value == ThrowInConstructor) throw new ConstructorFailure(value);
    }
    public static void After(string value) => Events.Add("after:" + value);
}

public sealed class ConstructorFailure(string name) : Exception(name);
public sealed class ArgumentPreparationFailure(string name) : Exception(name);

internal sealed class EmittedFixtures : IDisposable
{
    private readonly AssemblyDefinition _assembly;
    private readonly ModuleDefinition _core;
    private readonly TypeDefinition _host, _tracked, _argumentNull;
    private readonly MethodDefinition _trackedCtor, _argumentNullCtor;
    private readonly Dictionary<string, MethodDefinition> _helpers = [];
    private readonly List<JoinFixture> _fixtures = [];
    internal EmittedFixtures()
    {
        string name = "ConstructorJoin_" + Guid.NewGuid().ToString("N");
        _assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name, new Version(1, 0)), name, ModuleKind.Dll);
        ModuleDefinition module = _assembly.MainModule;
        _host = new TypeDefinition("FixtureRuntime", "Host", CTypeAttributes.Public | CTypeAttributes.Abstract | CTypeAttributes.Sealed, module.TypeSystem.Object);
        _tracked = new TypeDefinition("FixtureRuntime", "Tracked", CTypeAttributes.Public | CTypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(_host); module.Types.Add(_tracked);
        var nameField = new FieldDefinition("Name", Mono.Cecil.FieldAttributes.Public, module.TypeSystem.String);
        _tracked.Fields.Add(nameField);
        _trackedCtor = new MethodDefinition(".ctor", CMethodAttributes.Public | CMethodAttributes.HideBySig |
            CMethodAttributes.SpecialName | CMethodAttributes.RTSpecialName, module.TypeSystem.Void);
        _trackedCtor.Parameters.Add(new ParameterDefinition("name", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String));
        _tracked.Methods.Add(_trackedCtor);
        ILProcessor il = _trackedCtor.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0);
        il.Emit(OpCodes.Call, module.ImportReference(typeof(object).GetConstructor(System.Type.EmptyTypes)!));
        il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Stfld, nameField);
        il.Emit(OpCodes.Ldarg_1); il.Emit(OpCodes.Call, module.ImportReference(typeof(RuntimeProbe).GetMethod(nameof(RuntimeProbe.Construct))!));
        il.Emit(OpCodes.Ret);
        foreach (string helper in new[] { "Before", "Prepare", "After" })
        {
            var method = new MethodDefinition(helper, CMethodAttributes.Public | CMethodAttributes.Static,
                helper == "Prepare" ? module.TypeSystem.String : module.TypeSystem.Void);
            method.Parameters.Add(new ParameterDefinition("value", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.String));
            _host.Methods.Add(method);
            ILProcessor body = method.Body.GetILProcessor();
            body.Emit(OpCodes.Ldarg_0);
            body.Emit(OpCodes.Call, module.ImportReference(typeof(RuntimeProbe).GetMethod(helper)!));
            body.Emit(OpCodes.Ret);
            _helpers.Add(helper, method);
        }
        _core = ModuleDefinition.ReadModule(typeof(ArgumentNullException).Assembly.Location);
        _argumentNull = _core.GetType("System.ArgumentNullException");
        _argumentNullCtor = _argumentNull.Methods.Single(m => m.Name == ".ctor" && !m.IsStatic &&
            m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.String");
    }

    internal void Add(JoinFixture fixture)
    {
        ModuleDefinition module = _assembly.MainModule;
        TypeDefinition target = fixture.ActualException ? _argumentNull : _tracked;
        var method = new MethodDefinition(fixture.Name, CMethodAttributes.Public | CMethodAttributes.Static,
            fixture.ActualException ? module.TypeSystem.Void : _tracked);
        method.Parameters.Add(new ParameterDefinition("choice", Mono.Cecil.ParameterAttributes.None, module.TypeSystem.Int32));
        _host.Methods.Add(method);
        var emitter = new AssemblyEmitter(fixture.Context.Model);
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var methods = (Dictionary<MethodDef, MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods", Program.Private)!.GetValue(emitter)!;
        types.Add(fixture.Caller.DeclaringType, _host); types.Add(fixture.Target, target);
        methods.Add(fixture.Caller, method);
        methods.Add(fixture.Constructor, fixture.ActualException ? _argumentNullCtor : _trackedCtor);
        methods.Add(fixture.BeforeMethod, _helpers["Before"]);
        methods.Add(fixture.PrepareMethod, _helpers["Prepare"]);
        methods.Add(fixture.AfterMethod, _helpers["After"]);
        string? error = new BodyEmitter(emitter, fixture.Context.Model).Emit(fixture.Caller, fixture.Body);
        Program.Check(error == null, "production BodyEmitter: " + fixture.Name + " " + error);
        Program.Check(method.Body.Instructions.Count(i => i.OpCode.Code == Code.Newobj &&
            i.Operand is MethodReference called && called.DeclaringType.FullName == target.FullName) == fixture.Branches.Length,
            fixture.Name + ": one static newobj per predecessor");
        Program.Check(!method.Body.Instructions.Any(i => i.OpCode.Code == Code.Call &&
            i.Operand is MethodReference called && (called.Name == ".ctor" || called.Name == "GetUninitializedObject")),
            fixture.Name + ": no raw allocation or direct constructor call remains");
        _fixtures.Add(fixture);
    }

    internal int Run()
    {
        using var stream = new MemoryStream();
        _assembly.Write(stream);
        Type host = System.Reflection.Assembly.Load(stream.ToArray()).GetType("FixtureRuntime.Host", true)!;
        int cases = 0;
        foreach (JoinFixture fixture in _fixtures)
        {
            MethodInfo method = host.GetMethod(fixture.Name)!;
            for (int choice = 0; choice < fixture.Names.Length; choice++)
            {
                string name = fixture.Names[choice];
                string first = fixture.LocalArguments ? "arg:" + name : "before:" + name;
                RuntimeProbe.Reset();
                if (fixture.ActualException)
                {
                    Exception thrown = Capture(method, choice);
                    Program.Check(thrown is ArgumentNullException ex && ex.ParamName == name,
                        fixture.Name + ": real ArgumentNullException paramName");
                    Program.Check(RuntimeProbe.Events.SequenceEqual(new[] { first }), fixture.Name + ": prefix before throw");
                    cases++;
                    continue;
                }
                object one = method.Invoke(null, [choice])!;
                Program.Check((string?)one.GetType().GetField("Name")!.GetValue(one) == name,
                    fixture.Name + ": constructor argument selected by predecessor");
                Program.Check(RuntimeProbe.Constructed == 1 &&
                    RuntimeProbe.Events.SequenceEqual(new[] { first, "ctor:" + name, "after:" + name }),
                    fixture.Name + ": exactly one constructor and original effect ordering");
                cases++;
                RuntimeProbe.Reset();
                object two = method.Invoke(null, [choice])!;
                Program.Check(!ReferenceEquals(one, two) && RuntimeProbe.Constructed == 1, fixture.Name + ": fresh allocation");
                cases++;
                RuntimeProbe.Reset(); RuntimeProbe.ThrowInConstructor = name;
                Program.Check(Capture(method, choice) is ConstructorFailure &&
                    RuntimeProbe.Events.SequenceEqual(new[] { first, "ctor:" + name }) && RuntimeProbe.Constructed == 1,
                    fixture.Name + ": constructor exception prevents following effect");
                cases++;
                RuntimeProbe.Reset();
                if (fixture.LocalArguments) RuntimeProbe.ThrowPreparing = name;
                else RuntimeProbe.ThrowBefore = first;
                Program.Check(Capture(method, choice) is ArgumentPreparationFailure &&
                    RuntimeProbe.Events.SequenceEqual(new[] { first }) && RuntimeProbe.Constructed == 0,
                    fixture.Name + ": preceding exception still prevents construction");
                cases++;
            }
        }
        return cases;
    }

    private static Exception Capture(MethodInfo method, int choice)
    {
        try { method.Invoke(null, [choice]); }
        catch (TargetInvocationException exception) when (exception.InnerException != null) { return exception.InnerException!; }
        throw new InvalidOperationException("Expected generated method to throw.");
    }
    public void Dispose() { _core.Dispose(); _assembly.Dispose(); }
}
