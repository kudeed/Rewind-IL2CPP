using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class BuilderHooks
{
    private static int _nextCaller = 100;
    internal static int Run()
    {
        // Real constructors initialize every dictionary and dependency. This image has no native bytes,
        // sections, functions or files; no model load, discovery or method recovery is performed.
        Il2CppModel model = EmptyModel();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        int checks = 0;

        void Extend(Type clr, VT width, bool zero, bool expectWhole, bool wrongDeclaredArgument = false)
        {
            var f = new Fixture(clr);
            using var context = new Context(model, program, f, wrongDeclaredArgument);
            var source = new Node { Id = 1, Op = Op.Param, Type = width };
            context.Semantics[source] = new SVal(f.Value);
            var conversion = new Node { Id = 2, Op = zero ? Op.ZExt : Op.SExt, Type = VT.I32, In = [source] };
            var value = (SVal)Invoke(context.Builder, "ExtendSem", conversion)!;
            if (wrongDeclaredArgument)
            {
                Require(value.Expr is HConv { Operand: HArg }, "A false aggregate annotation must remain rejected by the numeric operand guard.");
                Require(!ReferenceEquals(value.Expr, f.Value), "Invalid argument declaration bypassed the guard.");
            }
            else if (expectWhole)
            {
                Require(ReferenceEquals(value.Expr, f.Value) && ReferenceEquals(value.Expr.Type, f.Type),
                    "ExtendSem lost a complete typed nullable carrier.");
            }
            else
            {
                Require(value.Expr is HCall { Method.Name: "get_HasValue", This: HArg, Arguments.Length: 0 } call &&
                    ReferenceEquals(call.Method, f.Getter0) && call.Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean },
                    "ExtendSem did not project the exact public nullable flag.");
            }
            checks++;
        }

        Extend(typeof(bool?), VT.I16, zero: true, expectWhole: true);
        Extend(typeof(bool?), VT.I16, zero: false, expectWhole: true);
        Extend(typeof(bool?), VT.I8, zero: true, expectWhole: false);
        Extend(typeof(ProbeEnum?), VT.I8, zero: true, expectWhole: false);
        Extend(typeof(bool?), VT.I16, zero: true, expectWhole: false, wrongDeclaredArgument: true);

        // Exercise the real StoreParts and ExtractPart hooks, including their observable statement order.
        // Reversing the destination locations intentionally makes the two writes alias the source. Without
        // the whole-value snapshot the second component could see the value written by the first store.
        foreach (Type clr in new[] { typeof(System.Drawing.Point), typeof((int, int)) })
        {
            var f = new Fixture(clr);
            using var context = new Context(model, program, f);
            var source = new Node { Id = 1, Op = Op.Param, Type = VT.I64 };
            context.Semantics[source] = new SVal(f.Value);
            HField Target(int field) => new() { Object = f.Value, Field = f.Definition.Fields[field],
                DeclaringType = f.Type, Type = f.Layout.Fields[field].Type };
            List<Part> destinations = [new(0, 4, Target(1)), new(4, 4, Target(0))];
            Invoke(context.Builder, "StoreParts", destinations, source, 0x1234UL);
            List<HStmt> statements = context.Block.Statements;
            Require(statements.Count == 3 && statements[0] is HAssign { Target: HLocal, Value: HArg },
                "StoreParts must capture the entire source before either aliased store.");
            HVar snapshot = ((HLocal)((HAssign)statements[0]).Target).Variable;
            Require(ReferenceEquals(snapshot.Type, f.Type), "Snapshot must retain the exact aggregate type.");
            for (int i = 0; i < 2; i++)
            {
                var assignment = statements[i + 1] as HAssign ?? throw new Exception("Expected component store.");
                Require(ReferenceEquals(assignment.Target, destinations[i].Value), "StoreParts reordered its destination stores.");
                HExpr? receiver = assignment.Value switch { HCall call => call.This, HField field => field.Object, _ => null };
                Require(receiver is HLocal local && ReferenceEquals(local.Variable, snapshot),
                    "Component reads must use the same saved value, not the mutated source.");
                if (clr == typeof(System.Drawing.Point))
                    Require(assignment.Value is HCall call && (call.Method.Flags & MethodDef.AccessMask) == 6,
                        "Private component must remain a public getter call.");
                else
                    Require(assignment.Value is HField field && (field.Field.Attrs & FieldDef.AccessMask) == 6,
                        "Public component must be a legal field read.");
                Require(assignment.Address == 0x1234UL, "Source native location was lost.");
            }
            checks++;
        }
        return checks;
    }

    internal static void RunV12WholeAggregateCallArgument()
    {
        Il2CppModel model = EmptyModel();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        WholeAggregateCallArgumentCases.Run(model, program);
    }

    internal static void RunV12AggregateTail()
    {
        Il2CppModel model = EmptyModel();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        AggregateTailWordCases.Run(model, program);
    }

    internal static void RunV13ArrayAddressPhi()
    {
        Il2CppModel model = EmptyModel();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        ArrayAddressPhiHooks.Run(model, program);
    }

    internal static void RunV13AggregatePointer()
    {
        Il2CppModel model = EmptyModel();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        AggregatePointerWordHooks.Run(model, program);
    }

    internal static void RunV12AggregateReference()
    {
        Il2CppModel model = EmptyModel();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        AggregateReferenceWordHooks.Run(model, program);
    }

    internal static void RunB18Snapshot() => RunB18("B18_SNAPSHOT", ValuePartsHooks.Run, runtime: true);
    internal static void RunB18PairedFrame() => RunB18("B18_PAIRED_FRAME", PairedFrameHooks.Run, runtime: false);

    private static void RunB18(string name, Func<Il2CppModel, ProgramAnalysis, int> run, bool runtime)
    {
        if (!BitConverter.IsLittleEndian) throw new PlatformNotSupportedException("ARM64 fixtures require little endian.");
        Il2CppModel model = EmptyModel();
        var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        ValueHookSupport.ResetChecks();
        int cases = run(model, program);
        string sha = Convert.ToHexStringLower(System.Security.Cryptography.SHA256.HashData(File.ReadAllBytes(typeof(ProgramAnalysis).Assembly.Location)));
        Console.WriteLine($"{name}_PASS checks={ValueHookSupport.Checks} runtime_cases={(runtime ? cases : 0)} shape_cases={(runtime ? ValuePartsHooks.ShapeCases : cases)} inherited_cases=0 analysis_sha256={sha}");
    }

    private static void Require(bool value, string message) { if (!value) throw new Exception(message); }
    internal static object? Invoke(HirBuilder builder, string name, params object[] arguments) =>
        (typeof(HirBuilder).GetMethod(name, BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new Exception("Builder fixture hook changed: " + name)).Invoke(builder, arguments);
    internal static T Field<T>(HirBuilder builder, string name) =>
        (T)(typeof(HirBuilder).GetField(name, BindingFlags.Instance | BindingFlags.NonPublic)
            ?? throw new Exception("Builder fixture state changed: " + name)).GetValue(builder)!;

    internal sealed class Context : IDisposable
    {
        internal readonly HirBuilder Builder;
        internal readonly HBlock Block = new() { Id = 0 };
        internal readonly Dictionary<Node, Sem> Semantics;
        private readonly ProgramAnalysis _program;
        private readonly FieldDef[] _fields;

        internal Context(Il2CppModel model, ProgramAnalysis program, Fixture f, bool wrongDeclaredArgument = false)
            : this(model, program, wrongDeclaredArgument ? model.Sigs.Primitive(Il2CppTypeEnum.I8) : f.Type, f.Layout.Fields)
        {
            foreach (var proof in f.ProvenGetters) program.Kept.Getters[proof.Key] = proof.Value;
        }

        internal Context(Il2CppModel model, ProgramAnalysis program, TypeSig argument, IReadOnlyList<FieldSlot> fields)
        {
            _program = program;
            _fields = fields.Select(slot => slot.Field).ToArray();
            // Recorded native offsets are object-header-relative; generic layouts use the ordinary
            // LayoutCalculator with the concrete type arguments instead.
            foreach (FieldSlot slot in fields) slot.Field.Offset = 16 + slot.Offset;
            var caller = new TypeDef { Index = ++_nextCaller, Name = "ProjectionHookCaller", Flags = 1,
                Assembly = new AssemblyModel { Name = "ProjectionHookFixture" } };
            caller.Sig = model.Sigs.TypeDef(caller);
            var method = new MethodDef { Name = "Probe", DeclaringType = caller, Flags = MethodDef.Static | 6,
                ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [new ParamDef { Position = 0, Type = argument }] };
            var native = new Block { Id = 0 };
            var function = new Function { Regs = RegisterModel.Arm64, Blocks = [native] };
            MethodAbi abi = program.Abi.For(method, [], []);
            Builder = new HirBuilder(program, new LiftedMethod { Method = method, Abi = abi, Function = function });
            Semantics = Field<Dictionary<Node, Sem>>(Builder, "_sem");
            typeof(HirBuilder).GetField("_cur", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(Builder, Block);
            typeof(HirBuilder).GetField("_block", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(Builder, native);
            Field<HMethod>(Builder, "_h").Blocks.Add(Block);
        }

        public void Dispose()
        {
            foreach (FieldDef field in _fields) _program.Kept.Getters.TryRemove(field, out _);
        }
    }

    private static Il2CppModel EmptyModel()
    {
        var image = new EmptyImage();
        var metadataConstructor = typeof(MetadataFile).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic,
            binder: null, types: [typeof(byte[]), typeof(int), typeof(int)], modifiers: null)
            ?? throw new Exception("MetadataFile fixture constructor changed.");
        var binaryConstructor = typeof(Il2CppBinary).GetConstructor(BindingFlags.Instance | BindingFlags.NonPublic,
            binder: null, types: [typeof(NativeImage), typeof(int)], modifiers: null)
            ?? throw new Exception("Il2CppBinary fixture constructor changed.");
        var metadata = (MetadataFile)metadataConstructor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)binaryConstructor.Invoke([image, MetaVersion.V31_1]);
        return new Il2CppModel(image, metadata, binary);
    }

    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
