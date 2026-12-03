using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static readonly Op[] IntegerOps = [Op.CmpEq, Op.CmpNe, Op.CmpLtS, Op.CmpLeS, Op.CmpLtU, Op.CmpLeU];
    private static readonly (ulong A, ulong B)[] Pairs32 =
    [
        (0, 0x80000000), (0x3f800000, 0x40000000), (0xbf800000, 0xc0000000),
        (0x80000000, 0x3f800000), (0x7f800000, 0x7f7fffff), (0xff800000, 0x7f800000),
        (0x7fc00001, 0x7fc00001), (0x7fc00001, 0x7fc00002), (0x7f800001, 0x7f800000),
        (0xffc00001, 0x7fc00001), (1, 0), (0xffffffff, 0x80000000),
    ];
    private static readonly (ulong A, ulong B)[] Pairs64 =
    [
        (0, 0x8000000000000000), (0x3ff0000000000000, 0x4000000000000000),
        (0xbff0000000000000, 0xc000000000000000), (0x8000000000000000, 0x3ff0000000000000),
        (0x7ff0000000000000, 0x7fefffffffffffff), (0xfff0000000000000, 0x7ff0000000000000),
        (0x7ff8000000000001, 0x7ff8000000000001), (0x7ff8000000000001, 0x7ff8000000000002),
        (0x7ff0000000000001, 0x7ff0000000000000), (0xfff8000000000001, 0x7ff8000000000001),
        (1, 0), (ulong.MaxValue, 0x8000000000000000),
    ];
    private static void Check(bool condition, string why)
    {
        assertions++; if (!condition) throw new InvalidOperationException(why);
    }
    private static object Get(object target, string field) => target.GetType().GetField(field, All)!.GetValue(target)!;
    private static void Set(object target, string field, object value) => target.GetType().GetField(field, All)!.SetValue(target, value);
    private static object Val(HExpr value) => Activator.CreateInstance(
        typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal")!, All, null, [value], null)!;
    private static bool Float(TypeSig? type) => type is PrimitiveSig { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 };
    private static object Box(ulong bits, bool wide) =>
        wide ? (object)BitConverter.UInt64BitsToDouble(bits) : BitConverter.UInt32BitsToSingle((uint)bits);

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x1000, SectionFlags.Read));
        }
    }

    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner;
        private readonly List<MethodDef> methods = [];
        private readonly List<(MethodDef Method, MethodInfo Clr)> bridges = [];
        public readonly Dictionary<MethodDef, HMethod> Hirs = [];
        private ProgramAnalysis? analysis;
        public ProgramAnalysis Analysis => analysis ??= new ProgramAnalysis(Model, new Helpers());
        public TypeSig P(Il2CppTypeEnum type) => Model.Sigs.Primitive(type);

        public Fixture(bool converter)
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            string name = "IntegerFloatComparisonFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            Model.Assemblies = [Assembly];
            Owner = DefineType("Fixture", "Comparisons");
            TypeDef math = DefineType("System", "Math");
            Bridge(math, "Abs", P(Il2CppTypeEnum.R4), P(Il2CppTypeEnum.R4), typeof(Math), typeof(float));
            Bridge(math, "Abs", P(Il2CppTypeEnum.R8), P(Il2CppTypeEnum.R8), typeof(Math), typeof(double));
            if (converter)
            {
                TypeDef bits = DefineType("System", "BitConverter");
                Bridge(bits, "SingleToInt32Bits", P(Il2CppTypeEnum.I4), P(Il2CppTypeEnum.R4), typeof(BitConverter), typeof(float));
                Bridge(bits, "DoubleToInt64Bits", P(Il2CppTypeEnum.I8), P(Il2CppTypeEnum.R8), typeof(BitConverter), typeof(double));
            }
        }
        private TypeDef DefineType(string ns, string name)
        {
            int index = Assembly.Types.Count;
            var type = new TypeDef { Index = index, Token = 0x02000001U + (uint)index, Assembly = Assembly,
                Namespace = ns, Name = name, Flags = TypeDef.Sealed | 1 };
            type.Sig = Model.Sigs.TypeDef(type);
            Assembly.Types.Add(type); Model.Types = Assembly.Types.ToArray();
            ((Dictionary<string, TypeDef>)Get(Model, "_typesByName"))[type.ReflectionName] = type;
            return type;
        }
        private void Bridge(TypeDef owner, string name, TypeSig result, TypeSig argument, Type clrType, Type clrArgument)
        {
            MethodDef method = Method(owner, name, result, [argument]);
            bridges.Add((method, clrType.GetMethod(name, [clrArgument])!));
        }
        public MethodDef Method(TypeDef owner, string name, TypeSig result, params TypeSig[] parameters)
        {
            int index = methods.Count;
            var method = new MethodDef { Index = index, Token = 0x06000001U + (uint)index,
                DeclaringType = owner, Name = name, ReturnType = result, Flags = 0x16,
                ImplFlags = 8, Slot = MethodDef.InvalidSlot,
                Parameters = parameters.Select((t, i) => new ParamDef { Index = i, Position = i, Name = "arg" + i, Type = t }).ToArray() };
            methods.Add(method); owner.Methods = owner.Methods.Append(method).ToArray(); Model.Methods = methods.ToArray();
            return method;
        }
        public Type Emit()
        {
            var emitter = new AssemblyEmitter(Model); emitter.Build();
            foreach (TypeDef type in Model.Types) emitter[type].BaseType = emitter[type].Module.ImportReference(typeof(object));
            // Fixture framework declarations forward to the real CLR library. The comparison bodies themselves
            // are emitted only by the production BodyEmitter from the production HirBuilder results.
            foreach (var (method, clr) in bridges)
            {
                var target = emitter[method]; target.Body.Instructions.Clear();
                ILProcessor il = target.Body.GetILProcessor();
                il.Append(il.Create(OpCodes.Ldarg_0));
                il.Append(il.Create(OpCodes.Call, target.Module.ImportReference(clr)));
                il.Append(il.Create(OpCodes.Ret));
            }
            using var coreLibrary = EmissionCoreLibrary.Attach(Model, emitter);
            foreach (var (method, hir) in Hirs)
                Check(new BodyEmitter(emitter, Model).Emit(method, hir) == null, "Production body emits: " + method.Name);
            using var stream = new MemoryStream(); emitter.Assemblies[Assembly].Write(stream);
            return System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Comparisons", true)!;
        }
    }

    private sealed class Scene
    {
        public readonly Fixture Fixture;
        public readonly MethodDef Method;
        public readonly Function Function = new() { Address = 0x2000, End = 0x2100, Regs = RegisterModel.Arm64 };
        public readonly Block Block = new() { Id = 0, Start = 0x2000, End = 0x2100 };
        private readonly List<(Node Node, int Argument)> arguments = [];
        public Scene(Fixture fixture, string name, params TypeSig[] parameters)
        {
            Fixture = fixture; Method = fixture.Method(fixture.Owner, name, fixture.P(Il2CppTypeEnum.Boolean), parameters);
            Function.Blocks.Add(Block);
        }
        public Node Argument(int index, VT type)
        {
            Node n = Function.NewNode(Op.Param, type, null); n.Imm = index;
            Function.Params[index] = n; arguments.Add((n, index)); return n;
        }
        public Node Constant(long value, VT type)
        {
            Node n = Function.NewNode(Op.Const, type, null); n.Imm = value; return n;
        }
        public Node Add(Op op, VT type, params Node[] inputs)
        {
            Node n = Function.NewNode(op, type, Block, inputs); Block.Nodes.Add(n); return n;
        }
        public HExpr Finish(Node result)
        {
            Add(Op.Return, VT.None, result);
            var builder = new HirBuilder(Fixture.Analysis, new LiftedMethod
            {
                Method = Method, Function = Function, Abi = Fixture.Analysis.Abi.For(Method, [], []),
                Normalization = new NormalizeResult(),
            });
            var hir = (HMethod)Get(builder, "_h"); var output = new HBlock { Id = 0 }; hir.Blocks.Add(output);
            Set(builder, "_block", Block); Set(builder, "_cur", output);
            IDictionary semantics = (IDictionary)Get(builder, "_sem");
            foreach (var (node, index) in arguments)
                semantics[node] = Val(new HArg(index) { Type = Method.Parameters[index].Type });
            HExpr value = (HExpr)typeof(HirBuilder).GetMethod("Value", All)!.Invoke(builder, [result])!;
            output.Statements.Add(new HReturn(value));
            Check(hir.Problems.Count == 0, "Only proved scalar views are used: " + Method.Name);
            Fixture.Hirs.Add(Method, hir); return value;
        }
    }

    private static string Pair(Fixture f, Op op, bool wide, bool held = false)
    {
        string name = (held ? "Held" : "Bits") + (wide ? "64" : "32") + op;
        VT integer = wide ? VT.I64 : VT.I32, floating = wide ? VT.F64 : VT.F32;
        TypeSig type = f.P(wide ? Il2CppTypeEnum.R8 : Il2CppTypeEnum.R4);
        var s = new Scene(f, name, type, type);
        Node a = s.Argument(0, held ? integer : floating), b = s.Argument(1, held ? integer : floating);
        if (!held) { a = s.Add(Op.FToBits, integer, a); b = s.Add(Op.FToBits, integer, b); }
        HExpr value = s.Finish(s.Add(op, VT.I1, a, b));
        Check(value is HCompare c && !Float(c.Left.Type) && !Float(c.Right.Type),
            "Integer compare operates on reinterpreted bits, not floating values: " + name);
        return name;
    }

    private static string Absolute(Fixture f, bool wide, bool parameterThreshold)
    {
        string name = "Abs" + (wide ? "64" : "32") + (parameterThreshold ? "Mixed" : "Literal");
        VT integer = wide ? VT.I64 : VT.I32, floating = wide ? VT.F64 : VT.F32;
        TypeSig type = f.P(wide ? Il2CppTypeEnum.R8 : Il2CppTypeEnum.R4);
        var s = parameterThreshold ? new Scene(f, name, f.P(wide ? Il2CppTypeEnum.I8 : Il2CppTypeEnum.I4), type) : new Scene(f, name, type);
        Node input = s.Argument(parameterThreshold ? 1 : 0, floating);
        Node bits = s.Add(Op.FToBits, integer, input);
        Node absolute = s.Add(Op.And, integer, bits, s.Constant(wide ? long.MaxValue : int.MaxValue, integer));
        long infinity = wide ? 0x7ff0000000000000L : 0x7f800000L;
        Node threshold = parameterThreshold ? s.Argument(0, integer) : s.Constant(infinity, integer);
        HExpr value = s.Finish(s.Add(Op.CmpLtU, VT.I1, threshold, absolute));
        Check(value is HCompare c && !Float(c.Left.Type) && !Float(c.Right.Type),
            "Native absolute-bit threshold stays an integer comparison: " + name);
        return name;
    }

    private static bool Oracle(Op op, ulong a, ulong b, bool wide)
    {
        if (!wide) { a &= uint.MaxValue; b &= uint.MaxValue; }
        long sa = wide ? unchecked((long)a) : unchecked((int)(uint)a);
        long sb = wide ? unchecked((long)b) : unchecked((int)(uint)b);
        return op switch
        {
            Op.CmpEq => a == b, Op.CmpNe => a != b,
            Op.CmpLtS => sa < sb, Op.CmpLeS => sa <= sb,
            Op.CmpLtU => a < b, Op.CmpLeU => a <= b, _ => throw new ArgumentException("Integer comparison required"),
        };
    }
    private static bool Run(Type type, string method, params object?[] args) => (bool)type.GetMethod(method)!.Invoke(null, args)!;

    private static void Clr()
    {
        var f = new Fixture(true);
        var pairs = new List<(string Name, Op Op, bool Wide)>();
        var absolute = new List<(string Name, bool Wide, bool Parameter)>();
        foreach (bool wide in new[] { false, true })
        {
            foreach (Op op in IntegerOps) pairs.Add((Pair(f, op, wide), op, wide));
            foreach (Op op in new[] { Op.CmpEq, Op.CmpLtU }) pairs.Add((Pair(f, op, wide, true), op, wide));
            foreach (bool parameter in new[] { false, true }) absolute.Add((Absolute(f, wide, parameter), wide, parameter));
        }
        Type output = f.Emit();
        foreach (var (name, op, wide) in pairs)
            foreach (var (a, b) in wide ? Pairs64 : Pairs32)
                Check(Run(output, name, Box(a, wide), Box(b, wide)) == Oracle(op, a, b, wide),
                    "CLR matches independent integer bits including signed zero, NaN payload and sign: " + name);
        foreach (var (name, wide, parameter) in absolute)
            foreach (ulong bits in (wide ? Pairs64 : Pairs32).SelectMany(p => new[] { p.A, p.B }).Distinct())
            {
                ulong sign = wide ? 0x8000000000000000UL : 0x80000000UL;
                ulong infinity = wide ? 0x7ff0000000000000UL : 0x7f800000UL;
                object threshold = wide ? (object)unchecked((long)infinity) : unchecked((int)infinity);
                object?[] args = parameter ? [threshold, Box(bits, wide)] : [Box(bits, wide)];
                Check(Run(output, name, args) == (infinity < (bits & (sign - 1))),
                    "CLR preserves native integer NaN/absolute threshold: " + name);
            }
    }

    private static void Boundaries()
    {
        var fallback = new Fixture(false);
        var fallbackCases = new List<(string Name, Op Op, bool Wide)>();
        foreach (bool wide in new[] { false, true })
            foreach (Op op in new[] { Op.CmpEq, Op.CmpLtU })
                fallbackCases.Add((Pair(fallback, op, wide), op, wide));
        Type fallbackType = fallback.Emit();
        foreach (var (name, op, wide) in fallbackCases)
            foreach (var (a, b) in wide ? Pairs64 : Pairs32)
                Check(Run(fallbackType, name, Box(a, wide), Box(b, wide)) == Oracle(op, a, b, wide),
                    "Same-width address reinterpretation fallback preserves bits: " + name);

        var controls = new Fixture(true);
        var floatCases = new List<(string Name, Op Op, bool Wide)>();
        foreach (bool wide in new[] { false, true })
            foreach (Op op in new[] { Op.FCmpEq, Op.FCmpLt, Op.FCmpLe })
            {
                string name = "Float" + (wide ? "64" : "32") + op;
                TypeSig type = controls.P(wide ? Il2CppTypeEnum.R8 : Il2CppTypeEnum.R4);
                var s = new Scene(controls, name, type, type);
                VT vt = wide ? VT.F64 : VT.F32;
                HExpr value = s.Finish(s.Add(op, VT.I1, s.Argument(0, vt), s.Argument(1, vt)));
                Check(value is HCompare c && Float(c.Left.Type) && Float(c.Right.Type), "True floating comparisons retain their domain");
                floatCases.Add((name, op, wide));
            }
        var narrow = new List<(string Name, bool Signed, int Bits)>();
        foreach (VT vt in new[] { VT.I8, VT.I16 })
            foreach (bool signed in new[] { false, true })
            {
                string name = "Narrow" + vt + signed;
                var s = new Scene(controls, name, controls.P(Il2CppTypeEnum.I4), controls.P(Il2CppTypeEnum.I4));
                s.Finish(s.Add(signed ? Op.CmpLtS : Op.CmpLtU, VT.I1, s.Argument(0, vt), s.Argument(1, vt)));
                narrow.Add((name, signed, vt.Bits()));
            }
        var reference = new Scene(controls, "ReferenceNull", controls.P(Il2CppTypeEnum.Object));
        reference.Finish(reference.Add(Op.CmpEq, VT.I1, reference.Argument(0, VT.I64), reference.Constant(0, VT.I64)));
        var boolean = new Scene(controls, "BooleanZero", controls.P(Il2CppTypeEnum.Boolean));
        boolean.Finish(boolean.Add(Op.CmpEq, VT.I1, boolean.Argument(0, VT.I8), boolean.Constant(0, VT.I8)));
        Type controlType = controls.Emit();
        foreach (var (name, op, wide) in floatCases)
            foreach (var (a, b) in (wide ? Pairs64 : Pairs32).Take(9))
            {
                double x = Convert.ToDouble(Box(a, wide)), y = Convert.ToDouble(Box(b, wide));
                bool expected = op switch { Op.FCmpEq => x == y, Op.FCmpLt => x < y, _ => x <= y };
                Check(Run(controlType, name, Box(a, wide), Box(b, wide)) == expected, "Ordered CLR floating comparison is unchanged: " + name);
            }
        foreach (var (name, signed, bits) in narrow)
            foreach (var (a, b) in new[] { (-1, 0), (128, 127), (32768, 32767), (65536, 1) })
            {
                int View(int x) => (bits, signed) switch { (8, true) => (sbyte)x, (8, false) => (byte)x, (16, true) => (short)x, _ => (ushort)x };
                Check(Run(controlType, name, a, b) == (View(a) < View(b)), "Narrow integer signedness is unchanged: " + name);
            }
        Check(Run(controlType, "ReferenceNull", new object?[] { null }), "Reference zero remains a null test");
        Check(!Run(controlType, "ReferenceNull", new object()), "A live reference is not null");
        Check(Run(controlType, "BooleanZero", false) && !Run(controlType, "BooleanZero", true), "Boolean zero remains logical negation");
    }

    private static string Hash(string file) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(file)));
    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Use --group integer-float-bit-compare-clr|integer-float-bit-compare-boundaries|all --report path");
        }
        var groups = new Dictionary<string, Action>
        {
            ["integer-float-bit-compare-clr"] = Clr,
            ["integer-float-bit-compare-boundaries"] = Boundaries,
        };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception error) { failed.Add(name + ": " + error.Message); Console.Error.WriteLine(error); }
        }
        string json = JsonSerializer.Serialize(new
        {
            suite = "integer-float-bit-comparisons", group, assertions, passed, failed,
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "Actual CLR execution of production HIR/IL integer bit comparisons; native abs threshold, signed zero, NaN payload, signedness, fallback reinterpretation and unchanged float/reference/narrow comparisons.",
        }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
