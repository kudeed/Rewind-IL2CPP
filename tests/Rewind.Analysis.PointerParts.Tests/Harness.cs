using System.Collections;
using System.Reflection;
using System.Runtime.CompilerServices;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static partial class Program
{
    private sealed class FixtureImage : Rewind.Binary.NativeImage
    {
        public override Rewind.Binary.ImageFormat Format => Rewind.Binary.ImageFormat.Elf;
        public FixtureImage() { Arch = Rewind.Binary.CpuArch.Arm64; PointerSize = 8; }
    }
    internal const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    internal static void Check(bool condition, string text)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(text);
    }
    internal static void Set(object obj, string field, object? value) => obj.GetType().GetField(field, All)!.SetValue(obj, value);
    internal static void Backing(object obj, string property, object value) => Set(obj, "<" + property + ">k__BackingField", value);
    internal static object Call(object obj, string method, params object?[] args)
    {
        try { return obj.GetType().GetMethods(All).Single(m => m.Name == method && m.GetParameters().Length == args.Length).Invoke(obj, args)!; }
        catch (TargetInvocationException e) when (e.InnerException != null)
        {
            System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(e.InnerException).Throw(); throw;
        }
    }
    private static void Collections(object obj)
    {
        foreach (FieldInfo field in obj.GetType().GetFields(All).Where(f => !f.IsStatic))
        {
            Type t = field.FieldType;
            if (t.IsGenericType && t.GetGenericTypeDefinition() is var generic &&
                (generic == typeof(Dictionary<,>) || generic == typeof(List<>) || generic == typeof(HashSet<>)))
                field.SetValue(obj, Activator.CreateInstance(t));
        }
    }

    internal sealed class Fixture
    {
        public readonly SigFactory Sigs = new();
        public readonly HirBuilder Builder;
        public readonly HMethod Method;
        public readonly HBlock Block = new();
        public readonly LayoutCalculator Layouts;
        public readonly Function Function = new() { Regs = RegisterModel.Arm64 };
        public readonly IrBuilder Ir;
        public readonly IDictionary Meanings;
        public readonly Dictionary<FieldDef, (int Offset, int Size)> Slots = [];
        private int nextType = 1;
        public PrimitiveSig Int => Sigs.Primitive(Il2CppTypeEnum.I4);
        public PrimitiveSig Float => Sigs.Primitive(Il2CppTypeEnum.R4);
        public PrimitiveSig Long => Sigs.Primitive(Il2CppTypeEnum.I8);
        public PrimitiveSig NInt => Sigs.Primitive(Il2CppTypeEnum.I);

        public Fixture()
        {
            var owner = new TypeDef { Index = nextType++, Name = "PointerFixture", Assembly = new AssemblyModel { Name = "Fixture" } };
            owner.Sig = Sigs.TypeDef(owner);
            var method = new MethodDef { Name = "Access", DeclaringType = owner, ReturnType = Sigs.Primitive(Il2CppTypeEnum.Void) };
            Method = new HMethod { Method = method }; Method.Blocks.Add(Block);
            Builder = (HirBuilder)RuntimeHelpers.GetUninitializedObject(typeof(HirBuilder)); Collections(Builder);
            var image = new FixtureImage();
            var metadata = (Rewind.Metadata.MetadataFile)typeof(Rewind.Metadata.MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Rewind.Runtime.Il2CppBinary)typeof(Rewind.Runtime.Il2CppBinary).GetConstructor(All, null,
                [typeof(Rewind.Binary.NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            var model = new Il2CppModel(image, metadata, binary); Backing(model, "Sigs", Sigs);
            Layouts = (LayoutCalculator)RuntimeHelpers.GetUninitializedObject(typeof(LayoutCalculator)); Collections(Layouts);
            Set(Layouts, "_model", model); Set(Layouts, "_ptr", 8); Set(Layouts, "_header", 16);
            var program = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Backing(program, "Model", model); Backing(program, "Layouts", Layouts);
            Set(Builder, "_p", program); Set(Builder, "_m", model); Set(Builder, "_method", method);
            Set(Builder, "_h", Method); Set(Builder, "_cur", Block); Set(Builder, "_fn", Function);
            Set(Builder, "_l", new LiftedMethod { Method = method, Function = Function, Normalization = new NormalizeResult() });
            Set(Builder, "_ptr", 8); Set(Builder, "_header", 16);
            foreach (var (field, element) in new (string, Il2CppTypeEnum)[] {
                ("_int", Il2CppTypeEnum.I4), ("_uint", Il2CppTypeEnum.U4), ("_long", Il2CppTypeEnum.I8), ("_ulong", Il2CppTypeEnum.U8),
                ("_float", Il2CppTypeEnum.R4), ("_double", Il2CppTypeEnum.R8), ("_bool", Il2CppTypeEnum.Boolean),
                ("_byte", Il2CppTypeEnum.U1), ("_sbyte", Il2CppTypeEnum.I1), ("_short", Il2CppTypeEnum.I2), ("_ushort", Il2CppTypeEnum.U2),
                ("_char", Il2CppTypeEnum.Char), ("_nint", Il2CppTypeEnum.I), ("_object", Il2CppTypeEnum.Object),
                ("_string", Il2CppTypeEnum.String), ("_void", Il2CppTypeEnum.Void) })
                Set(Builder, field, Sigs.Primitive(element));
            Meanings = (IDictionary)typeof(HirBuilder).GetField("_sem", All)!.GetValue(Builder)!;
            var block = new Block(); Function.Blocks.Add(block);
            Ir = new IrBuilder(Function) { Current = block, CurrentAddr = 0x1000 };
        }

        public TypeSig Struct(string name, int size, params (int Offset, TypeSig Type)[] fields)
        {
            var type = new TypeDef { Index = nextType++, Name = name, IsValueType = true,
                Assembly = Method.Method.DeclaringType.Assembly, Sizes = new RawTypeSizes((uint)(size + 16), size, 0, 0) };
            type.Sig = Sigs.TypeDef(type);
            type.Fields = fields.Select((f, i) => new FieldDef { Name = "field" + i, Type = f.Type, Offset = f.Offset + 16,
                DeclaringType = type, Attrs = 6 }).ToArray();
            for (int i = 0; i < fields.Length; i++) Slots[type.Fields[i]] = (fields[i].Offset, Layouts.SizeOf(fields[i].Type).Size);
            return type.Sig;
        }
        public object Meaning(HExpr expression) => Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.SVal", true)!, expression)!;
        public Node Argument(int index, TypeSig type, VT bits = VT.I64)
        {
            Node node = Function.NewNode(Op.Param, bits, null);
            Meanings[node] = Meaning(new HArg(index) { Type = type });
            return node;
        }
        public object Resolve(Node address, int size) => Call(Builder, "ResolvePlace", address, size);
        public object Read(Node load) => Call(Builder, "LoadSem", load);
        public void Write(Node store) => Call(Builder, "EmitStore", store);
    }
}
