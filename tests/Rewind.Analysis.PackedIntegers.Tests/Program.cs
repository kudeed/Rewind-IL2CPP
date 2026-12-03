using System.Buffers.Binary;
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

internal static partial class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static readonly List<string> passed = [], failed = [];
    private static void Check(bool ok, string why)
    {
        assertions++;
        if (!ok) throw new InvalidOperationException(why);
    }
    private static object Get(object target, string name) => target.GetType().GetField(name, All)!.GetValue(target)!;
    private static void Set(object target, string name, object value) => target.GetType().GetField(name, All)!.SetValue(target, value);
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static byte[] Words(params uint[] words)
    {
        var bytes = new byte[words.Length * 4];
        for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4), words[i]);
        return bytes;
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image(byte[] code)
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            code.CopyTo(Memory, 0);
            Sections.Add(new ImageSection("fixture", MemoryBase, (ulong)code.Length, SectionFlags.Read | SectionFlags.Execute));
        }
    }
    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner, Struct;
        public readonly MethodDef Method;
        public readonly ProgramAnalysis Analysis;
        private int fieldIndex;
        private readonly List<TypeDef> types = [];
        public Fixture(string shape, uint[]? code = null, int arguments = 1, bool instance = false,
            bool byRef = false, Il2CppTypeEnum result = Il2CppTypeEnum.I8)
        {
            var image = new Image(Words(code ?? [0xD65F03C0U]));
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            string name = "PackedIntegerFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            Model.Assemblies = [Assembly];
            Owner = NewType("Operations", false);
            Struct = NewType("Value", true);
            TypeSig i4 = Primitive(Il2CppTypeEnum.I4), i2 = Primitive(Il2CppTypeEnum.I2);
            switch (shape)
            {
                case "pair": Fields(Struct, ("x", i4, 0), ("y", i4, 4)); break;
                case "nested":
                    var pair = NewType("Inner", true);
                    Fields(pair, ("x", i4, 0), ("y", i4, 4));
                    Fields(Struct, ("value", pair.Sig, 0)); break;
                case "mixed":
                    Fields(Struct, ("a", Primitive(Il2CppTypeEnum.I1), 0),
                        ("b", Primitive(Il2CppTypeEnum.U1), 1), ("c", i2, 2),
                        ("d", Primitive(Il2CppTypeEnum.U4), 4)); break;
                case "enum":
                    var enumeration = NewType("Number", true);
                    enumeration.IsEnum = true; enumeration.EnumUnderlyingType = i4;
                    enumeration.Flags = TypeDef.Sealed | 1;
                    AddField(enumeration, "value__", i4, 0, attrs: 0x606);
                    Fields(Struct, ("x", enumeration.Sig, 0), ("y", enumeration.Sig, 4)); break;
                case "small": Fields(Struct, ("x", i2, 0), ("y", i2, 2)); break;
                case "padding": Fields(Struct, ("x", Primitive(Il2CppTypeEnum.U1), 0), ("y", i4, 4)); break;
                case "overlap":
                    Struct.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
                    Fields(Struct, ("x", i4, 0), ("y", i4, 0), ("z", i4, 4)); break;
                case "union-bytes":
                    Struct.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
                    Fields(Struct, ("a", Primitive(Il2CppTypeEnum.U1), 0), ("b", Primitive(Il2CppTypeEnum.U1), 1),
                        ("c", Primitive(Il2CppTypeEnum.U1), 2), ("d", Primitive(Il2CppTypeEnum.U1), 3));
                    AddField(Struct, "word", Primitive(Il2CppTypeEnum.U4), 0, attrs: 3); break;
                case "union-reference":
                case "union-pointer":
                case "union-native":
                case "union-bool":
                    Struct.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
                    Fields(Struct, ("word", Primitive(Il2CppTypeEnum.U8), 0));
                    TypeSig hidden = shape switch
                    {
                        "union-reference" => Primitive(Il2CppTypeEnum.Object),
                        "union-pointer" => Model.Sigs.Pointer(i4),
                        "union-native" => Primitive(Il2CppTypeEnum.I),
                        _ => Primitive(Il2CppTypeEnum.Boolean),
                    };
                    AddField(Struct, "alternative", hidden, 0); break;
                case "union-padding":
                    Struct.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
                    Fields(Struct, ("a", Primitive(Il2CppTypeEnum.U1), 0), ("alias", Primitive(Il2CppTypeEnum.U1), 0), ("tail", i4, 4)); break;
                case "union-unknown":
                    Struct.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
                    Fields(Struct, ("word", i4, 0), ("alias", i4, 0)); Struct.Fields[1].Offset = -1; break;
                case "reference": Fields(Struct, ("value", Primitive(Il2CppTypeEnum.Object), 0)); break;
                // A single complete pointer word has its own recovery path; a pair is not an integer pack.
                case "pointer": Fields(Struct, ("first", Model.Sigs.Pointer(i4), 0), ("second", Model.Sigs.Pointer(i4), 8)); break;
                case "native": Fields(Struct, ("value", Primitive(Il2CppTypeEnum.I), 0)); break;
                case "bool":
                    Fields(Struct, ("a", Primitive(Il2CppTypeEnum.Boolean), 0),
                        ("b", Primitive(Il2CppTypeEnum.U1), 1), ("c", i2, 2), ("d", i4, 4)); break;
                case "float": Fields(Struct, ("x", Primitive(Il2CppTypeEnum.R4), 0), ("y", Primitive(Il2CppTypeEnum.R4), 4)); break;
                case "large": Fields(Struct, ("x", i4, 0), ("y", i4, 4), ("z", i4, 8)); break;
                case "unknown":
                    Fields(Struct, ("x", i4, 0), ("y", i4, 4)); Struct.Fields[1].Offset = -1; break;
                default: throw new ArgumentException(shape);
            }
            var declaring = instance ? Struct : Owner;
            Method = new MethodDef { Index = 0, DeclaringType = declaring, Name = "Run", Address = 0x1000,
                ReturnType = Primitive(result), Flags = (ushort)((instance ? 0 : MethodDef.Static) | 6),
                Slot = MethodDef.InvalidSlot, Token = 0x06000001,
                Parameters = Enumerable.Range(0, arguments).Select(i => new ParamDef
                    { Name = "v" + i, Position = i, Type = byRef ? Model.Sigs.ByRef(Struct.Sig) : Struct.Sig }).ToArray() };
            declaring.Methods = [Method]; Model.Types = types.ToArray(); Model.Methods = [Method];
            Model.MethodsByAddress[Method.Address] = [Method];
            Analysis = new ProgramAnalysis(Model, new Helpers());
        }
        public TypeSig Primitive(Il2CppTypeEnum type) => Model.Sigs.Primitive(type);
        private TypeDef NewType(string name, bool value)
        {
            var type = new TypeDef { Index = types.Count, Assembly = Assembly, Name = name, Namespace = "Fixture",
                Token = 0x02000001U + (uint)types.Count, IsValueType = value,
                Flags = value ? TypeDef.SequentialLayout | TypeDef.Sealed | 1 : TypeDef.Sealed | 1 };
            type.Sig = Model.Sigs.TypeDef(type); types.Add(type); Assembly.Types.Add(type); return type;
        }
        public FieldDef AddField(TypeDef owner, string name, TypeSig type, int offset, ushort attrs = 6)
        {
            var field = new FieldDef { Index = fieldIndex, DeclaringType = owner, Name = name, Type = type,
                Token = 0x04000001U + (uint)fieldIndex++, Offset = offset + (owner.IsValueType ? 16 : 0), Attrs = attrs };
            owner.Fields = [.. owner.Fields, field]; return field;
        }
        private void Fields(TypeDef owner, params (string Name, TypeSig Type, int Offset)[] fields)
        {
            foreach (var field in fields) AddField(owner, field.Name, field.Type, field.Offset);
        }
        public (HirBuilder Builder, HMethod Hir, HBlock Block) Direct()
        {
            var function = new Function { Address = 0x1000, End = 0x1004, Regs = RegisterModel.Arm64 };
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1004 };
            function.Blocks.Add(block); block.Nodes.Add(function.NewNode(Op.Return, VT.None, block));
            var lifted = new LiftedMethod { Function = function, Method = Method,
                Abi = Analysis.Abi.For(Method, [], []), Normalization = new NormalizeResult() };
            var builder = new HirBuilder(Analysis, lifted);
            var hir = (HMethod)Get(builder, "_h");
            var current = new HBlock { Id = 0 }; hir.Blocks.Add(current);
            Set(builder, "_cur", current); Set(builder, "_block", block); Set(builder, "_cfg", new Cfg(function));
            ((Dictionary<Block, HBlock>)Get(builder, "_hblock"))[block] = current;
            return (builder, hir, current);
        }
    }
    private static HExpr Pack(HirBuilder builder, HExpr value, TypeSig target) =>
        (HExpr)typeof(HirBuilder).GetMethod("StructAsNumber", All)!.Invoke(builder, [value, target])!;

    private sealed record Compiled(MethodInfo Run, Type Value, Type Owner, Mono.Cecil.MethodDefinition Body);
    private static Compiled Compile(Fixture f, HMethod hir, Action<AssemblyEmitter>? extra = null)
    {
        Check(hir.Problems.Count == 0, "Recovery retains no diagnostics: " + string.Join("; ", hir.Problems));
        var emitter = new AssemblyEmitter(f.Model); emitter.Build();
        foreach (TypeDef type in f.Model.Types)
        {
            var emitted = emitter[type];
            emitted.BaseType = emitted.Module.ImportReference(type.IsEnum ? typeof(Enum) : type.IsValueType ? typeof(ValueType) : typeof(object));
        }
        using var coreLibrary = EmissionCoreLibrary.Attach(f.Model, emitter);
        string? issue = new BodyEmitter(emitter, f.Model).Emit(f.Method, hir);
        Check(issue == null, "BodyEmitter accepts integer aggregate operations: " + issue);
        extra?.Invoke(emitter);
        using var stream = new MemoryStream(); emitter.Assemblies[f.Assembly].Write(stream);
        var assembly = System.Reflection.Assembly.Load(stream.ToArray());
        Type owner = assembly.GetType("Fixture.Operations", true)!, value = assembly.GetType("Fixture.Value", true)!;
        return new Compiled((f.Method.IsStatic ? owner : value).GetMethod("Run")!, value, owner, emitter[f.Method]);
    }

    // Independent byte-based values and oracle. No production field-combining expression is interpreted.
    private static byte[] Bytes(ulong value)
    {
        byte[] data = new byte[8]; BinaryPrimitives.WriteUInt64LittleEndian(data, value); return data;
    }
    private static object FromBytes(Type runtime, TypeDef definition, byte[] data)
    {
        object value = Activator.CreateInstance(runtime)!;
        foreach (FieldDef field in definition.Fields.Where(x => !x.IsStatic))
        {
            var rf = runtime.GetField(field.Name, All)!;
            byte[] bytes = data[(field.Offset - 16)..];
            TypeSig type = field.Type;
            object part;
            if (type.Definition is { IsEnum: false } nested)
                part = FromBytes(rf.FieldType, nested, bytes);
            else
            {
                bool enumeration = type.Definition is { IsEnum: true };
                if (enumeration) type = type.Definition!.EnumUnderlyingType!;
                part = ((PrimitiveSig)type).Element switch
                {
                    Il2CppTypeEnum.Boolean => bytes[0] != 0,
                    Il2CppTypeEnum.R4 => BitConverter.Int32BitsToSingle(BinaryPrimitives.ReadInt32LittleEndian(bytes)),
                    Il2CppTypeEnum.I1 => unchecked((sbyte)bytes[0]), Il2CppTypeEnum.U1 => bytes[0],
                    Il2CppTypeEnum.I2 => BinaryPrimitives.ReadInt16LittleEndian(bytes),
                    Il2CppTypeEnum.U2 => BinaryPrimitives.ReadUInt16LittleEndian(bytes),
                    Il2CppTypeEnum.I4 => BinaryPrimitives.ReadInt32LittleEndian(bytes),
                    Il2CppTypeEnum.U4 => BinaryPrimitives.ReadUInt32LittleEndian(bytes),
                    Il2CppTypeEnum.I8 => BinaryPrimitives.ReadInt64LittleEndian(bytes),
                    Il2CppTypeEnum.U8 => BinaryPrimitives.ReadUInt64LittleEndian(bytes),
                    _ => throw new InvalidOperationException("Unexpected fixture field")
                };
                if (enumeration) part = Enum.ToObject(rf.FieldType, part);
            }
            rf.SetValue(value, part);
        }
        return value;
    }
    private static ulong Bits(object value) => value switch
    {
        long v => unchecked((ulong)v), ulong v => v, int v => unchecked((uint)v), uint v => v,
        short v => unchecked((ushort)v), ushort v => v, sbyte v => unchecked((byte)v), byte v => v,
        _ => throw new InvalidOperationException("Unexpected scalar return")
    };
    private static ulong[] Samples()
    {
        var samples = new List<ulong> { 0, 1, ulong.MaxValue, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF,
            0x00000000FFFFFFFF, 0xFFFFFFFF00000000, 0xFEDCBA9887654321, 0x1234567887654321 };
        var random = new Random(4133);
        for (int i = 0; i < 16; i++) { byte[] data = new byte[8]; random.NextBytes(data); samples.Add(BinaryPrimitives.ReadUInt64LittleEndian(data)); }
        return samples.ToArray();
    }
    private static void ScalarClr()
    {
        var cases = new (string Name, string Shape, uint[] Words, int Args, Il2CppTypeEnum Return, Func<ulong, ulong, ulong> Oracle)[]
        {
            ("signed high half", "pair", [0x9360FC00, 0xD65F03C0], 1, Il2CppTypeEnum.I8, (a, _) => unchecked((ulong)((long)a >> 32))),
            ("high mask", "pair", [0x92607C00, 0xD65F03C0], 1, Il2CppTypeEnum.U8, (a, _) => a & 0xFFFFFFFF00000000),
            ("whole subtraction borrows", "pair", [0xCB010000, 0x9360FC00, 0xD65F03C0], 2, Il2CppTypeEnum.I8, (a, b) => unchecked((ulong)((long)(a - b) >> 32))),
            ("whole left shift", "pair", [0xD3607C00, 0xD65F03C0], 1, Il2CppTypeEnum.U8, (a, _) => a << 32),
            ("nested value", "nested", [0x92607C00, 0xD65F03C0], 1, Il2CppTypeEnum.U8, (a, _) => a & 0xFFFFFFFF00000000),
            ("mixed signed fields", "mixed", [0xCA010000, 0xD65F03C0], 2, Il2CppTypeEnum.U8, (a, b) => a ^ b),
            ("enum backing fields", "enum", [0x9360FC00, 0xD65F03C0], 1, Il2CppTypeEnum.I8, (a, _) => unchecked((ulong)((long)a >> 32))),
            ("32-bit aggregate", "small", [0x4A010000, 0xD65F03C0], 2, Il2CppTypeEnum.U4, (a, b) => (uint)(a ^ b)),
        };
        ulong[] samples = Samples();
        foreach (var c in cases)
        {
            var f = new Fixture(c.Shape, c.Words, c.Args, result: c.Return);
            var compiled = Compile(f, new MethodPipeline(f.Analysis).Recover(f.Method));
            foreach (ulong a in samples)
            foreach (ulong b in c.Args == 2 ? samples : new[] { 0UL })
            {
                object?[] args = c.Args == 1 ? [FromBytes(compiled.Value, f.Struct, Bytes(a))]
                    : [FromBytes(compiled.Value, f.Struct, Bytes(a)), FromBytes(compiled.Value, f.Struct, Bytes(b))];
                ulong actual = Bits(compiled.Run.Invoke(null, args)!);
                Check(actual == c.Oracle(BinaryPrimitives.ReadUInt64LittleEndian(Bytes(a)), BinaryPrimitives.ReadUInt64LittleEndian(Bytes(b))),
                    c.Name + " preserves native arithmetic, sign and carries");
            }
        }
        var receiver = new Fixture("nested", [0xF9400000, 0x9360FC00, 0xD65F03C0], arguments: 0, instance: true);
        var instance = Compile(receiver, new MethodPipeline(receiver.Analysis).Recover(receiver.Method));
        foreach (ulong a in samples)
            Check(Bits(instance.Run.Invoke(FromBytes(instance.Value, receiver.Struct, Bytes(a)), null)!) == unchecked((ulong)((long)a >> 32)),
                "A value-type receiver supplies the same physical integer bits");

        // Force a low-width numeric use whose first field is itself another structure.
        var truncation = new Fixture("nested", result: Il2CppTypeEnum.U4);
        var direct = truncation.Direct();
        direct.Block.Statements.Add(new HReturn(Pack(direct.Builder, new HArg(0) { Type = truncation.Struct.Sig }, truncation.Method.ReturnType)));
        var truncated = Compile(truncation, direct.Hir);
        foreach (ulong a in samples)
            Check(Bits(truncated.Run.Invoke(null, [FromBytes(truncated.Value, truncation.Struct, Bytes(a))])!) == (uint)a,
                "A narrower numeric consumer discards high bytes after exact packing");
    }
    private static void CaptureAndRejections()
    {
        var f = new Fixture("pair", arguments: 0, result: Il2CppTypeEnum.U8);
        var state = f.AddField(f.Owner, "Source", f.Struct.Sig, 0, 0x16);
        var counter = f.AddField(f.Owner, "Calls", f.Primitive(Il2CppTypeEnum.I4), 8, 0x16);
        var getter = new MethodDef { Index = 1, DeclaringType = f.Owner, Name = "Read", ReturnType = f.Struct.Sig,
            Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot, Token = 0x06000002 };
        f.Owner.Methods = [f.Method, getter]; f.Model.Methods = [f.Method, getter];
        var direct = f.Direct();
        HExpr result = Pack(direct.Builder, new HCall { Method = getter, Type = f.Struct.Sig }, f.Method.ReturnType);
        Check(direct.Block.Statements.Count == 1, "Packing evaluates the entire source into one snapshot");
        direct.Block.Statements.Add(new HAssign(new HField {
            Object = new HField { Field = state, DeclaringType = f.Owner.Sig, Type = f.Struct.Sig },
            Field = f.Struct.Fields[0], DeclaringType = f.Struct.Sig, Type = f.Struct.Fields[0].Type
        }, new HConst(0, f.Primitive(Il2CppTypeEnum.I4))));
        direct.Block.Statements.Add(new HReturn(result));
        var compiled = Compile(f, direct.Hir, emitter =>
        {
            var body = emitter[getter]; body.Body = new Mono.Cecil.Cil.MethodBody(body); var il = body.Body.GetILProcessor();
            il.Append(il.Create(OpCodes.Ldsfld, emitter[counter])); il.Append(il.Create(OpCodes.Ldc_I4_1));
            il.Append(il.Create(OpCodes.Add)); il.Append(il.Create(OpCodes.Stsfld, emitter[counter]));
            il.Append(il.Create(OpCodes.Ldsfld, emitter[state])); il.Append(il.Create(OpCodes.Ret));
        });
        foreach (ulong value in Samples())
        {
            compiled.Owner.GetField("Source")!.SetValue(null, FromBytes(compiled.Value, f.Struct, Bytes(value)));
            compiled.Owner.GetField("Calls")!.SetValue(null, 0);
            Check(Bits(compiled.Run.Invoke(null, null)!) == value, "Later source writes cannot change the captured aggregate bits");
            Check((int)compiled.Owner.GetField("Calls")!.GetValue(null)! == 1, "Effectful aggregate getter is evaluated once");
        }
        Check(compiled.Body.Body.Instructions.Count(i => i.OpCode.Code == Code.Call) == 1,
            "Emitted IL contains exactly one source getter call");

        // The load precedes an aliased write in native code: the return must retain the old high half.
        var alias = new Fixture("pair", [0xF9400001, 0xB900041F, 0x9360FC20, 0xD65F03C0], byRef: true);
        var loaded = Compile(alias, new MethodPipeline(alias.Analysis).Recover(alias.Method));
        foreach (ulong value in Samples())
        {
            object?[] arguments = [FromBytes(loaded.Value, alias.Struct, Bytes(value))];
            Check(Bits(loaded.Run.Invoke(null, arguments)!) == unchecked((ulong)((long)value >> 32)),
                "Native loaded value survives a later aliasing field store");
            Check((int)loaded.Value.GetField("y")!.GetValue(arguments[0])! == 0, "Native aliasing store remains observable");
        }
        foreach (string shape in new[] { "bool", "float" })
        {
            var supported = new Fixture(shape);
            var built = supported.Direct();
            built.Block.Statements.Add(new HReturn(Pack(built.Builder, new HArg(0) { Type = supported.Struct.Sig }, supported.Method.ReturnType)));
            var emitted = Compile(supported, built.Hir);
            foreach (ulong bits in new ulong[] { 0, 0x3F80000080000000UL, 0xBF80000000000001UL })
                Check(Bits(emitted.Run.Invoke(null, [FromBytes(emitted.Value, supported.Struct, Bytes(bits))])!) == bits,
                    "Boolean storage and floating IEEE bits survive aggregate integer packing: " + shape);
        }
        foreach (var (shape, target) in new (string, Il2CppTypeEnum)[]
        {
            ("padding", Il2CppTypeEnum.I8),
            ("reference", Il2CppTypeEnum.I8), ("pointer", Il2CppTypeEnum.I8), ("native", Il2CppTypeEnum.I8),
            ("large", Il2CppTypeEnum.I8),
            ("unknown", Il2CppTypeEnum.I8), ("small", Il2CppTypeEnum.I8),
            ("pair", Il2CppTypeEnum.R8), ("pair", Il2CppTypeEnum.Boolean)
        })
        {
            var reject = new Fixture(shape, result: target);
            var rejected = reject.Direct();
            HExpr expression = Pack(rejected.Builder, new HArg(0) { Type = reject.Struct.Sig }, reject.Method.ReturnType);
            Check(expression is HOpaque { Text: "struct_bits" } && rejected.Hir.Problems.Count == 1,
                shape + "/" + target + " remains an explicit unsupported numeric interpretation");
            Check(rejected.Block.Statements.Count == 0 && rejected.Hir.Locals.Count == 0,
                "Rejected layouts add no partial snapshot or field evaluation");
        }
    }
    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group <scalar-clr|capture-and-rejections|scalar-unions|all> and/or --report <file>.");
        }
        var groups = new Dictionary<string, Action> { ["scalar-clr"] = ScalarClr, ["capture-and-rejections"] = CaptureAndRejections, ["scalar-unions"] = ScalarUnions };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception e) { failed.Add(name + ": " + e.Message); Console.Error.WriteLine(e); }
        }
        string json = JsonSerializer.Serialize(new { suite = "packed-integer-aggregates", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "Only new packed-integer groups. ARM64 lifting/recovery, BodyEmitter and CLR; independent byte oracles, signed shifts/borrows, snapshots and conservative rejection." },
            new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
