using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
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
    private static void Check(bool ok, string why) { assertions++; if (!ok) throw new InvalidOperationException(why); }
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static object Get(object x, string name) => x.GetType().GetField(name, All)!.GetValue(x)!;
    private static void Set(object x, string name, object value) => x.GetType().GetField(name, All)!.SetValue(x, value);
    private static object? Call(object x, string name, params object[] args) =>
        typeof(HirBuilder).GetMethod(name, All)!.Invoke(x, args);
    private static int Width(Il2CppTypeEnum type) => type switch
    {
        Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.Char => 2,
        Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.R4 => 4, _ => 8
    };
    private static uint Load(int size, int offset, int reg = 0) =>
        0x39400000u | ((uint)(size == 1 ? 0 : size == 2 ? 1 : 2) << 30) |
        ((uint)((16 + offset) / size) << 10) | (uint)reg;
    private sealed class Image : NativeImage
    {
        public ImageFormat Kind = ImageFormat.Elf;
        public override ImageFormat Format => Kind;
        public Image(uint[] words)
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            for (int i = 0; i < words.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), words[i]);
            Sections.Add(new ImageSection("fixture", MemoryBase, (ulong)words.Length * 4, SectionFlags.Read | SectionFlags.Execute));
        }
    }
    private sealed class Fixture
    {
        public readonly Image Image;
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner, Receiver;
        public readonly FieldDef Field;
        public readonly MethodDef Method;
        public readonly ProgramAnalysis Analysis;
        public readonly uint[] Code;
        public Fixture(Il2CppTypeEnum element, uint[] code, bool inherited = false, bool enumeration = false,
            bool overlapping = false, bool pointer = false, bool mutate = false, bool structure = false,
            bool derivedOverlap = false, bool derivedAdjacent = false)
        {
            Code = code; Image = new Image(code);
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            string name = "FieldSlices" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" };
            Model.Assemblies = [Assembly];
            var types = new List<TypeDef>();
            TypeDef AddType(string n, bool value = false)
            {
                var t = new TypeDef { Index = types.Count, Assembly = Assembly, Name = n, Namespace = "Fixture",
                    Token = 0x02000001u + (uint)types.Count, IsValueType = value, Flags = TypeDef.SequentialLayout | 1 };
                t.Sig = Model.Sigs.TypeDef(t); types.Add(t); Assembly.Types.Add(t); return t;
            }
            Owner = AddType("Container", structure);
            TypeSig scalar = Model.Sigs.Primitive(element);
            if (enumeration)
            {
                var e = AddType("Bits", true); e.IsEnum = true; e.EnumUnderlyingType = scalar;
                e.Flags = TypeDef.Sealed | 1; // CLR enum definitions are sealed and use automatic layout.
                e.Fields = [new FieldDef { Index = 1, DeclaringType = e, Name = "value__", Type = scalar,
                    Attrs = 0x606, Offset = 16, Token = 0x04000002 }];
                scalar = e.Sig;
            }
            if (pointer) scalar = Model.Sigs.Pointer(scalar);
            Field = new FieldDef { Index = 0, DeclaringType = Owner, Name = "packed", Type = scalar,
                Attrs = 6, Offset = 16, Token = 0x04000001 };
            Owner.Fields = [Field];
            if (overlapping)
            {
                Owner.Flags = TypeDef.ExplicitLayout | 1;
                Owner.Fields = [Field, new FieldDef { Index = 2, DeclaringType = Owner, Name = "alias",
                    Type = scalar, Attrs = 6, Offset = 16, Token = 0x04000003 }];
            }
            Receiver = inherited ? AddType("Derived") : Owner;
            if (inherited) Receiver.BaseType = Owner.Sig;
            if (derivedOverlap || derivedAdjacent)
                Receiver.Fields = [new FieldDef { Index = 3, DeclaringType = Receiver, Name = "derivedField",
                    Type = scalar, Attrs = 6, Offset = derivedOverlap ? 16 : 16 + Width(element), Token = 0x04000004 }];
            TypeSig input = structure ? Model.Sigs.ByRef(Receiver.Sig) : Receiver.Sig;
            Method = new MethodDef { Index = 0, DeclaringType = Receiver, Name = "Read", Address = 0x1000,
                Flags = MethodDef.Static | 6, Slot = MethodDef.InvalidSlot, Token = 0x06000001,
                ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.U4),
                Parameters = mutate
                    ? [new ParamDef { Position = 0, Name = "owner", Type = input },
                       new ParamDef { Position = 1, Name = "replacement", Type = Model.Sigs.Primitive(Il2CppTypeEnum.U4) }]
                    : [new ParamDef { Position = 0, Name = "owner", Type = input }] };
            Receiver.Methods = [Method]; Model.Types = types.ToArray(); Model.Methods = [Method];
            Model.MethodsByAddress[0x1000] = [Method]; Analysis = new ProgramAnalysis(Model, new Helpers());
        }
        public (Type Type, MethodInfo Read, FieldInfo Field) Compile()
        {
            HMethod hir = new MethodPipeline(Analysis).Recover(Method);
            Check(hir.Problems.Count == 0, "ARM64 field read recovers cleanly (" + Receiver.Name + "/" + Field.Type.DisplayName + "): " + HirPrinter.Print(hir));
            var emitter = new AssemblyEmitter(Model); emitter.Build();
            foreach (TypeDef t in Model.Types)
            {
                var e = emitter[t];
                if (t.BaseType == null) e.BaseType = e.Module.ImportReference(t.IsEnum ? typeof(Enum) : t.IsValueType ? typeof(ValueType) : typeof(object));
            }
            using var coreLibrary = EmissionCoreLibrary.Attach(Model, emitter);
            string? issue = new BodyEmitter(emitter, Model).Emit(Method, hir);
            Check(issue == null, "BodyEmitter accepts recovered field read: " + issue);
            using var stream = new MemoryStream(); emitter.Assemblies[Assembly].Write(stream);
            var assembly = System.Reflection.Assembly.Load(stream.ToArray());
            Type runtime = assembly.GetType("Fixture." + Receiver.Name, true)!;
            return (runtime, runtime.GetMethod("Read")!, runtime.GetField("packed")!);
        }
        public object? Direct(int size, int offset, ulong address = 0x1000)
        {
            var fn = new Function { Address = 0x1000, End = 0x1000 + (ulong)Code.Length * 4, Regs = RegisterModel.Arm64 };
            var block = new Block { Id = 0, Start = fn.Address, End = fn.End }; fn.Blocks.Add(block);
            block.Nodes.Add(fn.NewNode(Op.Return, VT.None, block));
            var lifted = new LiftedMethod { Function = fn, Method = Method,
                Abi = Analysis.Abi.For(Method, [], []), Normalization = new NormalizeResult() };
            var builder = new HirBuilder(Analysis, lifted);
            var hir = (HMethod)Get(builder, "_h"); var current = new HBlock { Id = 0 }; hir.Blocks.Add(current);
            Set(builder, "_cur", current); Set(builder, "_block", block); Set(builder, "_cfg", new Cfg(fn));
            ((Dictionary<Block, HBlock>)Get(builder, "_hblock"))[block] = current;
            Node receiver = fn.NewNode(Op.Param, VT.I64, block);
            Type semType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + (Owner.IsValueType ? "SRef" : "SVal"), true)!;
            HExpr expression = Owner.IsValueType
                ? new HDeref(new HArg(0) { Type = Model.Sigs.ByRef(Owner.Sig) }) { Type = Owner.Sig }
                : new HArg(0) { Type = Receiver.Sig };
            object[] semArgs = Owner.IsValueType ? [expression, Owner.Sig] : [expression];
            ((IDictionary)Get(builder, "_sem"))[receiver] = Activator.CreateInstance(semType, All, null, semArgs, null)!;
            Node constant = fn.NewNode(Op.Const, VT.I64, null); constant.Imm = (Owner.IsValueType ? 0 : 16) + offset;
            Node pointer = fn.NewNode(Op.Add, VT.I64, block, receiver, constant);
            Node load = fn.NewNode(Op.Load, size == 1 ? VT.I8 : size == 2 ? VT.I16 : VT.I32, block, pointer); load.Addr = address;
            object place = Call(builder, "ResolvePlace", pointer, size)!;
            return Call(builder, "PartialScalarFieldRead", load, place);
        }
    }
    private static object Box(Type type, ulong bits)
    {
        if (type.IsEnum) return Enum.ToObject(type, Box(Enum.GetUnderlyingType(type), bits));
        if (type == typeof(short)) return unchecked((short)bits);
        if (type == typeof(ushort)) return unchecked((ushort)bits);
        if (type == typeof(char)) return unchecked((char)bits);
        if (type == typeof(int)) return unchecked((int)bits);
        if (type == typeof(uint)) return unchecked((uint)bits);
        if (type == typeof(long)) return unchecked((long)bits);
        return bits;
    }
    private static uint Oracle(ulong bits, int offset, int size)
    {
        byte[] bytes = new byte[8]; BinaryPrimitives.WriteUInt64LittleEndian(bytes, bits);
        return size == 1 ? bytes[offset] : size == 2
            ? BinaryPrimitives.ReadUInt16LittleEndian(bytes.AsSpan(offset))
            : BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(offset));
    }
    private static void Clr()
    {
        foreach (Il2CppTypeEnum type in new[] { Il2CppTypeEnum.I2, Il2CppTypeEnum.U2, Il2CppTypeEnum.Char,
            Il2CppTypeEnum.I4, Il2CppTypeEnum.U4, Il2CppTypeEnum.I8, Il2CppTypeEnum.U8 })
        foreach (int size in new[] { 1, 2, 4 }.Where(n => n < Width(type)))
        {
            int offset = Width(type) - size;
            var f = new Fixture(type, [Load(size, offset), 0xD65F03C0], inherited: type == Il2CppTypeEnum.U4);
            var c = f.Compile();
            object value = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(c.Type);
            foreach (ulong bits in new[] { 0UL, ulong.MaxValue, 0xFEDCBA9876543210UL, 0x8000FF81ABCDEF01UL })
            {
                c.Field.SetValue(value, Box(c.Field.FieldType, bits));
                uint actual = (uint)c.Read.Invoke(null, [value])!;
                Check(actual == Oracle(bits, offset, size), type + "/" + size + " matches independent byte oracle");
                Check(Equals(c.Field.GetValue(value), Box(c.Field.FieldType, bits)), "A slice read does not write its field");
            }
            bool nullFault = false;
            try { c.Read.Invoke(null, [null]); }
            catch (TargetInvocationException e) when (e.InnerException is NullReferenceException) { nullFault = true; }
            Check(nullFault, "Class receiver null still faults");
        }
        var enumeration = new Fixture(Il2CppTypeEnum.U4, [Load(1, 3), 0xD65F03C0], enumeration: true);
        var ec = enumeration.Compile();
        object ev = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(ec.Type);
        ec.Field.SetValue(ev, Box(ec.Field.FieldType, 0xF1234567));
        Check((uint)ec.Read.Invoke(null, [ev])! == 0xF1, "Enum underlying bits retain high byte");

        // Native code reads the byte, overwrites the containing field, then returns the old byte.
        var mutation = new Fixture(Il2CppTypeEnum.U4,
            [Load(1, 3, 2), 0xB9001001, 0x2A0203E0, 0xD65F03C0], mutate: true);
        var mc = mutation.Compile();
        object mv = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(mc.Type);
        mc.Field.SetValue(mv, 0xA5123456u);
        Check((uint)mc.Read.Invoke(null, [mv, 0x38ABCDEFu])! == 0xA5, "Load value is retained across later whole-field write");
        Check((uint)mc.Field.GetValue(mv)! == 0x38ABCDEFu, "Later write remains and uses original receiver");
    }
    private static void Boundaries()
    {
        uint[] ordinary = [Load(1, 3), 0xD65F03C0];
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary).Direct(1, 3) != null, "Direct positive reaches field slice rule");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary, overlapping: true).Direct(1, 3) == null, "Overlapping layout rejected");
        Check(new Fixture(Il2CppTypeEnum.R4, ordinary).Direct(1, 3) == null, "Floating field rejected");
        Check(new Fixture(Il2CppTypeEnum.U8, ordinary, pointer: true).Direct(1, 3) == null, "Pointer bits rejected");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary).Direct(2, 3) == null, "Cross-field read rejected");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary).Direct(1, 3, 0) == null, "Unproven source instruction rejected");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary).Direct(1, 3, 0x1001) == null, "Unaligned source instruction rejected");
        Check(new Fixture(Il2CppTypeEnum.U4, [0x39C04C00, 0xD65F03C0]).Direct(1, 3) == null, "Signed-load instruction remains outside this proof");
        Check(new Fixture(Il2CppTypeEnum.U4, [0x08DFFC00, 0xD65F03C0]).Direct(1, 3) == null, "Acquire instruction rejected");
        Check(new Fixture(Il2CppTypeEnum.U4, [ordinary[0], 0xD5033BBF, 0xD65F03C0]).Direct(1, 3) == null, "Barrier-based volatile access rejected");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary, structure: true).Direct(1, 3) == null, "Struct chunk copy provenance preserved");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary).Direct(1, 0) == null, "Existing low-byte field interpretation unchanged");
        var format = new Fixture(Il2CppTypeEnum.U4, ordinary); format.Image.Kind = Enum.GetValues<ImageFormat>().First(x => x != ImageFormat.Elf);
        Check(format.Direct(1, 3) == null, "Non-ELF image rejected");
    }
    private static void InheritedBoundaries()
    {
        uint[] ordinary = [Load(1, 3), 0xD65F03C0];
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary, inherited: true).Direct(1, 3) != null,
            "The base field is accounted for in its own declaring layout");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary, inherited: true, derivedAdjacent: true).Direct(1, 3) != null,
            "A nonoverlapping derived field does not prevent a proved base slice");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary, inherited: true, derivedOverlap: true).Direct(1, 3) == null,
            "An overlapping derived alias rejects the base-field slice");
        Check(new Fixture(Il2CppTypeEnum.U4, ordinary, inherited: true, overlapping: true).Direct(1, 3) == null,
            "An overlapping base alias rejects the inherited slice");
        var unknown = new Fixture(Il2CppTypeEnum.U4, ordinary, inherited: true);
        unknown.Field.Offset = -1;
        Check(unknown.Direct(1, 3) == null, "An unknown ancestor layout is not guessed");
    }
    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group NAME and/or --report FILE");
        }
        var groups = new Dictionary<string, Action> { ["field-slices-clr"] = Clr, ["field-slices-boundaries"] = Boundaries, ["inherited-field-boundaries"] = InheritedBoundaries };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception e) { failed.Add(name + ": " + e.Message); Console.Error.WriteLine(e); }
        }
        string json = JsonSerializer.Serialize(new { group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location) }, new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
