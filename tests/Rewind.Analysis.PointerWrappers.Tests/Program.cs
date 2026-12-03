using System.Buffers.Binary;
using System.Reflection;
using System.Runtime.InteropServices;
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
    private static void Check(bool value, string why) { assertions++; if (!value) throw new InvalidOperationException(why); }
    private static object Get(object target, string name) => target.GetType().GetField(name, All)!.GetValue(target)!;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image(uint[] code)
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("fixture", 0x1000, 0x804, SectionFlags.Read | SectionFlags.Execute));
            for (int i = 0; i < code.Length; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), code[i]);
            BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(0x800), 0xD4200000);
            FunctionTable.Add(new FunctionRange(0x1000, 0x1000 + (ulong)code.Length * 4, 0));
            FunctionTable.Add(new FunctionRange(0x1800, 0x1804, 0));
        }
    }
    private sealed class Fixture
    {
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner, Header, Wrapper;
        public readonly TypeSig WrapperType;
        public readonly MethodDef Run, Producer;
        public readonly FieldDef Source, Calls;
        public readonly ProgramAnalysis Analysis;
        public readonly string Operation;
        public readonly bool Generic;
        private readonly List<TypeDef> types = [];
        private int fieldIndex;
        public Fixture(string operation, bool generic = false, string shape = "pointer")
        {
            Operation = operation; Generic = generic;
            uint[] code = operation switch
            {
                "read" => [0xB9400800, 0xD65F03C0], // ldr w0,[x0,#8]; ret
                "store" => [0xB9000801, 0xD65F03C0], // str w1,[x0,#8]; ret
                "bits" => [0xCA010000, 0xD65F03C0], // eor x0,x0,x1; ret
                "alias" => [0xF9400002, 0xF9000001, 0xB9400840, 0xD65F03C0], // old=*slot; *slot=replacement; read old+8
                "field-alias" => [0xF9400802, 0xF9000801, 0xB9400840, 0xD65F03C0], // old=holder.Value; replace it; read old pointer
                "getter" => [0xA9BF7BFD, 0x940001FF, 0xB9400800, 0xA8C17BFD, 0xD65F03C0],
                "snapshot" or "snapshot-raw" or "snapshot-wide" =>
                    [0xA9BE7BFD, 0xA90153F3, 0xAA0003F3,
                     operation == "snapshot-wide" ? 0xB9800814U : 0xB9400814U,
                     0x34000062, 0x940001FB, 0x14000002, 0xB9000A61,
                     operation == "snapshot-wide" ? 0xAA1403E0U : 0x2A1403E0U,
                     0xA94153F3, 0xA8C27BFD, 0xD65F03C0],
                // Save Length, branch to a mutating call or an aliased store, and return the saved value.
                "snapshot-index-signed" or "snapshot-index-unsigned" =>
                    [0xA9BE7BFD, 0xA90153F3, 0xAA0003F3,
                     operation == "snapshot-index-signed" ? 0xB9800814U : 0xB9400814U,
                     0x34000062, 0x940001FB, 0x14000002, 0xB9000A61,
                     0xF9400263, 0x8B140863, 0xB9400060, 0xA94153F3, 0xA8C27BFD, 0xD65F03C0],
                // The same capture, then ldr x3,[x19]; add x3,x3,x20,lsl #2; ldr w0,[x3].
                _ => [0xD65F03C0],
            };
            var image = new Image(code);
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            Model = new Il2CppModel(image, metadata, binary);
            string name = "PointerWrapperFixture" + Guid.NewGuid().ToString("N");
            Assembly = new AssemblyModel { Name = name, ImageName = name + ".dll" }; Model.Assemblies = [Assembly];
            Owner = NewType("Operations", false); Header = NewType(generic ? "Header`1" : "Header", true);
            Wrapper = NewType(generic ? "Wrapper`1" : "Wrapper", true);
            TypeSig i4 = Primitive(Il2CppTypeEnum.I4), i8 = Primitive(Il2CppTypeEnum.I8);
            TypeSig headerElement = i4, headerType = Header.Sig;
            if (generic)
            {
                var h = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = Header };
                var w = new GenericParam { Index = 1, Position = 0, Name = "T", OwnerType = Wrapper };
                Header.GenericParameters = [h]; Wrapper.GenericParameters = [w]; Model.GenericParams = [h, w];
                headerElement = Model.Sigs.GenericParam(h);
                headerType = Model.Sigs.GenericInst(Header, [Model.Sigs.GenericParam(w)]);
            }
            AddField(Header, "Data", Model.Sigs.Pointer(headerElement), 0);
            AddField(Header, "Length", i4, 8); AddField(Header, "Capacity", i4, 12);
            TypeSig pointer = Model.Sigs.Pointer(headerType);
            switch (shape)
            {
                case "pointer": AddField(Wrapper, "Pointer", pointer, 0); break;
                case "nested":
                    var inner = NewType("Inner", true); AddField(inner, "Pointer", pointer, 0);
                    AddField(Wrapper, "Inner", inner.Sig, 0); break;
                case "pair": AddField(Wrapper, "First", pointer, 0); AddField(Wrapper, "Second", pointer, 8); break;
                case "overlap":
                    Wrapper.Flags = TypeDef.ExplicitLayout | TypeDef.Sealed | 1;
                    AddField(Wrapper, "First", pointer, 0); AddField(Wrapper, "Second", pointer, 0); break;
                case "padding": AddField(Wrapper, "Pointer", pointer, 8); break;
                case "tail": AddField(Wrapper, "Pointer", pointer, 0); Wrapper.Sizes = new RawTypeSizes(32, 16, 0, 0); break;
                case "unknown": AddField(Wrapper, "Pointer", pointer, -17); break;
                case "reference": AddField(Wrapper, "Value", Primitive(Il2CppTypeEnum.Object), 0); break;
                case "byref": AddField(Wrapper, "Value", Model.Sigs.ByRef(i4), 0); break;
                case "native": AddField(Wrapper, "Value", Primitive(Il2CppTypeEnum.I), 0); break;
                case "integer": AddField(Wrapper, "Value", i8, 0); break;
                default: throw new ArgumentException(shape);
            }
            WrapperType = generic ? Model.Sigs.GenericInst(Wrapper, [i4]) : Wrapper.Sig;
            TypeDef? holder = operation == "field-alias" ? NewType("Holder", false) : null;
            if (holder != null) AddField(holder, "Value", WrapperType, 16);
            Source = AddField(Owner, "Source", WrapperType, 0, 0x16);
            Calls = AddField(Owner, "Calls", i4, 8, 0x16);
            TypeSig[] args = operation switch
            {
                "getter" => [],
                "snapshot" or "snapshot-wide" or "snapshot-index-signed" or "snapshot-index-unsigned" => [WrapperType, i4, i4],
                "snapshot-raw" => [Model.Sigs.Pointer(i4), i4, i4],
                "store" => [WrapperType, i4],
                "bits" => [WrapperType, Primitive(Il2CppTypeEnum.U8)],
                "alias" => [Model.Sigs.ByRef(WrapperType), WrapperType],
                "field-alias" => [holder!.Sig, WrapperType],
                _ => [WrapperType],
            };
            Run = new MethodDef { Index = 0, DeclaringType = Owner, Name = "Run", Address = 0x1000,
                Flags = MethodDef.Static | 6, ImplFlags = 8, Slot = MethodDef.InvalidSlot, Token = 0x06000001,
                ReturnType = Primitive(operation == "store" ? Il2CppTypeEnum.Void : operation == "bits" ? Il2CppTypeEnum.U8 :
                    operation == "snapshot-wide" ? Il2CppTypeEnum.I8 : Il2CppTypeEnum.I4),
                Parameters = args.Select((t, i) => new ParamDef { Position = i, Index = i, Name = "v" + i, Type = t }).ToArray() };
            Producer = new MethodDef { Index = 1, DeclaringType = Owner, Name = "Produce", Address = 0x1800,
                Flags = MethodDef.Static | 6, ImplFlags = 8, Slot = MethodDef.InvalidSlot, Token = 0x06000002, ReturnType = WrapperType };
            if (operation.StartsWith("snapshot", StringComparison.Ordinal))
            {
                Producer.Name = "Mutate"; Producer.ReturnType = Primitive(Il2CppTypeEnum.Void);
                Producer.Parameters = args.Take(2).Select((t, i) => new ParamDef { Position = i, Index = i + 3, Name = "v" + i, Type = t }).ToArray();
            }
            Owner.Methods = [Run, Producer]; Model.Methods = Owner.Methods; Model.Types = types.ToArray();
            Model.Fields = types.SelectMany(t => t.Fields).ToArray();
            Model.MethodsByAddress[Run.Address] = [Run]; Model.MethodsByAddress[Producer.Address] = [Producer];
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
        private FieldDef AddField(TypeDef owner, string name, TypeSig type, int offset, ushort attrs = 6)
        {
            var field = new FieldDef { Index = fieldIndex, DeclaringType = owner, Name = name, Type = type,
                Token = 0x04000001U + (uint)fieldIndex++, Offset = offset + (owner.IsValueType ? 16 : 0), Attrs = attrs };
            owner.Fields = [.. owner.Fields, field]; return field;
        }
        public HirBuilder Direct()
        {
            var function = new Function { Address = 0x1000, End = 0x1004, Regs = RegisterModel.Arm64 };
            var block = new Block { Id = 0, Start = 0x1000, End = 0x1004 };
            function.Blocks.Add(block); block.Nodes.Add(function.NewNode(Op.Return, VT.None, block));
            return new HirBuilder(Analysis, new LiftedMethod { Function = function, Method = Run,
                Abi = Analysis.Abi.For(Run, [], []), Normalization = new NormalizeResult() });
        }
    }
    private sealed record Compiled(Fixture Fixture, MethodInfo Run, Type Wrapper, Type Owner, HMethod Hir);
    private static Compiled Compile(Fixture f, HMethod? prepared = null)
    {
        HMethod hir = prepared ?? new MethodPipeline(f.Analysis).Recover(f.Run);
        Console.WriteLine($"Fixture operation={f.Operation}, generic={f.Generic}, fields={string.Join(",", f.Wrapper.Fields.Select(x => x.Name))}");
        Console.WriteLine(HirPrinter.Print(hir));
        Check(hir.Problems.Count == 0, "Complete pointer recovery has no diagnostics: " + string.Join("; ", hir.Problems));
        var emitter = new AssemblyEmitter(f.Model);
        // This small synthetic model has no core-library hierarchy. Set the real CLR bases before
        // DefineMembers imports any GenericInstanceType: Cecil captures its value-type identity then.
        // Keep the same stages and order as AssemblyEmitter.Build; adding bases afterwards is too late.
        void Stage(string name, params object[] arguments) =>
            typeof(AssemblyEmitter).GetMethod(name, All)!.Invoke(emitter, arguments);
        Stage("CreateAssemblies");
        Stage("CreateTypeShells");
        Stage("MarkPrimitives");
        foreach (TypeDef type in f.Model.Types)
            emitter[type].BaseType = emitter[type].Module.ImportReference(type.IsValueType ? typeof(ValueType) : typeof(object));
        foreach (TypeDef type in f.Model.Types) Stage("DefineHierarchy", type);
        foreach (TypeDef type in f.Model.Types) Stage("DefineMembers", type);
        foreach (TypeDef type in f.Model.Types) Stage("DefineOverrides", type);
        Stage("DefineAttributes");
        using var coreLibrary = EmissionCoreLibrary.Attach(f.Model, emitter);
        string? issue = new BodyEmitter(emitter, f.Model).Emit(f.Run, hir);
        Check(issue == null, "BodyEmitter accepts the recovered pointer expressions: " + issue);
        foreach (var instruction in emitter[f.Run].Body.Instructions) Console.WriteLine(instruction);
        var body = new Mono.Cecil.Cil.MethodBody(emitter[f.Producer]); emitter[f.Producer].Body = body;
        var il = body.GetILProcessor();
        il.Append(il.Create(OpCodes.Ldsfld, emitter[f.Calls])); il.Append(il.Create(OpCodes.Ldc_I4_1));
        il.Append(il.Create(OpCodes.Add)); il.Append(il.Create(OpCodes.Stsfld, emitter[f.Calls]));
        if (f.Operation.StartsWith("snapshot", StringComparison.Ordinal)) EmitSnapshotMutator(f, emitter, il);
        else { il.Append(il.Create(OpCodes.Ldsfld, emitter[f.Source])); il.Append(il.Create(OpCodes.Ret)); }
        using var stream = new MemoryStream(); emitter.Assemblies[f.Assembly].Write(stream);
        var assembly = System.Reflection.Assembly.Load(stream.ToArray());
        Type owner = assembly.GetType("Fixture.Operations", true)!, wrapper = assembly.GetType(f.Generic ? "Fixture.Wrapper`1" : "Fixture.Wrapper", true)!;
        if (f.Generic) wrapper = wrapper.MakeGenericType(typeof(int));
        return new Compiled(f, owner.GetMethod("Run")!, wrapper, owner, hir);
    }
    private static unsafe object Value(Type type, IntPtr pointer)
    {
        object result = Activator.CreateInstance(type)!;
        FieldInfo field = type.GetFields(BindingFlags.Public | BindingFlags.Instance).Single();
        field.SetValue(result, field.FieldType.IsPointer ? Pointer.Box(pointer.ToPointer(), field.FieldType) : Value(field.FieldType, pointer));
        return result;
    }
    private static unsafe IntPtr PointerOf(object value)
    {
        FieldInfo field = value.GetType().GetFields(BindingFlags.Public | BindingFlags.Instance).Single();
        object held = field.GetValue(value)!;
        return field.FieldType.IsPointer ? new IntPtr(Pointer.Unbox(held)) : PointerOf(held);
    }
    private static void NativePointerClr()
    {
        foreach (var (generic, shape) in new[] { (false, "pointer"), (true, "pointer"), (false, "nested") })
        {
            var read = Compile(new Fixture("read", generic, shape));
            var write = Compile(new Fixture("store", generic, shape));
            var bits = Compile(new Fixture("bits", generic, shape));
            var alias = Compile(new Fixture("alias", generic, shape));
            IntPtr first = Marshal.AllocHGlobal(16), second = Marshal.AllocHGlobal(16);
            try
            {
                Marshal.WriteInt64(first, 0); Marshal.WriteInt64(second, 0);
                Marshal.WriteInt32(first, 12, 300); Marshal.WriteInt32(second, 12, 500);
                foreach (int value in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
                {
                    Marshal.WriteInt32(first, 8, value); Marshal.WriteInt32(second, 8, ~value);
                    int observed = (int)read.Run.Invoke(null, [Value(read.Wrapper, first)])!;
                    Check(observed == value,
                        $"A complete pointer wrapper retains the pointee field and byte offset (generic={generic}, shape={shape}, actual={observed}, expected={value})");
                    object?[] arguments = [Value(alias.Wrapper, first), Value(alias.Wrapper, second)];
                    observed = (int)alias.Run.Invoke(null, arguments)!;
                    Check(observed == value && PointerOf(arguments[0]!) == second,
                        $"A pointer captured before an aliased wrapper write still addresses the old allocation (generic={generic}, shape={shape}, actual={observed}, expected={value})");
                    object shared = Value(write.Wrapper, first);
                    write.Run.Invoke(null, [shared, ~value]);
                    observed = (int)read.Run.Invoke(null, [Value(read.Wrapper, first)])!;
                    Check(observed == ~value,
                        $"Copied wrappers retain the same native pointee and preserve store aliasing (generic={generic}, shape={shape}, actual={observed}, expected={~value})");
                }
                foreach (ulong mask in new[] { 0UL, ulong.MaxValue, 0xFFFF0000FFFF0000UL })
                    Check((ulong)bits.Run.Invoke(null, [Value(bits.Wrapper, first), mask])! ==
                        (unchecked((ulong)first.ToInt64()) ^ mask), "Pointer-to-integer operations preserve all native address bits");
            }
            finally { Marshal.FreeHGlobal(first); Marshal.FreeHGlobal(second); }
        }
    }
    private static void FieldCaptureClr()
    {
        foreach (string shape in new[] { "pointer", "nested" })
        {
            var compiled = Compile(new Fixture("field-alias", shape: shape));
            Type holderType = compiled.Wrapper.Assembly.GetType("Fixture.Holder", true)!;
            FieldInfo field = holderType.GetField("Value")!;
            IntPtr first = Marshal.AllocHGlobal(16), second = Marshal.AllocHGlobal(16);
            try
            {
                Marshal.WriteInt64(first, 0); Marshal.WriteInt64(second, 0);
                Marshal.WriteInt32(first, 12, 100); Marshal.WriteInt32(second, 12, 200);
                foreach (int value in new[] { 0, 1, -1, int.MinValue, int.MaxValue, 0x12345678 })
                {
                    Marshal.WriteInt32(first, 8, value); Marshal.WriteInt32(second, 8, ~value);
                    object holder = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(holderType);
                    field.SetValue(holder, Value(compiled.Wrapper, first));
                    int actual = (int)compiled.Run.Invoke(null, [holder, Value(compiled.Wrapper, second)])!;
                    Check(actual == value && PointerOf(field.GetValue(holder)!) == second,
                        $"A whole wrapper loaded from a mutable object field retains its original pointer after that field changes (shape={shape}, actual={actual}, expected={value})");
                }
            }
            finally { Marshal.FreeHGlobal(first); Marshal.FreeHGlobal(second); }
        }
    }

    private static void GetterAndRejections()
    {
        foreach (bool generic in new[] { false, true })
        {
            var compiled = Compile(new Fixture("getter", generic));
            IntPtr data = Marshal.AllocHGlobal(16);
            try
            {
                Marshal.WriteInt64(data, 0); Marshal.WriteInt32(data, 12, 99);
                foreach (int length in new[] { -1, 0, 42 })
                {
                    Marshal.WriteInt32(data, 8, length);
                    compiled.Owner.GetField("Source")!.SetValue(null, Value(compiled.Wrapper, data));
                    compiled.Owner.GetField("Calls")!.SetValue(null, 0);
                    Check((int)compiled.Run.Invoke(null, null)! == length &&
                        (int)compiled.Owner.GetField("Calls")!.GetValue(null)! == 1,
                        "An effectful wrapper-producing call is evaluated exactly once before its pointer is read");
                }
            }
            finally { Marshal.FreeHGlobal(data); }
        }
        foreach (string shape in new[] { "pair", "overlap", "padding", "tail", "unknown", "reference", "byref", "native", "integer" })
        {
            var f = new Fixture("direct", shape: shape); var builder = f.Direct();
            HExpr value = new HArg(0) { Type = f.WrapperType };
            object? result = typeof(HirBuilder).GetMethod("PointerWrapperValue", All)!.Invoke(builder, [value]);
            Check(result == null, "No unwrapping without one complete, known native pointer: " + shape);
            Check(((HMethod)Get(builder, "_h")).Locals.Count == 0, "Rejected wrapper proofs introduce no evaluation or storage");
        }
        var open = new Fixture("direct", generic: true); var direct = open.Direct();
        foreach (TypeSig type in new[] { open.Wrapper.Sig,
            open.Model.Sigs.GenericInst(open.Wrapper, [open.Model.Sigs.GenericParam(open.Wrapper.GenericParameters[0])]) })
            Check(typeof(HirBuilder).GetMethod("PointerWrapperValue", All)!.Invoke(direct, [new HArg(0) { Type = type }]) == null,
                "Bare/open generic wrappers retain their unknown signature");
        foreach (Il2CppTypeEnum target in new[] { Il2CppTypeEnum.R4, Il2CppTypeEnum.R8, Il2CppTypeEnum.Boolean })
        {
            var f = new Fixture("direct"); var builder = f.Direct();
            Check(typeof(HirBuilder).GetMethod("PointerWrapperNumber", All)!.Invoke(builder,
                [new HArg(0) { Type = f.WrapperType }, f.Primitive(target)]) == null,
                "Native pointer bits are not interpreted as floating values or truth values");
        }
    }
    private static int Main(string[] args)
    {
        string group = "all"; string? report = null;
        for (int i = 0; i < args.Length; i++)
        {
            if (args[i] == "--group" && ++i < args.Length) group = args[i];
            else if (args[i] == "--report" && ++i < args.Length) report = args[i];
            else throw new ArgumentException("Expected --group <native-pointer-clr|getter-and-rejections|field-capture-clr|header-snapshot-clr|header-index-snapshot-clr|all> and/or --report <file>.");
        }
        var groups = new Dictionary<string, Action> { ["native-pointer-clr"] = NativePointerClr, ["getter-and-rejections"] = GetterAndRejections, ["field-capture-clr"] = FieldCaptureClr, ["header-snapshot-clr"] = HeaderSnapshotClr, ["header-index-snapshot-clr"] = HeaderIndexSnapshotClr };
        if (group != "all" && !groups.ContainsKey(group)) throw new ArgumentException("Unknown group " + group);
        foreach (var (name, action) in groups)
        {
            if (group != "all" && group != name) continue;
            try { action(); passed.Add(name); }
            catch (Exception e) { failed.Add(name + ": " + e.Message); Console.Error.WriteLine(e); }
        }
        string json = JsonSerializer.Serialize(new { suite = "single-native-pointer-wrappers", group, assertions, passed, failed,
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(BodyEmitter).Assembly.Location),
            scope = "New pointer wrapper groups only: actual ARM64 recovery and emitted CLR, raw allocated memory, closed generic/nested layouts, load-before-alias-store, shared pointees, effectful getter, and strict rejection boundaries." },
            new JsonSerializerOptions { WriteIndented = true });
        Console.WriteLine(json); if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        return failed.Count == 0 ? 0 : 1;
    }
}
