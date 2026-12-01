using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private const string Group = "runtime-field-int-values";
    private const string Scope = "Exact int template field value ABI, low-32-bit payload, native capture preservation and CLR null/effect ordering; no native batch acceptance asserted.";
    private const string IntWriter = "_Z40il2cpp_codegen_write_instance_field_dataIiEvPvP9FieldInfoNSt6__ndk111common_typeIJT_EE4typeE";
    private const string RawWriter = "_Z40il2cpp_codegen_write_instance_field_dataPvP9FieldInfoS_j";
    private static int assertions;
    private static readonly List<string> cases = [];
    private static object Get(object value, string name) => value.GetType().GetField(name, Instance)!.GetValue(value)!;
    private static void Set(object value, string name, object data) => value.GetType().GetField(name, Instance)!.SetValue(value, data);
    private static object? Invoke(object value, string name, params object?[] args) =>
        value.GetType().GetMethod(name, Instance)!.Invoke(value, args);
    private static object Meaning(string name, params object?[] args) =>
        Activator.CreateInstance(typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover." + name, true)!,
            Instance, null, args, null)!;
    private static void Check(bool valid, string reason)
    {
        assertions++;
        if (!valid) throw new InvalidOperationException(reason);
    }

    private static int Main(string[] args)
    {
        string? group = null, journal = null, report = null;
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group, --journal and --report");
            }
        }
        if ((group != Group && group != AggregateGroup) || journal == null || report == null)
            throw new ArgumentException("The explicit fixture group, journal and new report are required.");
        if (File.Exists(report)) throw new IOException("The report already exists.");
        static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
        var identity = new
        {
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(HirBuilder).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            output_sha256 = Hash(typeof(AssemblyEmitter).Assembly.Location),
            cecil_sha256 = Hash(typeof(Mono.Cecil.AssemblyDefinition).Assembly.Location)
        };
        string key = Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(identity))));
        bool priorPass = false;
        if (File.Exists(journal))
            foreach (string line in File.ReadLines(journal))
            {
                if (string.IsNullOrWhiteSpace(line)) continue;
                using JsonDocument document = JsonDocument.Parse(line);
                JsonElement row = document.RootElement;
                if (row.GetProperty("identity_key").GetString() == key &&
                    row.GetProperty("group").GetString() == group &&
                    row.GetProperty("status").GetString() == "pass") priorPass = true;
            }
        string? error = null;
        if (!priorPass)
            try { if (group == Group) RunCases(); else RunAggregateCases(); }
            catch (Exception exception) { error = exception.ToString(); }
        var result = new
        {
            identity_key = key, group, status = priorPass ? "skip-pass" : error == null ? "pass" : "fail",
            assertions, cases, error, utc = DateTime.UtcNow.ToString("O")
        };
        string json = JsonSerializer.Serialize(result);
        File.AppendAllText(journal, json + Environment.NewLine);
        Console.WriteLine(json);
        using (var stream = new FileStream(report, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            JsonSerializer.Serialize(stream, new { identity, identity_key = key, groups = new[] { result }, scope = group == Group ? Scope : AggregateScope },
                new JsonSerializerOptions { WriteIndented = true });
        return error == null ? 0 : 1;
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x2000];
            Sections.Add(new ImageSection("fixture", MemoryBase, 0x2000, SectionFlags.Read | SectionFlags.Execute));
        }
        public void Architecture(CpuArch arch) => Arch = arch;
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Owner;
        public readonly TypeSig OwnerType, I4, I8;
        public readonly FieldDef Field, Counter;
        public readonly MethodDef Write, Produce;
        public readonly ProgramAnalysis Analysis;
        public readonly Function Function = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        public readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly HBlock Output = new() { Id = 0 };
        public readonly Node Object, Descriptor, Input, Call;
        public readonly bool Generic, Tail, ProducingCall;
        public HelperInfo Helper;
        public CallInfo Info => (CallInfo)Call.Aux!;
        public IDictionary Meanings => (IDictionary)Get(Builder, "_sem");

        public Fixture(int captures = 4, bool tail = false, bool generic = false, bool producingCall = false,
            Il2CppTypeEnum fieldKind = Il2CppTypeEnum.I4)
        {
            Generic = generic; Tail = tail; ProducingCall = producingCall;
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            Assembly = new AssemblyModel { Name = "RuntimeFieldValues" + Guid.NewGuid().ToString("N") };
            Assembly.ImageName = Assembly.Name + ".dll";
            Owner = new TypeDef { Index = 0, Token = 0x02000001, Namespace = "Fixture", Assembly = Assembly,
                Name = generic ? "Box" + (char)96 + "1" : "Box", Flags = TypeDef.Sealed | 1 };
            Owner.Sig = Model.Sigs.TypeDef(Owner);
            if (generic)
            {
                var parameter = new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = Owner };
                Owner.GenericParameters = [parameter];
                OwnerType = Model.Sigs.GenericInst(Owner, [Model.Sigs.GenericParam(parameter)]);
            }
            else OwnerType = Owner.Sig;
            I4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4); I8 = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            FieldDef NewField(int index, string name, TypeSig type, int offset, ushort attrs = 6) =>
                new() { Index = index, Token = 0x04000001U + (uint)index, Name = name, Type = type,
                    DeclaringType = Owner, Offset = offset, Attrs = attrs };
            Field = NewField(1, "Value", Model.Sigs.Primitive(fieldKind), 24);
            Counter = NewField(3, "Counter", I4, 0, 0x16);
            Owner.Fields = [NewField(0, "Prefix", I8, 16), Field, NewField(2, "Suffix", I4, 28), Counter];
            Write = new MethodDef { Index = 0, Token = 0x06000001, Name = "Write", Address = Function.Address,
                DeclaringType = Owner, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
                ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Index = 0, Position = 0, Name = "target", Type = OwnerType },
                    new ParamDef { Index = 1, Position = 1, Name = "bits", Type = I8 }] };
            Produce = new MethodDef { Index = 1, Token = 0x06000002, Name = "Produce", Address = 0x1200,
                DeclaringType = Owner, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = I4 };
            Owner.Methods = [Write, Produce]; Assembly.Types.Add(Owner);
            Model.Assemblies = [Assembly]; Model.Types = [Owner]; Model.Fields = Owner.Fields; Model.Methods = Owner.Methods;
            Helper = new(HelperKind.WriteInstanceFieldData, captures, false, false, IntWriter);
            var helpers = new Rewind.Analysis.Runtime.RuntimeHelpers(); helpers.Add(0x1800, Helper);
            Analysis = new ProgramAnalysis(Model, helpers);
            Function.Blocks.Add(Block);
            Object = Parameter(0); Descriptor = Constant(0x1900); Input = Parameter(1);
            if (producingCall)
            {
                Node origin = Add(Op.Call, VT.None);
                origin.Aux = new CallInfo { Target = Produce.Address, Slots = [] };
                Input = Add(Op.Proj, VT.I64, origin); Input.Imm = CallResult.IntReturn;
            }
            var inputs = new List<Node> { Object, Descriptor, Input };
            if (captures == 4) inputs.Add(Constant(0));
            Call = Add(tail ? Op.TailCall : Op.Call, VT.None, inputs.ToArray()); Call.Addr = 0x1040;
            Call.Aux = new CallInfo { Target = 0x1800,
                Slots = Enumerable.Range(0, captures).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            if (!tail) Add(Op.Return, VT.None);
            Builder = new HirBuilder(Analysis, new LiftedMethod { Function = Function, Method = Write,
                ClassArguments = generic ? ((GenericInstSig)OwnerType).Arguments : [], MethodArguments = [],
                Normalization = new NormalizeResult(),
                Abi = Analysis.Abi.For(Write, generic ? ((GenericInstSig)OwnerType).Arguments : [], []) });
            Hir = (HMethod)Get(Builder, "_h"); Hir.Blocks.Add(Output);
            Set(Builder, "_cur", Output); Set(Builder, "_block", Block);
            Meanings[Object] = Meaning("SVal", new HArg(0) { Type = OwnerType });
            // The descriptor is an independently established exact runtime FieldInfo, as in the
            // existing field-table recovery. This fixture exercises its actual InstanceField caller.
            Meanings[Descriptor] = Meaning("SFieldInfo", Field, OwnerType);
            Meanings[Input] = Meaning("SVal", producingCall
                ? (HExpr)new HCall { Method = Produce, DeclaringType = OwnerType, Type = I4 }
                : new HArg(1) { Type = I8 });
        }

        public Node Constant(long value, VT type = VT.I64)
        {
            Node node = Function.NewNode(Op.Const, type, null); node.Imm = value; return node;
        }
        public Node Parameter(int number)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = number;
            Function.Params[number] = node; return node;
        }
        public Node Add(Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, Block, inputs);
            node.Addr = 0x1010 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(node); return node;
        }
        public void ChangeHelper(HelperInfo helper) { Helper = helper; Analysis.Helpers.Add(0x1800, helper); }
        public void Emit()
        {
            Set(Builder, "_cfg", new Cfg(Function));
            var uses = (Dictionary<Node, List<Node>>)Get(Builder, "_uses"); uses.Clear();
            foreach (var (node, readers) in DeadCode.Uses(Function)) uses[node] = readers;
            var positions = (IDictionary)Get(Builder, "_position");
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
            Invoke(Builder, "EmitHelperCall", Call, Helper, Call.Op == Op.TailCall);
        }
        public HAssign[] Writes() => Output.Statements.OfType<HAssign>()
            .Where(a => a.Target is HField field && ReferenceEquals(field.Field, Field)).ToArray();
        public HMethod ProducerHir()
        {
            var method = new HMethod { Method = Produce };
            var block = new HBlock { Id = 0 }; method.Blocks.Add(block);
            HField Count() => new() { Field = Counter, DeclaringType = OwnerType, Type = I4 };
            block.Statements.Add(new HAssign(Count(), new HBinary(HBinaryOp.Add, Count(), new HConst(1, I4)) { Type = I4 }));
            block.Statements.Add(new HReturn(new HConst(unchecked((int)0x89ABCDEF), I4)));
            return method;
        }
    }

    private static Fixture Accept(string name, Fixture fixture)
    {
        string original = fixture.Function.Dump();
        fixture.Emit();
        HAssign[] writes = fixture.Writes();
        Check(writes.Length == 1 && ReferenceEquals(writes[0].Value.Type, fixture.I4),
            name + " writes the exact I4 field once using a recovered low-32 value");
        Check(fixture.Hir.Problems.Count == 0, name + " retains no unproved helper marker");
        Check(fixture.Function.Dump() == original, name + " does not delete a native node or physical capture");
        Check(!fixture.Tail || fixture.Output.Statements.Last() is HReturn { Value: null },
            name + " retains a void terminal return");
        cases.Add(name); return fixture;
    }

    private static void Reject(string name, Action<Fixture> mutate, bool tail = false,
        Il2CppTypeEnum fieldKind = Il2CppTypeEnum.I4)
    {
        var fixture = new Fixture(tail: tail, fieldKind: fieldKind); mutate(fixture);
        string original = fixture.Function.Dump();
        fixture.Emit();
        Check(fixture.Writes().Length == 0, name + " cannot become a typed field assignment");
        Check(fixture.Hir.Problems.Any(p => p.Contains("WriteInstanceFieldData not translated")),
            name + " keeps the unresolved helper diagnostic");
        Check(fixture.Function.Dump() == original, name + " keeps the native call and arguments intact");
        cases.Add(name);
    }

    private static void CheckClr(Fixture fixture, string name)
    {
        if (!fixture.Tail) fixture.Output.Statements.Add(new HReturn(null));
        var emitter = new AssemblyEmitter(fixture.Model); emitter.Build();
        emitter[fixture.Owner].BaseType = emitter[fixture.Owner].Module.ImportReference(typeof(object));
        Check(new BodyEmitter(emitter, fixture.Model).Emit(fixture.Write, fixture.Hir) == null,
            name + " actual recovered field store emits");
        Check(new BodyEmitter(emitter, fixture.Model).Emit(fixture.Produce, fixture.ProducerHir()) == null,
            name + " observable value producer emits");
        using var stream = new MemoryStream(); emitter.Assemblies[fixture.Assembly].Write(stream);
        var assembly = System.Reflection.Assembly.Load(stream.ToArray());
        string typeName = "Fixture.Box" + (fixture.Generic ? (char)96 + "1" : "");
        Type definition = assembly.GetType(typeName, true)!;
        Type type = fixture.Generic ? definition.MakeGenericType(typeof(string)) : definition;
        MethodInfo write = type.GetMethod("Write")!;
        object target = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(type);
        FieldInfo prefix = type.GetField("Prefix")!, value = type.GetField("Value")!,
            suffix = type.GetField("Suffix")!, counter = type.GetField("Counter")!;
        prefix.SetValue(target, 0x1122334455667788L); suffix.SetValue(target, -197);
        foreach (long bits in new[] { 0L, -1L, (long)int.MinValue, (long)int.MaxValue,
            0x1234567889ABCDEFL, unchecked((long)0xFEDCBA9876543210UL) })
        {
            counter.SetValue(null, 0);
            write.Invoke(null, [target, bits]);
            int expected = fixture.ProducingCall ? unchecked((int)0x89ABCDEF) : unchecked((int)bits);
            Check((int)value.GetValue(target)! == expected, name + " stores precisely the low 32 bits");
            Check((long)prefix.GetValue(target)! == 0x1122334455667788L &&
                (int)suffix.GetValue(target)! == -197, name + " preserves neighboring bytes");
            Check((int)counter.GetValue(null)! == (fixture.ProducingCall ? 1 : 0),
                name + " evaluates the value exactly once");
        }
        counter.SetValue(null, 0);
        try { write.Invoke(null, [null, 7L]); Check(false, name + " null target must throw"); }
        catch (TargetInvocationException exception)
        {
            Check(exception.InnerException is NullReferenceException, name + " keeps the field-store null exception");
        }
        Check((int)counter.GetValue(null)! == (fixture.ProducingCall ? 1 : 0),
            name + " computes the value before the null field store");
        cases.Add(name + "_clr");
    }


    private const string AggregateGroup = "runtime-field-aggregate-values";
    private const string AggregateScope = "Complete ARM64 sixteen-byte value-writer body and exact unchanged own-ABI IntegerPair argument; full byte coverage, generic independence and original barrier boundary. Definitions only until this group is explicitly executed; no native batch acceptance.";
    private const int PairWriterAddress = 0x1800, PairAssertAddress = 0x1900,
        PairPointerAddress = 0x1940, PairBarrierAddress = 0x1980;
    private const int PairHeader = 0x200, PairCie = 0x300, PairWriterFde = 0x320,
        PairAssertFde = 0x340, PairNames = 0x2800, PairSections = 0x3000, PairFileSize = 0x3400;

    private static void Pair16(byte[] bytes, int at, ushort value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at, 2), value);
    private static void Pair32(byte[] bytes, int at, uint value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), value);
    private static void Pair64(byte[] bytes, int at, ulong value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at, 8), value);
    private static uint PairMove(int to, int from) => 0xAA0003E0U | (uint)from << 16 | (uint)to;
    private static uint PairStore(int low, int high, int basis, int offset = 0) =>
        0xA9000000U | ((uint)(offset / 8) & 127) << 15 | (uint)high << 10 | (uint)basis << 5 | (uint)low;
    private static uint PairLoad(int low, int high, int basis, int offset = 0) =>
        0xA9400000U | ((uint)(offset / 8) & 127) << 15 | (uint)high << 10 | (uint)basis << 5 | (uint)low;
    private static uint PairBranch(int from, int to, bool link = true) =>
        (link ? 0x94000000U : 0x14000000U) | ((uint)((to - from) / 4) & 0x03FFFFFF);
    private static uint PairFieldType(int to, int field, int offset = 8) =>
        0xF9400000U | (uint)(offset / 8) << 10 | (uint)field << 5 | (uint)to;

    // A synthetic body built from operand encodings, with independently relocated calls and alternative
    // callee-saved registers. No production address, body hash or accepted-proof cache is embedded.
    private static byte[] PairElf(Action<byte[]>? mutate = null, bool alternateRegisters = false)
    {
        byte[] bytes = new byte[PairFileSize];
        bytes[0] = 0x7F; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        Pair16(bytes, 16, 3); Pair16(bytes, 18, 183); Pair32(bytes, 20, 1);
        Pair64(bytes, 32, 0x40); Pair64(bytes, 40, PairSections);
        Pair16(bytes, 52, 64); Pair16(bytes, 54, 56); Pair16(bytes, 56, 1);
        Pair16(bytes, 58, 64); Pair16(bytes, 60, 5); Pair16(bytes, 62, 4);
        Pair32(bytes, 0x40, 1); Pair32(bytes, 0x44, 5);
        Pair64(bytes, 0x48, 0); Pair64(bytes, 0x50, 0); Pair64(bytes, 0x58, 0);
        Pair64(bytes, 0x60, PairFileSize); Pair64(bytes, 0x68, PairFileSize); Pair64(bytes, 0x70, 0x1000);
        var names = new List<byte> { 0 };
        uint Name(string value)
        {
            uint at = (uint)names.Count;
            names.AddRange(System.Text.Encoding.ASCII.GetBytes(value)); names.Add(0); return at;
        }
        uint textName = Name(".text"), headerName = Name(".eh_frame_hdr"),
            frameName = Name(".eh_frame"), namesName = Name(".shstrtab");
        void Section(int index, uint name, uint kind, ulong flags, ulong address, ulong offset, ulong size)
        {
            int at = PairSections + index * 64;
            Pair32(bytes, at, name); Pair32(bytes, at + 4, kind); Pair64(bytes, at + 8, flags);
            Pair64(bytes, at + 16, address); Pair64(bytes, at + 24, offset); Pair64(bytes, at + 32, size);
            Pair64(bytes, at + 48, 8);
        }
        Section(1, textName, 1, 6, 0x1000, 0x1000, 0x1100);
        Section(2, headerName, 1, 2, PairHeader, PairHeader, 28);
        Section(3, frameName, 1, 2, PairCie, PairCie, 0x100);
        Section(4, namesName, 3, 0, 0, PairNames, (ulong)names.Count);
        names.CopyTo(bytes, PairNames);

        bytes[PairHeader] = 1; bytes[PairHeader + 1] = 0x1B;
        bytes[PairHeader + 2] = 3; bytes[PairHeader + 3] = 0x3B;
        Pair32(bytes, PairHeader + 4, PairCie - PairHeader - 4); Pair32(bytes, PairHeader + 8, 2);
        Pair32(bytes, PairHeader + 12, PairWriterAddress - PairHeader);
        Pair32(bytes, PairHeader + 16, PairWriterFde - PairHeader);
        Pair32(bytes, PairHeader + 20, PairAssertAddress - PairHeader);
        Pair32(bytes, PairHeader + 24, PairAssertFde - PairHeader);
        Pair32(bytes, PairCie, 16); Pair32(bytes, PairCie + 4, 0);
        byte[] cie = [1, (byte)'z', (byte)'R', 0, 1, 0x78, 30, 1, 0x1B, 0x0C, 31, 0];
        cie.CopyTo(bytes, PairCie + 8);
        void Fde(int at, int start, int length)
        {
            Pair32(bytes, at, 16); Pair32(bytes, at + 4, (uint)(at + 4 - PairCie));
            Pair32(bytes, at + 8, (uint)(start - at - 8)); Pair32(bytes, at + 12, (uint)length);
            bytes[at + 16] = 0;
        }
        Fde(PairWriterFde, PairWriterAddress, 84); Fde(PairAssertFde, PairAssertAddress, 4);
        int field = alternateRegisters ? 23 : 21, instance = alternateRegisters ? 24 : 22;
        const int low = 20, high = 19;
        uint[] body =
        [
            0xF8000C00U | (unchecked((uint)-48) & 511) << 12 | 31U << 5 | 30U,
            PairStore(instance, field, 31, 16), PairStore(low, high, 31, 32),
            PairMove(field, 1), PairMove(instance, 0), PairMove(0, 1),
            0x52800000U | 16U << 5 | 1U, PairMove(high, 3), PairMove(low, 2),
            PairBranch(PairWriterAddress + 9 * 4, PairAssertAddress),
            PairMove(0, instance), PairMove(1, field),
            PairBranch(PairWriterAddress + 12 * 4, PairPointerAddress),
            PairStore(low, high, 0), PairMove(1, 0), PairMove(2, 31),
            PairFieldType(0, field), PairLoad(low, high, 31, 32), PairLoad(instance, field, 31, 16),
            0xF8400400U | 48U << 12 | 31U << 5 | 30U,
            PairBranch(PairWriterAddress + 20 * 4, PairBarrierAddress, false)
        ];
        for (int i = 0; i < body.Length; i++) Pair32(bytes, PairWriterAddress + i * 4, body[i]);
        Pair32(bytes, PairAssertAddress, 0xD65F03C0U);
        // These two entries are independent helper-catalog anchors in the fixture. Their native
        // internals are not the subject of the new body proof; no result of that proof is injected.
        Pair32(bytes, PairPointerAddress, 0xD65F03C0U);
        Pair32(bytes, PairBarrierAddress, 0xD65F03C0U);
        mutate?.Invoke(bytes);
        return bytes;
    }

    private sealed class AggregateFixture
    {
        public readonly ElfImage Image;
        public readonly Il2CppModel Model;
        public readonly AssemblyModel Assembly;
        public readonly TypeDef Host, Payload, Owner, Mode;
        public readonly TypeSig PayloadType, OwnerType, I4, I8;
        public readonly FieldDef Field;
        public readonly MethodDef Write;
        public readonly ProgramAnalysis Analysis;
        public readonly Function Function = new() { Address = 0x1000, End = 0x1100, Regs = RegisterModel.Arm64 };
        public readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x1100 };
        public readonly HBlock Output = new() { Id = 0 };
        public readonly HirBuilder Builder;
        public readonly HMethod Hir;
        public readonly Node Object, Descriptor, Low, High, Call;
        public readonly HArg Argument;
        public readonly bool Generic, Tail, SourceFirst, ValueOwner;
        public HelperInfo Helper;
        public bool StaleUses;
        public CallInfo Info => (CallInfo)Call.Aux!;
        public MethodAbi Abi => (MethodAbi)Get(Builder, "_abi");
        public IDictionary Meanings => (IDictionary)Get(Builder, "_sem");

        public AggregateFixture(string shape = "integer", bool generic = false, bool tail = false,
            bool sourceFirst = false, bool valueOwner = false, Action<byte[]>? native = null,
            bool alternateRegisters = false)
        {
            Generic = generic; Tail = tail; SourceFirst = sourceFirst; ValueOwner = valueOwner;
            Image = new ElfImage(PairElf(native, alternateRegisters), "runtime-field-pair-fixture.so");
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            Assembly = new AssemblyModel { Name = "RuntimeFieldPairs" + Guid.NewGuid().ToString("N") };
            Assembly.ImageName = Assembly.Name + ".dll";
            TypeDef Type(int index, string name, bool value) => new()
            {
                Index = index, Token = 0x02000001U + (uint)index, Assembly = Assembly, Namespace = "Fixture",
                Name = name, IsValueType = value,
                Flags = 1 | TypeDef.Sealed | (value ? TypeDef.SequentialLayout : 0)
            };
            Host = Type(0, "PairHost", false);
            Payload = Type(1, generic ? "Payload" + (char)96 + "1" : "Payload", true);
            Mode = Type(2, "Mode", true); Mode.IsEnum = true; Mode.Flags = 1 | TypeDef.Sealed;
            Owner = Type(3, generic ? "PairOwner" + (char)96 + "1" : "PairOwner", valueOwner);
            foreach (TypeDef type in new[] { Host, Payload, Mode, Owner })
            {
                type.Sig = Model.Sigs.TypeDef(type); Assembly.Types.Add(type);
            }
            I4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4); I8 = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            Mode.EnumUnderlyingType = I4;
            int fieldIndex = 0;
            FieldDef FieldOf(TypeDef owner, string name, TypeSig type, int offset, ushort attrs = 6) =>
                new() { Index = fieldIndex, Token = 0x04000001U + (uint)fieldIndex++, DeclaringType = owner,
                    Name = name, Type = type, Offset = offset, Attrs = attrs };
            Mode.Fields = [FieldOf(Mode, "value__", I4, 16, 0x606)];
            Write = new MethodDef { Index = 0, Token = 0x06000001, Name = "Write", DeclaringType = Host,
                Address = Function.Address, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
                ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
            TypeSig[] methodArguments = [];
            TypeSig inline = I8;
            if (generic)
            {
                var p = new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = Payload, Flags = 0x18 };
                var o = new GenericParam { Index = 1, Name = "T", Position = 0, OwnerType = Owner, Flags = 0x18 };
                var m = new GenericParam { Index = 2, Name = "T", Position = 0, OwnerMethod = Write,
                    IsMethodParameter = true, Flags = 0x18 };
                Payload.GenericParameters = [p]; Owner.GenericParameters = [o]; Write.GenericParameters = [m];
                TypeSig own = Model.Sigs.GenericParam(m);
                PayloadType = Model.Sigs.GenericInst(Payload, [own]);
                OwnerType = Model.Sigs.GenericInst(Owner, [own]); methodArguments = [own];
                inline = Model.Sigs.GenericParam(p);
            }
            else { PayloadType = Payload.Sig; OwnerType = Owner.Sig; }
            TypeSig first = shape switch
            {
                "pointer-enum" => Model.Sigs.Pointer(Model.Sigs.Primitive(Il2CppTypeEnum.Void)),
                "reference" => Model.Sigs.Primitive(Il2CppTypeEnum.Object),
                "byref" => Model.Sigs.ByRef(I4),
                "inline-t" => inline,
                _ => I8
            };
            int Off(int offset) => generic ? 0 : 16 + offset;
            Payload.Fields = shape switch
            {
                "padding" => [FieldOf(Payload, "Head", first, Off(0)), FieldOf(Payload, "Middle", I4, Off(8))],
                "gap" => [FieldOf(Payload, "Head", first, Off(0)), FieldOf(Payload, "Tail", I4, Off(12))],
                "small" => [FieldOf(Payload, "Head", first, Off(0))],
                "large" => [FieldOf(Payload, "Head", first, Off(0)), FieldOf(Payload, "Middle", I8, Off(8)),
                    FieldOf(Payload, "Tail", I8, Off(16))],
                "bool" => [FieldOf(Payload, "Head", first, Off(0)),
                    FieldOf(Payload, "Flag", Model.Sigs.Primitive(Il2CppTypeEnum.Boolean), Off(8)),
                    FieldOf(Payload, "PadByte", Model.Sigs.Primitive(Il2CppTypeEnum.U1), Off(9)),
                    FieldOf(Payload, "PadShort", Model.Sigs.Primitive(Il2CppTypeEnum.U2), Off(10)),
                    FieldOf(Payload, "Tail", I4, Off(12))],
                _ => [FieldOf(Payload, "Head", first, Off(0)),
                    FieldOf(Payload, "Middle", shape == "float" ? Model.Sigs.Primitive(Il2CppTypeEnum.R4) : I4,
                        shape == "overlap" ? 20 : Off(8)),
                    FieldOf(Payload, "Tail", shape == "pointer-enum" ? Mode.Sig :
                        shape == "float" ? Model.Sigs.Primitive(Il2CppTypeEnum.R4) : I4, Off(12))]
            };
            if (shape == "overlap") Payload.Flags = (Payload.Flags & ~TypeDef.LayoutMask) | TypeDef.ExplicitLayout;
            if (shape == "unknown-offset") Payload.Fields[0].Offset = -1;
            TypeSig stored = generic ? Model.Sigs.GenericInst(Payload, [Model.Sigs.GenericParam(Owner.GenericParameters[0])])
                : PayloadType;
            Field = FieldOf(Owner, "Value", stored, generic ? 0 : valueOwner ? 16 : 24);
            if (valueOwner)
            {
                // The generic receiver includes inline T and has unknown total size. Only its payload
                // field must have runtime-independent storage, just as the original source boundary.
                TypeSig remainder = generic ? Model.Sigs.GenericParam(Owner.GenericParameters[0]) : I4;
                Owner.Fields = [Field, FieldOf(Owner, "Rest", remainder, generic ? 0 : 32)];
            }
            else Owner.Fields = [FieldOf(Owner, "Prefix", I8, 16), Field, FieldOf(Owner, "Suffix", I8, 40)];
            TypeSig receiver = valueOwner ? Model.Sigs.ByRef(OwnerType) : OwnerType;
            Write.Parameters = sourceFirst
                ? [new ParamDef { Index = 0, Position = 0, Name = "source", Type = PayloadType },
                    new ParamDef { Index = 1, Position = 1, Name = "target", Type = receiver }]
                : [new ParamDef { Index = 0, Position = 0, Name = "target", Type = receiver },
                    new ParamDef { Index = 1, Position = 1, Name = "source", Type = PayloadType }];
            Host.Methods = [Write]; Model.Assemblies = [Assembly];
            Model.Types = [Host, Payload, Mode, Owner];
            Model.Fields = Model.Types.SelectMany(t => t.Fields).OrderBy(f => f.Index).ToArray();
            Model.Methods = [Write];
            Helper = new(HelperKind.WriteInstanceFieldData, 4, false, false, "fixture-integer-pair-value-writer");
            var helpers = new Rewind.Analysis.Runtime.RuntimeHelpers();
            helpers.Add(PairWriterAddress, Helper);
            helpers.Add(PairPointerAddress, new(HelperKind.GetInstanceFieldDataPointer, 2, false, true, "fixture-field-address"));
            helpers.Add(PairBarrierAddress, new(HelperKind.WriteBarrierForType, 3, false, false, "fixture-typed-barrier"));
            Analysis = new ProgramAnalysis(Model, helpers);
            MethodAbi abi = Analysis.Abi.For(Write, [], methodArguments);
            Function.Blocks.Add(Block);
            for (int r = 0; r < 8; r++) Parameter(r);
            AbiParam sourceParameter = abi.Params.Single(p => p.Role == ParamRole.Argument &&
                p.ArgumentIndex == (sourceFirst ? 0 : 1));
            AbiParam objectParameter = abi.Params.Single(p => p.Role == ParamRole.Argument &&
                p.ArgumentIndex == (sourceFirst ? 1 : 0));
            Low = Function.Params[sourceParameter.Position]; High = Function.Params[sourceParameter.Position + 1];
            Object = Function.Params[objectParameter.Position]; Descriptor = Constant(0x1B00);
            Call = Add(tail ? Op.TailCall : Op.Call, VT.None, Object, Descriptor, Low, High); Call.Addr = 0x1040;
            Call.Aux = new CallInfo { Target = PairWriterAddress,
                Slots = Enumerable.Range(0, 4).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
            if (!tail) Add(Op.Return, VT.None);
            Builder = new HirBuilder(Analysis, new LiftedMethod { Function = Function, Method = Write,
                Abi = abi, ClassArguments = [], MethodArguments = methodArguments, Normalization = new NormalizeResult() });
            Hir = (HMethod)Get(Builder, "_h"); Hir.Blocks.Add(Output);
            ((Dictionary<Block, HBlock>)Get(Builder, "_hblock"))[Block] = Output;
            Set(Builder, "_cur", Output); Set(Builder, "_block", Block); Set(Builder, "_node", Call);
            // Actual own-ABI binding creates SParts, never a synthesized successful pair verdict.
            WithOwnTemplate(() => Invoke(Builder, "BindParameters"));
            Meanings[Descriptor] = Meaning("SFieldInfo", Field, OwnerType);
            Argument = SourceArgument() ?? new HArg(sourceFirst ? 0 : 1) { Type = PayloadType };
        }

        private void WithOwnTemplate(Action action)
        {
            // These direct internal entry points bypass MethodPipeline.RecoverAt. Carry the actual
            // lifted method's own parameters through the same nameability scope, and restore the
            // caller's context even if the fixture fails. This fixture's value-constrained T has no
            // proved reference-sharing layout: inline T must remain unknown, not pointer-sized.
            var lifted = (LiftedMethod)Get(Builder, "_l");
            HashSet<GenericParam> own = lifted.ClassArguments.Concat(lifted.MethodArguments)
                .OfType<GenericParamSig>().Select(p => p.Parameter).ToHashSet();
            FieldInfo ownField = typeof(HirBuilder).GetField("OwnParameters", BindingFlags.Static | BindingFlags.NonPublic)!;
            FieldInfo valuesField = typeof(HirBuilder).GetField("RuntimeValueParameters", BindingFlags.Static | BindingFlags.NonPublic)!;
            object? previousOwn = ownField.GetValue(null), previousValues = valuesField.GetValue(null);
            HashSet<GenericParam>? previousReferences = Analysis.Layouts.ReferenceParameters;
            try
            {
                ownField.SetValue(null, own.Count == 0 ? null : own);
                valuesField.SetValue(null, own.Count == 0 ? null : own);
                Analysis.Layouts.ReferenceParameters = own.Count == 0 ? null : [];
                action();
            }
            finally
            {
                ownField.SetValue(null, previousOwn);
                valuesField.SetValue(null, previousValues);
                Analysis.Layouts.ReferenceParameters = previousReferences;
            }
        }

        private HArg? SourceArgument()
        {
            object? meaning = Meanings[Low];
            if (meaning?.GetType().Name != "SParts") return null;
            var parts = (IList)Get(meaning, "Parts");
            if (parts.Count == 0) return null;
            HExpr root = (HExpr)parts[0]!.GetType().GetProperty("Value")!.GetValue(parts[0])!;
            while (root is HField { Object: { } next }) root = next;
            return root as HArg;
        }
        public void RewriteParts(Node word, Func<HExpr, HExpr> replace)
        {
            var parts = (IList)Get(Meanings[word]!, "Parts");
            for (int i = 0; i < parts.Count; i++)
            {
                object part = parts[i]!; Type type = part.GetType();
                int offset = (int)type.GetProperty("Offset")!.GetValue(part)!;
                int size = (int)type.GetProperty("Size")!.GetValue(part)!;
                HExpr value = (HExpr)type.GetProperty("Value")!.GetValue(part)!;
                parts[i] = Activator.CreateInstance(type, Instance, null, [offset, size, replace(value)], null)!;
            }
        }
        public Node Parameter(int register)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = register;
            Function.Params[register] = node; return node;
        }
        public Node Constant(long value)
        {
            Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node;
        }
        public Node Add(Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, Block, inputs);
            node.Addr = 0x1010 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(node); return node;
        }
        public void Before(Node node) { Block.Nodes.Remove(node); Block.Nodes.Insert(Block.Nodes.IndexOf(Call), node); }
        public void ChangeHelper(HelperInfo helper) { Helper = helper; Analysis.Helpers.Add(PairWriterAddress, helper); }
        public void Emit()
        {
            Set(Builder, "_cfg", new Cfg(Function));
            var uses = (Dictionary<Node, List<Node>>)Get(Builder, "_uses"); uses.Clear();
            foreach (var (node, readers) in DeadCode.Uses(Function)) uses[node] = readers;
            if (StaleUses) { uses[Low] = [Call]; uses[High] = [Call]; }
            var positions = (Dictionary<Node, int>)Get(Builder, "_position"); positions.Clear();
            foreach (Block block in Function.Blocks)
                for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
            WithOwnTemplate(() => Invoke(Builder, "EmitHelperCall", Call, Helper, Call.Op == Op.TailCall));
        }
        public HAssign[] Writes() => Output.Statements.OfType<HAssign>()
            .Where(a => a.Target is HField field && ReferenceEquals(field.Field, Field)).ToArray();
    }

    private static AggregateFixture AcceptAggregate(string name, AggregateFixture fixture)
    {
        string original = fixture.Function.Dump();
        fixture.Emit();
        HAssign[] writes = fixture.Writes();
        Check(writes.Length == 1 && ReferenceEquals(writes[0].Value, fixture.Argument) &&
            writes[0].Value.Type?.Key == fixture.PayloadType.Key,
            name + " consumes the independently bound whole argument exactly once");
        Check(fixture.Hir.Problems.Count == 0, name + " contains no unexplained helper");
        Check(fixture.Function.Dump() == original, name + " leaves native inputs and nodes unchanged");
        Check(!fixture.Tail || fixture.Output.Statements.Last() is HReturn { Value: null },
            name + " retains the proven terminal void return");
        cases.Add(name); return fixture;
    }

    private static void RejectAggregate(string name, Action<AggregateFixture>? change = null,
        string shape = "integer", bool generic = false, bool tail = false)
    {
        var fixture = new AggregateFixture(shape, generic, tail); change?.Invoke(fixture);
        string original = fixture.Function.Dump();
        fixture.Emit();
        Check(fixture.Writes().Length == 0, name + " cannot become a whole typed store");
        Check(fixture.Hir.Problems.Any(p => p.Contains("WriteInstanceFieldData not translated")),
            name + " retains its unresolved value-writer diagnostic");
        Check(fixture.Function.Dump() == original, name + " preserves the native call and physical inputs");
        cases.Add(name);
    }

    private static void NativePairRejected(string name, Action<byte[]>? bytes = null,
        Action<AggregateFixture>? change = null)
    {
        var fixture = new AggregateFixture(native: bytes); change?.Invoke(fixture);
        Check(!Arm64RuntimeFieldValueWrites.IsIntegerPairWrite(fixture.Analysis, PairWriterAddress, fixture.Helper),
            name + " has no complete native integer-pair proof");
        cases.Add("native_" + name);
    }

    private static void CheckAggregateClr(AggregateFixture fixture, string name)
    {
        Check(!fixture.Generic && !fixture.ValueOwner, name + " uses the concrete CLR fixture only");
        if (!fixture.Tail) fixture.Output.Statements.Add(new HReturn(null));
        var emitter = new AssemblyEmitter(fixture.Model); emitter.Build();
        emitter[fixture.Host].BaseType = emitter[fixture.Host].Module.ImportReference(typeof(object));
        emitter[fixture.Owner].BaseType = emitter[fixture.Owner].Module.ImportReference(typeof(object));
        emitter[fixture.Payload].BaseType = emitter[fixture.Payload].Module.ImportReference(typeof(ValueType));
        emitter[fixture.Mode].BaseType = emitter[fixture.Mode].Module.ImportReference(typeof(Enum));
        Check(new BodyEmitter(emitter, fixture.Model).Emit(fixture.Write, fixture.Hir) == null,
            name + " emits through the actual BodyEmitter");
        using var stream = new MemoryStream(); emitter.Assemblies[fixture.Assembly].Write(stream);
        var assembly = System.Reflection.Assembly.Load(stream.ToArray());
        Type host = assembly.GetType("Fixture.PairHost", true)!, owner = assembly.GetType("Fixture.PairOwner", true)!,
            payload = assembly.GetType("Fixture.Payload", true)!;
        object target = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(owner);
        MethodInfo write = host.GetMethod("Write")!;
        FieldInfo prefix = owner.GetField("Prefix")!, suffix = owner.GetField("Suffix")!, destination = owner.GetField("Value")!;
        FieldInfo head = payload.GetField("Head")!, middle = payload.GetField("Middle")!, tail = payload.GetField("Tail")!;
        prefix.SetValue(target, 0x123456789ABCDEF0L); suffix.SetValue(target, -971L);
        foreach (long a in new[] { 0L, -1L, long.MinValue, long.MaxValue, 0x1020304050607080L })
        {
            object source = Activator.CreateInstance(payload)!;
            int b = unchecked((int)(a ^ 0x89ABCDEF)), c = ~b;
            head.SetValue(source, a); middle.SetValue(source, b); tail.SetValue(source, c);
            write.Invoke(null, fixture.SourceFirst ? [source, target] : [target, source]);
            object stored = destination.GetValue(target)!;
            Check((long)head.GetValue(stored)! == a && (int)middle.GetValue(stored)! == b &&
                (int)tail.GetValue(stored)! == c, name + " preserves all sixteen payload bytes");
            Check((long)prefix.GetValue(target)! == 0x123456789ABCDEF0L &&
                (long)suffix.GetValue(target)! == -971L, name + " preserves both neighboring fields");
            Check((long)head.GetValue(source)! == a && (int)middle.GetValue(source)! == b &&
                (int)tail.GetValue(source)! == c, name + " leaves the by-value source unchanged");
        }
        object nullSource = Activator.CreateInstance(payload)!;
        try
        {
            write.Invoke(null, fixture.SourceFirst ? [nullSource, null] : [null, nullSource]);
            Check(false, name + " null field receiver must throw");
        }
        catch (TargetInvocationException exception)
        {
            Check(exception.InnerException is NullReferenceException, name + " retains field-store null behavior");
        }
        cases.Add(name + "_clr");
    }

    private sealed class UnknownPairExpression : HExpr { }
    private sealed class UnknownPairStatement : HStmt { }

    private static void RunAggregateCases()
    {
        var native = new AggregateFixture();
        Check(Arm64RuntimeFieldValueWrites.IsIntegerPairWrite(native.Analysis, PairWriterAddress, native.Helper),
            "synthetic complete FDE and all native effects are recognized");
        cases.Add("native_complete_body");
        var renamed = new AggregateFixture(alternateRegisters: true);
        Check(Arm64RuntimeFieldValueWrites.IsIntegerPairWrite(renamed.Analysis, PairWriterAddress, renamed.Helper),
            "different callee-saved register allocation follows dataflow");
        cases.Add("native_renamed_registers");

        CheckAggregateClr(AcceptAggregate("pair_argument_after_receiver", native), "pair_argument_after_receiver");
        CheckAggregateClr(AcceptAggregate("pair_argument_first", new(sourceFirst: true)), "pair_argument_first");
        CheckAggregateClr(AcceptAggregate("pair_void_tail", new(tail: true)), "pair_void_tail");
        AcceptAggregate("pair_pointer_enum", new("pointer-enum"));
        AcceptAggregate("pair_own_t_fixed_layout", new("pointer-enum", generic: true));
        AcceptAggregate("pair_own_t_unknown_receiver_extent", new("pointer-enum", generic: true, sourceFirst: true, valueOwner: true));
        var permuted = new AggregateFixture();
        permuted.Call.In = [permuted.High, permuted.Object, permuted.Low, permuted.Descriptor];
        permuted.Info.Slots = [new(ArgSlotKind.IntReg, 3), new(ArgSlotKind.IntReg, 0),
            new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 1)];
        AcceptAggregate("pair_exact_physical_slot_permutation", permuted);
        var unrelated = new AggregateFixture();
        HVar local = unrelated.Hir.NewLocal(unrelated.I4, "unrelated");
        unrelated.Output.Statements.Add(new HAssign(new HLocal(local) { Type = unrelated.I4 }, new HConst(19, unrelated.I4)));
        AcceptAggregate("pair_unrelated_prior_assignment", unrelated);

        foreach (string shape in new[] { "padding", "gap", "overlap", "small", "large", "bool", "float",
                     "reference", "byref", "unknown-offset" })
            RejectAggregate("layout_" + shape, shape: shape);
        RejectAggregate("layout_inline_owned_t", shape: "inline-t", generic: true);
        RejectAggregate("different_destination_identity", f =>
        {
            var different = new TypeDef { Index = 9, Token = 0x0200000A, Assembly = f.Assembly,
                Namespace = "Fixture", Name = "OtherPayload", IsValueType = true,
                Flags = 1 | TypeDef.Sealed | TypeDef.SequentialLayout };
            different.Sig = f.Model.Sigs.TypeDef(different);
            different.Fields = f.Payload.Fields.Select(p => new FieldDef { Index = p.Index + 100,
                Token = p.Token + 100, DeclaringType = different, Name = p.Name, Type = p.Type,
                Offset = p.Offset, Attrs = p.Attrs }).ToArray();
            f.Assembly.Types.Add(different); f.Model.Types = [.. f.Model.Types, different];
            f.Field.Type = different.Sig;
        });
        RejectAggregate("scalar_meaning_is_not_a_pair", f => f.Meanings[f.Low] = Meaning("SVal", f.Argument));
        RejectAggregate("leaf_local_is_not_whole_source_ticket", f =>
        {
            HVar local = f.Hir.NewLocal(f.I8, "captured_leaf");
            f.RewriteParts(f.Low, _ => new HLocal(local) { Type = f.I8 });
        });
        RejectAggregate("same_named_distinct_argument_object", f =>
            f.RewriteParts(f.High, value =>
            {
                var field = (HField)value;
                return new HField { Object = new HArg(f.Argument.Index) { Type = f.PayloadType },
                    Field = field.Field, DeclaringType = field.DeclaringType, Type = field.Type };
            }));
        RejectAggregate("materialized_parameter_has_no_whole_ticket", f =>
            ((HashSet<Node>)Get(f.Builder, "_materialize")).Add(f.Low));
        RejectAggregate("captured_parameter_has_no_whole_ticket", f =>
            ((Dictionary<Node, (HExpr Before, HExpr Saved)>)Get(f.Builder, "_capturedValues"))[f.Low] =
                (f.Argument, f.Argument));
        RejectAggregate("held_parameter_problem", f =>
            ((Dictionary<Node, List<string>>)Get(f.Builder, "_heldProblems"))[f.Low] = ["unproved source"]);
        RejectAggregate("foreign_parameter_definition", f => f.Parameter((int)f.Low.Imm));
        RejectAggregate("noncanonical_parameter_aux", f => f.Low.Aux = new object());
        RejectAggregate("noncanonical_parameter_input", f => f.Low.In = [f.Constant(0)]);
        RejectAggregate("noncanonical_parameter_block", f => f.Low.Block = f.Block);
        RejectAggregate("parameter_parked_as_stack_input", f => f.Function.StackParams[-16] = f.Low);
        RejectAggregate("word_order", f => (f.Call.In[2], f.Call.In[3]) = (f.Call.In[3], f.Call.In[2]));
        RejectAggregate("wrong_formal_parameter_type", f => f.Write.Parameters[f.Argument.Index].Type = f.I8);
        RejectAggregate("unknown_own_abi", f => f.Abi.Known = false);
        RejectAggregate("indirect_own_parameter", f =>
        {
            int index = f.Abi.Params.FindIndex(p => p.Role == ParamRole.Argument && p.ArgumentIndex == f.Argument.Index);
            f.Abi.Params[index] = f.Abi.Params[index] with { Pass = PassKind.Indirect };
        });
        RejectAggregate("stack_own_parameter", f =>
        {
            int index = f.Abi.Params.FindIndex(p => p.Role == ParamRole.Argument && p.ArgumentIndex == f.Argument.Index);
            f.Abi.Params[index] = f.Abi.Params[index] with { Position = 32 };
        });
        RejectAggregate("duplicated_own_parameter", f => f.Abi.Params.Add(f.Abi.Params.Single(p =>
            p.Role == ParamRole.Argument && p.ArgumentIndex == f.Argument.Index)));
        RejectAggregate("truncated_physical_word", f => f.High.Type = VT.I32);
        RejectAggregate("extra_hidden_argument", f =>
        {
            f.Call.In = [.. f.Call.In, f.Constant(0)];
            f.Info.Slots.Add(new(ArgSlotKind.IntReg, 4));
        });
        RejectAggregate("duplicate_physical_slot", f => f.Info.Slots[3] = f.Info.Slots[2]);
        RejectAggregate("floating_physical_slot", f => f.Info.Slots[3] = new(ArgSlotKind.FloatReg, 0));
        RejectAggregate("checked_receiver_is_not_a_value_slot", f => f.Info.Slots[3] = new(ArgSlotKind.CheckedReceiver, 0));
        RejectAggregate("indirect_call", f => f.Info.Indirect = true);
        RejectAggregate("intrinsic_call", f => f.Info.Intrinsic = "fixture");
        RejectAggregate("native_result_observed", f =>
        {
            Node end = f.Block.Nodes.Last(); f.Block.Nodes.Remove(end);
            Node result = f.Add(Op.Proj, VT.I64, f.Call); result.Imm = CallResult.IntReturn;
            f.Add(Op.Store, VT.None, f.Constant(0x1C00), result); f.Block.Nodes.Add(end);
        });
        RejectAggregate("literal_destination", f => f.Field.Attrs |= FieldDef.Literal);
        RejectAggregate("static_destination", f => f.Field.Attrs |= FieldDef.Static);

        RejectAggregate("earlier_whole_argument_assignment", f => f.Output.Statements.Add(new HAssign(
            new HArg(f.Argument.Index) { Type = f.PayloadType }, new HTypeExpr(HTypeOp.Default, f.PayloadType, null) { Type = f.PayloadType })));
        RejectAggregate("earlier_field_assignment", f => f.Output.Statements.Add(new HAssign(
            new HField { Object = f.Argument, Field = f.Payload.Fields[1], DeclaringType = f.PayloadType, Type = f.I4 },
            new HConst(2, f.I4))));
        RejectAggregate("earlier_address_escape_nested_in_call", f => f.Output.Statements.Add(new HEval(new HCall
        {
            Method = f.Write, DeclaringType = f.Host.Sig, Type = f.Write.ReturnType,
            Arguments = [new HConv(HConvKind.U, new HAddressOf(new HField
            {
                Object = f.Argument, Field = f.Payload.Fields[0], DeclaringType = f.PayloadType, Type = f.I8
            }) { Type = f.Model.Sigs.ByRef(f.I8) }) { Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.U) }]
        })));
        RejectAggregate("earlier_struct_receiver_call", f => f.Output.Statements.Add(new HEval(new HCall
        {
            Method = f.Write, DeclaringType = f.PayloadType, This = f.Argument, Type = f.Write.ReturnType
        })));
        RejectAggregate("earlier_argument_hidden_in_select", f => f.Output.Statements.Add(new HEval(new HSelect(
            new HConst(true, f.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean)), new HConst(null, f.PayloadType), f.Argument)
        { Type = f.PayloadType })));
        RejectAggregate("earlier_argument_hidden_in_opaque", f =>
            f.Output.Statements.Add(new HEval(new HOpaque("unproved", new HAddressOf(f.Argument)))));
        RejectAggregate("unknown_prior_expression", f => f.Output.Statements.Add(new HEval(new UnknownPairExpression())));
        RejectAggregate("unknown_prior_statement", f => f.Output.Statements.Add(new UnknownPairStatement()));
        RejectAggregate("cached_delegate_unvisited_cache", f => f.Output.Statements.Add(new HEval(new HCachedDelegate(
            new HField { Object = f.Argument, Field = f.Payload.Fields[0], Type = f.I8 },
            new HNewObject { Constructor = f.Write, Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.Object) }))));
        RejectAggregate("prior_terminator", f => f.Output.Statements.Add(new HReturn(null)));
        RejectAggregate("earlier_native_park", f => f.Before(f.Add(Op.Store, VT.None, f.Constant(-16), f.Low)));
        RejectAggregate("stale_uses_cannot_hide_native_park", f =>
        {
            f.Before(f.Add(Op.Store, VT.None, f.Constant(-16), f.Low)); f.StaleUses = true;
        });
        RejectAggregate("unexplained_nested_pure_use", f =>
        {
            Node extra = f.Function.NewNode(Op.Add, VT.I64, null, f.Low, f.Constant(8));
            f.Before(f.Add(Op.Store, VT.None, f.Constant(-16), extra)); f.StaleUses = true;
        });
        RejectAggregate("earlier_native_call_consumer", f =>
        {
            Node call = f.Add(Op.Call, VT.None, f.Low); call.Aux = new CallInfo
                { Target = PairAssertAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
            f.Before(call);
        });
        RejectAggregate("entry_backedge", f => { f.Block.Preds.Add(f.Block); f.Block.Succs.Add(f.Block); });
        RejectAggregate("protected_entry", f => { f.Block.Scope = 0; f.Function.TryRegions.Add(new() { Index = 0 }); });
        RejectAggregate("nonentry_block", f =>
            f.Function.Blocks.Insert(0, new Block { Id = 10, Start = 0x1000, End = 0x1004 }));
        RejectAggregate("wrong_current_native_node", f => Set(f.Builder, "_node", f.Low));
        RejectAggregate("wrong_output_block", f =>
            ((Dictionary<Block, HBlock>)Get(f.Builder, "_hblock"))[f.Block] = new HBlock { Id = 100 });
        RejectAggregate("tail_nonvoid_caller", f => { f.Abi.Return = ReturnKind.Integer; f.Abi.ReturnType = f.I8; }, tail: true);
        RejectAggregate("tail_successor", f => f.Block.Succs.Add(new Block { Id = 8 }), tail: true);
        RejectAggregate("tail_not_terminal", f => f.Add(Op.Return, VT.None), tail: true);

        NativePairRejected("missing_writer_fde", b => Pair32(b, PairHeader + 12, PairWriterAddress + 4 - PairHeader));
        NativePairRejected("missing_assertion_fde", b => Pair32(b, PairHeader + 8, 1));
        NativePairRejected("lsda_or_unknown_augmentation", b => b[PairCie + 10] = (byte)'L');
        NativePairRejected("non_arm64_image", b => Pair16(b, 18, 62));
        NativePairRejected("extra_body_bytes", b => Pair32(b, PairWriterFde + 12, 88));
        NativePairRejected("truncated_body", b => Pair32(b, PairWriterFde + 12, 80));
        NativePairRejected("assertion_not_complete_ret", b => Pair32(b, PairAssertAddress, 0x52800000U));
        NativePairRejected("assertion_hidden_trailing_effect", b => Pair32(b, PairAssertFde + 12, 8));
        NativePairRejected("wrong_asserted_size", b => Pair32(b, PairWriterAddress + 6 * 4, 0x52800000U | 8U << 5 | 1));
        NativePairRejected("unknown_extra_instruction", b => Pair32(b, PairWriterAddress + 15 * 4, 0xD503201FU));
        NativePairRejected("low_word_from_unbound_input", b => Pair32(b, PairWriterAddress + 8 * 4, PairMove(20, 4)));
        NativePairRejected("hidden_buffer_input", b => Pair32(b, PairWriterAddress + 8 * 4, PairMove(20, 8)));
        NativePairRejected("payload_read_from_pointer", b => Pair32(b, PairWriterAddress + 8 * 4, PairFieldType(20, 2, 0)));
        NativePairRejected("reversed_payload_words", b => Pair32(b, PairWriterAddress + 13 * 4, PairStore(19, 20, 0)));
        NativePairRejected("single_word_store", b => Pair32(b, PairWriterAddress + 13 * 4, 0xF9000014U));
        NativePairRejected("offset_payload_store", b => Pair32(b, PairWriterAddress + 13 * 4, PairStore(20, 19, 0, 8)));
        NativePairRejected("floating_payload_store", b => Pair32(b, PairWriterAddress + 13 * 4, 0xAD000400U));
        NativePairRejected("duplicate_payload_store", b => Pair32(b, PairWriterAddress + 14 * 4, PairStore(20, 19, 0)));
        NativePairRejected("field_type_from_wrong_offset", b => Pair32(b, PairWriterAddress + 16 * 4, PairFieldType(0, 21, 16)));
        NativePairRejected("field_type_read_before_store", b =>
        {
            Pair32(b, PairWriterAddress + 13 * 4, PairFieldType(0, 21));
            Pair32(b, PairWriterAddress + 16 * 4, PairStore(20, 19, 0));
        });
        NativePairRejected("extra_external_read", b => Pair32(b, PairWriterAddress + 17 * 4, PairFieldType(4, 21)));
        NativePairRejected("wrong_barrier_address", b =>
            Pair32(b, PairWriterAddress + 20 * 4, PairBranch(PairWriterAddress + 20 * 4, PairPointerAddress, false)));
        NativePairRejected("missing_barrier", b => Pair32(b, PairWriterAddress + 20 * 4, 0xD65F03C0U));
        NativePairRejected("wrong_barrier_null_argument", b => Pair32(b, PairWriterAddress + 15 * 4, PairMove(2, 20)));
        NativePairRejected("unrestored_callee_saved", b => Pair32(b, PairWriterAddress + 17 * 4, PairLoad(19, 20, 31, 32)));
        NativePairRejected("unbalanced_stack", b => Pair32(b, PairWriterAddress + 19 * 4,
            0xF8400400U | 32U << 12 | 31U << 5 | 30U));
        NativePairRejected("out_of_frame_spill", b => Pair32(b, PairWriterAddress + 1 * 4, PairStore(22, 21, 31, 48)));
        NativePairRejected("wrong_pointer_helper_identity", change: f =>
            f.Analysis.Helpers.Add(PairPointerAddress, new(HelperKind.GetStaticFieldDataPointer, 2, false, true, "wrong")));
        NativePairRejected("wrong_pointer_helper_abi", change: f =>
            f.Analysis.Helpers.Add(PairPointerAddress, new(HelperKind.GetInstanceFieldDataPointer, 3, false, true, "wrong")));
        NativePairRejected("wrong_barrier_helper_abi", change: f =>
            f.Analysis.Helpers.Add(PairBarrierAddress, new(HelperKind.WriteBarrierForType, 3, false, true, "wrong")));
        NativePairRejected("barrier_has_fp_input", change: f =>
            f.Analysis.Helpers.Add(PairBarrierAddress, new(HelperKind.WriteBarrierForType, 3, false, false, "wrong") { FloatArgs = 1 }));
        NativePairRejected("writer_has_fp_input", change: f => f.ChangeHelper(f.Helper with { FloatArgs = 1 }));
        NativePairRejected("writer_has_hidden_result", change: f => f.ChangeHelper(f.Helper with { BufferFirst = true }));
        NativePairRejected("writer_returns_value", change: f => f.ChangeHelper(f.Helper with { ReturnsValue = true }));
        NativePairRejected("writer_wrong_gp_count", change: f => f.ChangeHelper(f.Helper with { IntArgs = 3 }));
        NativePairRejected("writer_kind_is_not_enough", change: f =>
            f.Analysis.Helpers.Add(PairWriterAddress, f.Helper with { Name = "different-registered-helper" }));
    }

    private static void RunCases()
    {
        CheckClr(Accept("three_true_integer_arguments", new Fixture(3)), "three_true_integer_arguments");
        CheckClr(Accept("fourth_conservative_capture", new Fixture()), "fourth_conservative_capture");
        CheckClr(Accept("void_tail_int_value", new Fixture(tail: true)), "void_tail_int_value");
        CheckClr(Accept("generic_owner_fixed_int_field", new Fixture(generic: true)), "generic_owner_fixed_int_field");
        CheckClr(Accept("value_effect_before_field_store", new Fixture(producingCall: true)), "value_effect_before_field_store");
        var immediate = new Fixture(); immediate.Call.In[2] = immediate.Constant(0x1234567889ABCDEFL);
        Accept("literal_low_bits_without_type_fabrication", immediate);
        Check(immediate.Writes()[0].Value is HConst { Value: int integer } && integer == unchecked((int)0x89ABCDEF),
            "A constant retains exactly the helper's W2 payload");
        var unused = new Fixture(); unused.Call.In[3] = unused.Parameter(7);
        Accept("unread_fourth_capture_remains_native", unused);

        Reject("unqualified_helper_name", f => f.ChangeHelper(f.Helper with { Name = "il2cpp_codegen_write_instance_field_data" }));
        Reject("incomplete_template_signature", f => f.ChangeHelper(f.Helper with
            { Name = "_Z40il2cpp_codegen_write_instance_field_dataIiEvPvP9FieldInfoT_" }));
        Reject("bool_template", f => f.ChangeHelper(f.Helper with { Name = IntWriter.Replace("IiEv", "IbEv") }));
        Reject("float_template", f => f.ChangeHelper(f.Helper with { Name = IntWriter.Replace("IiEv", "IfEv") }));
        Reject("aggregate_template", f => f.ChangeHelper(f.Helper with { Name = IntWriter.Replace("IiEv", "I4PairEv") }));
        Reject("raw_buffer_does_not_consume_a_scalar", f =>
        {
            f.ChangeHelper(f.Helper with { Name = RawWriter }); f.Call.In[3] = f.Constant(4);
        });
        Reject("incomplete_helper_abi", f => f.ChangeHelper(f.Helper with { IntArgs = 2 }));
        Reject("extra_helper_abi", f => f.ChangeHelper(f.Helper with { IntArgs = 5 }));
        Reject("floating_helper_inputs", f => f.ChangeHelper(f.Helper with { FloatArgs = 1 }));
        Reject("double_helper_contract", f => f.ChangeHelper(f.Helper with { IsDouble = true }));
        Reject("helper_returns_value", f => f.ChangeHelper(f.Helper with { ReturnsValue = true }));
        Reject("helper_return_buffer", f => f.ChangeHelper(f.Helper with { BufferFirst = true }));
        Reject("helper_never_returns", f => f.ChangeHelper(f.Helper with { NoReturn = true }));
        Reject("helper_registry_mismatch", f => f.Analysis.Helpers.Add(0x1800, f.Helper with { Name = RawWriter }));
        Reject("unregistered_direct_target", f => f.Info.Target = 0x1810);
        Reject("indirect_call", f => f.Info.Indirect = true);
        Reject("intrinsic_call", f => f.Info.Intrinsic = "other");
        Reject("nonreturning_call_record", f => f.Info.NoReturn = true);
        Reject("duplicate_integer_slot", f => f.Info.Slots[3] = new(ArgSlotKind.IntReg, 2));
        Reject("missing_value_slot", f => f.Info.Slots[2] = new(ArgSlotKind.Stack, 0));
        Reject("extra_native_capture", f =>
        {
            f.Call.In = [.. f.Call.In, f.Constant(0)]; f.Info.Slots.Add(new(ArgSlotKind.IntReg, 4));
        });
        Reject("partial_receiver_pointer", f => f.Object.Type = VT.I32);
        Reject("partial_field_pointer", f => f.Descriptor.Type = VT.I32);
        Reject("subword_value_capture", f => f.Input.Type = VT.I16);
        Reject("floating_value_capture", f => f.Input.Type = VT.F64);
        Reject("reference_value", f => f.Meanings[f.Input] = Meaning("SVal", new HArg(1) { Type = f.OwnerType }));
        Reject("buffer_location_is_not_a_value", f => f.Meanings[f.Input] =
            Meaning("SRef", new HArg(1) { Type = f.I4 }, f.I4));
        Reject("untyped_value", f => f.Meanings[f.Input] = Meaning("SJunk"));
        Reject("opaque_value", f => f.Meanings[f.Input] = Meaning("SVal", new HOpaque("unproved") { Type = f.I4 }));
        Reject("opaque_nested_value", f => f.Meanings[f.Input] = Meaning("SVal",
            new HConv(HConvKind.I4, new HOpaque("unproved") { Type = f.I8 }) { Type = f.I4 }));
        Reject("numeric_address_is_not_a_receiver", f => f.Meanings[f.Object] =
            Meaning("SVal", new HArg(0) { Type = f.I8 }));
        Reject("different_reference_owner", f => f.Meanings[f.Object] =
            Meaning("SVal", new HArg(0) { Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.Object) }));
        Reject("unknown_field_identity", f => f.Meanings[f.Descriptor] = Meaning("SJunk"));
        Reject("static_field", f => f.Field.Attrs |= 0x10);
        Reject("literal_field", f => f.Field.Attrs |= 0x40);
        Reject("bool_field", _ => { }, fieldKind: Il2CppTypeEnum.Boolean);
        Reject("float_field", _ => { }, fieldKind: Il2CppTypeEnum.R4);
        Reject("reference_field", _ => { }, fieldKind: Il2CppTypeEnum.Object);
        Reject("wide_integer_field", _ => { }, fieldKind: Il2CppTypeEnum.I8);
        Reject("unsigned_field_is_a_different_specialization", _ => { }, fieldKind: Il2CppTypeEnum.U4);
        Reject("nonprimitive_field", f => f.Field.Type = f.Owner.Sig);
        Reject("foreign_architecture", f => f.Image.Architecture(CpuArch.X64));
        Reject("used_native_return", f =>
        {
            Node projection = f.Function.NewNode(Op.Proj, VT.I64, f.Block, f.Call); projection.Imm = CallResult.IntReturn;
            Node store = f.Function.NewNode(Op.Store, VT.None, f.Block, f.Constant(0x2000), projection);
            f.Block.Nodes.Insert(f.Block.Nodes.Count - 1, projection); f.Block.Nodes.Insert(f.Block.Nodes.Count - 1, store);
        });
        Reject("tail_nonvoid_caller", f => f.Write.ReturnType = f.I4, tail: true);
        Reject("tail_unknown_abi", f => ((MethodAbi)Get(f.Builder, "_abi")).Known = false, tail: true);
        Reject("tail_not_terminal", f => f.Add(Op.Return, VT.None), tail: true);
        Reject("tail_has_successor", f =>
        {
            var exit = new Block { Id = 1, Start = 0x1080, End = 0x1100 };
            f.Function.Blocks.Add(exit); f.Block.Succs.Add(exit); exit.Preds.Add(f.Block);
        }, tail: true);
        Reject("tail_exception_region", f => f.Function.TryRegions.Add(new TryRegionInfo { Index = 0 }), tail: true);
        Reject("tail_protected_scope", f => f.Block.Scope = 0, tail: true);
    }
}
