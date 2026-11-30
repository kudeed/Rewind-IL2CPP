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
        if (group != Group || journal == null || report == null)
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
            try { RunCases(); }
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
            JsonSerializer.Serialize(stream, new { identity, identity_key = key, groups = new[] { result }, scope = Scope },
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
