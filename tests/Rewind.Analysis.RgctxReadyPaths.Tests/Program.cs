using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private const string Group = "rgctx-nested-ready";
    private const string Scope = "Synthetic registered MethodRef and RGCTX metadata, exact nested readiness control and rejecting effects/entry boundaries; no native lift or recovery.";
    private static int assertions;
    private static readonly List<string> cases = [];
    private static void Check(bool condition, string message)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(message);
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
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location)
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
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x5000];
            Sections.Add(new ImageSection("code", 0x1000, 0x4000, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection("metadata", 0x5000, 0x1000, SectionFlags.Read));
        }
        public void Word(ulong address, uint value) =>
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(address - MemoryBase), 4), value);
        public void Pointer(ulong address, ulong value) =>
            System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan((int)(address - MemoryBase), 8), value);
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly TypeDef Owner, Payload;
        public readonly MethodDef Method, Other;
        public readonly Helpers Helpers = new();

        public Fixture()
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "RgctxReadyFixture", ImageName = "RgctxReadyFixture.dll" };
            TypeDef Define(int index, string name)
            {
                var type = new TypeDef { Index = index, Name = name, Namespace = "Fixture", Assembly = assembly,
                    Flags = 1, Token = 0x02000001U + (uint)index };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); return type;
            }
            Owner = Define(0, "Owner"); Payload = Define(1, "Payload");
            MethodDef DefineMethod(int index, string name)
            {
                var method = new MethodDef { Index = index, Name = name, DeclaringType = Owner,
                    Token = 0x06000001U + (uint)index, Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
                    ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
                method.GenericParameters =
                    [new GenericParam { Index = index, Name = "T", IsMethodParameter = true, OwnerMethod = method }];
                return method;
            }
            Method = DefineMethod(0, "Read"); Other = DefineMethod(1, "Other");
            Owner.Methods = [Method, Other];
            Model.Assemblies = [assembly]; Model.Types = [Owner, Payload]; Model.Methods = [Method, Other];
            Model.MethodInsts =
            [
                new MethodInst { SpecIndex = 0, Method = Method, ClassArguments = [], MethodArguments = [Payload.Sig] },
                new MethodInst { SpecIndex = 1, Method = Other, ClassArguments = [], MethodArguments = [Payload.Sig] }
            ];
            // Use the real encoded-usage resolver and a synthetic declared generic-context table.
            Image.Pointer(0x5000, ((ulong)UsageKind.MethodRef << 29) | 1);
            Image.Pointer(0x5010, ((ulong)UsageKind.MethodRef << 29) | 3);
            Image.Pointer(0x5020, ((ulong)UsageKind.MethodDef << 29) | 1);
            Image.Pointer(0x5028, ((ulong)UsageKind.MethodRef << 29) | 1);
            var contexts = new Dictionary<(string, uint), RgctxItem[]>
            {
                [(assembly.ImageName, Method.Token)] = [new(RgctxKind.Class, Payload.Sig, null)],
                [(assembly.ImageName, Other.Token)] = [new(RgctxKind.Class, Payload.Sig, null)]
            };
            typeof(Il2CppModel).GetField("_rgctx", Instance)!.SetValue(Model, contexts);
            Helpers.Add(0x1400, new HelperInfo(HelperKind.MetadataInit, 1, false, false, "known_metadata_setup"));
            Helpers.Add(0x1410, new HelperInfo(HelperKind.RgctxInitSlow, 1, false, true, "known_rgctx_initializer"));
            Helpers.Add(0x1420, new HelperInfo(HelperKind.ClassInit, 1, false, false, "user_class_constructor"));
            Analysis = new ProgramAnalysis(Model, Helpers);
        }
    }

    private sealed class Graph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x1000, End = 0x4000, Regs = RegisterModel.Arm64 };
        public readonly Block Entry, Setup, Slow, Join;
        public readonly Node Method, OtherMethod, OuterTable, InnerTable, Reload, FirstSetup, SecondSetup, Initialize;
        public readonly Node OuterCondition, InnerCondition, OuterBranch, InnerBranch, Merge, SideUse;
        public readonly bool OuterNonzero;
        private ulong nextLoad = 0x1100;

        public Graph(bool outerNonzero = true, bool innerNonzero = true)
        {
            OuterNonzero = outerNonzero;
            Entry = Block(); Setup = Block(); Slow = Block(); Join = Block();
            Method = Load(Entry, Constant(0x5000));
            OtherMethod = Load(Entry, Constant(0x5010));
            OuterTable = Table(Entry, Method);
            OuterCondition = Add(Entry, outerNonzero ? Op.CmpNe : Op.CmpEq, VT.I1, OuterTable, Constant(0));
            OuterBranch = Add(Entry, Op.Branch, VT.None, OuterCondition);
            if (outerNonzero) { Edge(Entry, Join); Edge(Entry, Setup); }
            else { Edge(Entry, Setup); Edge(Entry, Join); }
            FirstSetup = Add(Setup, Op.Call, VT.None, Constant(0x5020)); FirstSetup.Aux = Call(0x1400);
            SecondSetup = Add(Setup, Op.Call, VT.None, Constant(0x5028)); SecondSetup.Aux = Call(0x1400);
            InnerTable = Table(Setup, Method);
            InnerCondition = Add(Setup, innerNonzero ? Op.CmpNe : Op.CmpEq, VT.I1, InnerTable, Constant(0));
            InnerBranch = Add(Setup, Op.Branch, VT.None, InnerCondition);
            if (innerNonzero) { Edge(Setup, Join); Edge(Setup, Slow); }
            else { Edge(Setup, Slow); Edge(Setup, Join); }
            Initialize = Add(Slow, Op.Call, VT.None, Method); Initialize.Aux = Call(0x1410);
            Node initializedMethod = Add(Slow, Op.Proj, VT.I64, Initialize); initializedMethod.Imm = CallResult.IntReturn;
            Reload = Table(Slow, Method);
            Add(Slow, Op.Jump, VT.None); Edge(Slow, Join);
            Merge = Function.NewNode(Op.Phi, VT.I64, Join, OuterTable, InnerTable, Reload); Join.Phis.Add(Merge);
            SideUse = Add(Join, Op.Select, VT.I64, OuterCondition, Constant(3), Constant(7));
            Add(Join, Op.Return, VT.None);
        }
        private static CallInfo Call(ulong address) =>
            new() { Target = address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        public Block Block()
        {
            var block = new Block { Id = Function.Blocks.Count, Scope = -1,
                Start = 0x1000 + (ulong)Function.Blocks.Count * 0x80,
                End = 0x1080 + (ulong)Function.Blocks.Count * 0x80 };
            Function.Blocks.Add(block); return block;
        }
        public static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
        public Node Constant(long value, VT type = VT.I64)
        {
            Node node = Function.NewNode(Op.Const, type, null); node.Imm = value; return node;
        }
        public Node Parameter(int index)
        {
            Node node = Function.NewNode(Op.Param, VT.I64, null); node.Imm = index; Function.Params[index] = node; return node;
        }
        public Node Add(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
        }
        public Node BeforeTerminator(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs); block.Nodes.Insert(block.Nodes.Count - 1, node); return node;
        }
        public Node Load(Block block, Node address)
        {
            Node load = Add(block, Op.Load, VT.I64, address); load.Addr = nextLoad; nextLoad += 4;
            Fixture.Image.Word(load.Addr, 0xF9400000U); return load;
        }
        private Node Table(Block block, Node method) =>
            Load(block, Add(block, Op.Add, VT.I64, method, Constant(7 * Fixture.Image.PointerSize)));
        public void Normalize()
        {
            var normalizer = new Normalizer(Fixture.Analysis);
            typeof(Normalizer).GetField("_fn", Instance)!.SetValue(normalizer, Function);
            typeof(Normalizer).GetField("_b", Instance)!.SetValue(normalizer, new IrBuilder(Function));
            typeof(Normalizer).GetField("_result", Instance)!.SetValue(normalizer, new NormalizeResult());
            typeof(Normalizer).GetMethod("NormalizeRgctxInitializationGuards", Instance)!.Invoke(normalizer, null);
        }
        public bool Folded => OuterBranch.In[0].IsConstValue(OuterNonzero ? 1 : 0);
    }

    private static void Accepted(Graph graph, string name)
    {
        Check(graph.Fixture.Model.ResolveUsageSlot(0x5000) is { Method: { } method } &&
            ReferenceEquals(method, graph.Fixture.Method), "The fixture reaches the actual encoded MethodRef resolver");
        Node[] inputs = (Node[])graph.Merge.In.Clone();
        Block[] predecessors = graph.Join.Preds.ToArray(), edges = graph.Entry.Succs.ToArray();
        Node[] nodes = graph.Function.Blocks.SelectMany(b => b.Nodes).ToArray();
        graph.Normalize();
        Check(graph.Folded, name);
        Check(graph.Merge.In.SequenceEqual(inputs) && graph.Join.Preds.SequenceEqual(predecessors) &&
            graph.Entry.Succs.SequenceEqual(edges), "The original ready edge, merge operands and predecessor order are preserved");
        Check(nodes.SequenceEqual(graph.Function.Blocks.SelectMany(b => b.Nodes)) &&
            nodes.All(node => !node.Dead), "This control proof does not delete, forward or move any original node");
        Check(ReferenceEquals(graph.SideUse.In[0], graph.OuterCondition) &&
            graph.OuterCondition.Op is Op.CmpEq or Op.CmpNe, "Other consumers retain the original full-width condition");
        cases.Add(name);
    }

    private static void RunCases()
    {
        Accepted(new Graph(), "nested_metadata_setup_and_same_method_ready");
        Accepted(new Graph(outerNonzero: false), "outer_equality_selects_original_ready_edge");
        Accepted(new Graph(innerNonzero: false), "inner_equality_keeps_unready_initializer_obligation");

        void Reject(string name, Action<Graph> mutate)
        {
            var graph = new Graph(); mutate(graph);
            Node condition = graph.OuterBranch.In[0];
            graph.Normalize();
            Check(!graph.Folded && ReferenceEquals(graph.OuterBranch.In[0], condition),
                name + " must not bypass the outer slow path");
            Check(!graph.FirstSetup.Dead && !graph.SecondSetup.Dead,
                "Rejected setup calls retain their original live representation");
            cases.Add(name);
        }
        Reject("other_method_inner_guard", g => g.InnerTable.In[0].In[0] = g.OtherMethod);
        Reject("other_method_initializer", g => g.Initialize.In[0] = g.OtherMethod);
        Reject("unknown_setup_helper", g => ((CallInfo)g.FirstSetup.Aux!).Target = 0x1430);
        Reject("user_class_constructor", g => ((CallInfo)g.FirstSetup.Aux!).Target = 0x1420);
        Reject("unknown_usage_slot", g => g.FirstSetup.In[0] = g.Constant(0x5040));
        Reject("unmapped_usage_slot", g => g.FirstSetup.In[0] = g.Constant(0x6000));
        Reject("unaligned_usage_slot", g => g.FirstSetup.In[0] = g.Constant(0x5021));
        Reject("runtime_pointer_setup_argument", g => g.FirstSetup.In[0] = g.Parameter(0));
        Reject("setup_has_return_value", g => g.Fixture.Helpers.Add(0x1400,
            new HelperInfo(HelperKind.MetadataInit, 1, false, true, "wrong_return_contract")));
        Reject("setup_has_floating_input", g => g.Fixture.Helpers.Add(0x1400,
            new HelperInfo(HelperKind.MetadataInit, 1, false, false, "wrong_float_contract") { FloatArgs = 1 }));
        Reject("setup_duplicate_or_extra_slot", g =>
        {
            g.FirstSetup.In = [g.FirstSetup.In[0], g.FirstSetup.In[0]];
            ((CallInfo)g.FirstSetup.Aux!).Slots.Add(new(ArgSlotKind.IntReg, 0));
        });
        Reject("partial_setup_pointer", g => g.FirstSetup.In[0] = g.Constant(0x5020, VT.I32));
        Reject("ordinary_store", g => g.BeforeTerminator(g.Setup, Op.Store, VT.None, g.Parameter(0), g.Constant(1)));
        Reject("ordinary_read_before_initializer", g =>
        {
            Node read = g.Function.NewNode(Op.Load, VT.I64, g.Slow, g.Parameter(0));
            g.Slow.Nodes.Insert(0, read);
        });
        Reject("missing_initializer", g => g.Slow.Nodes.Remove(g.Initialize));
        Reject("nonreturning_initializer", g => ((CallInfo)g.Initialize.Aux!).NoReturn = true);
        Reject("partial_inner_pointer", g => g.InnerTable.Type = VT.I32);
        Reject("inner_single_bit_test", g =>
        {
            Node masked = g.BeforeTerminator(g.Setup, Op.And, VT.I64, g.InnerTable, g.Constant(1));
            g.InnerCondition.In[0] = masked;
        });
        Reject("different_rgctx_member", g => g.InnerTable.In[0].In[1] = g.Constant(6 * g.Fixture.Image.PointerSize));
        Reject("slow_exception_scope", g => g.Slow.Scope = 0);
        Reject("alternative_slow_entry", g =>
        {
            Block side = g.Block(); g.Add(side, Op.Jump, VT.None); Graph.Edge(side, g.Slow);
        });
        Reject("intermediate_phi", g =>
        {
            Node phi = g.Function.NewNode(Op.Phi, VT.I64, g.Slow, g.Method); g.Slow.Phis.Add(phi);
        });
        Reject("unready_cycle", g =>
        {
            g.Slow.Succs[0] = g.Setup; g.Join.Preds.Remove(g.Slow); g.Setup.Preds.Add(g.Slow);
        });
        Reject("nested_arms_same_block", g => g.Setup.Succs[1] = g.Setup.Succs[0]);
    }
}
