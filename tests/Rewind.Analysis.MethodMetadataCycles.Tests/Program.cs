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

// Closed MethodInfo provenance on synthetic SSA; no Lift, Recover or external native input.
internal static class Program
{
    private const BindingFlags Instance = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static int assertions;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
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
                default: throw new ArgumentException("Use --group method-metadata-cycles --journal file.jsonl --report file.json");
            }
        }
        if (group != "method-metadata-cycles" || journal == null || report == null)
            throw new ArgumentException("The method-metadata-cycles group and journal/new report paths are required.");
        if (File.Exists(report)) throw new IOException("The report already exists.");
        var identity = new
        {
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(Normalizer).Assembly.Location),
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
            try { Cycles(); }
            catch (Exception exception) { error = exception.ToString(); }
        var result = new
        {
            identity_key = key, group, status = priorPass ? "skip-pass" : error == null ? "pass" : "fail",
            assertions, error, utc = DateTime.UtcNow.ToString("O")
        };
        string json = JsonSerializer.Serialize(result);
        File.AppendAllText(journal, json + Environment.NewLine); Console.WriteLine(json);
        using (var stream = new FileStream(report, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            JsonSerializer.Serialize(stream, new
            {
                suite = "method-metadata-cycles", identity, identity_key = key, assertions, groups = new[] { result },
                scope = "Exact registered method-slot provenance and real class-ready normalization on synthetic cyclic SSA; no native recovery."
            }, new JsonSerializerOptions { WriteIndented = true });
        return error == null ? 0 : 1;
    }
    private static void Check(bool condition, string message)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(message);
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
        public void SetPointerSize(int bytes) => PointerSize = bytes;
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly TypeDef Owner;
        public readonly MethodDef Method, Other;
        public Fixture(bool methodRef)
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "MethodCycleFixture", ImageName = "MethodCycleFixture.dll" };
            Owner = new TypeDef { Index = 0, Name = "Owner", Namespace = "Fixture", Assembly = assembly, Token = 0x02000001, Flags = 1 };
            Owner.Sig = Model.Sigs.TypeDef(Owner);
            Method = new MethodDef { Index = 0, Name = "Read", DeclaringType = Owner, ReturnType = Owner.Sig, Token = 0x06000001 };
            Other = new MethodDef { Index = 1, Name = "Other", DeclaringType = Owner, ReturnType = Owner.Sig, Token = 0x06000002 };
            Model.Assemblies = [assembly]; Model.Types = [Owner]; Model.Methods = [Method, Other]; assembly.Types.Add(Owner);
            Model.MethodInsts = [new MethodInst { SpecIndex = 0, Method = Method, ClassArguments = [], MethodArguments = [] }];
            // Real encoded usage tokens consumed by Il2CppModel.ResolveUsageSlot; no resolver mock.
            Image.Pointer(0x5000, ((ulong)(methodRef ? UsageKind.MethodRef : UsageKind.MethodDef) << 29) | 1);
            Image.Pointer(0x5008, ((ulong)UsageKind.MethodDef << 29) | 1);
            Image.Pointer(0x5010, ((ulong)UsageKind.MethodDef << 29) | 3);
            Image.Pointer(0x5018, ((ulong)UsageKind.MethodDef << 29) | (99UL << 1) | 1);
            var helpers = new Helpers();
            helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "known_class_init_slow"));
            Analysis = new ProgramAnalysis(Model, helpers);
        }
    }

    private static Block NewBlock(Function function)
    {
        var block = new Block { Id = function.Blocks.Count, Start = 0x1000 + (ulong)function.Blocks.Count * 0x80,
            End = 0x1080 + (ulong)function.Blocks.Count * 0x80 };
        function.Blocks.Add(block); return block;
    }
    private static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    private static Node Constant(Function function, long value, VT type = VT.I64)
    {
        Node node = function.NewNode(Op.Const, type, null); node.Imm = value; return node;
    }
    private static Node Append(Function function, Block block, Op op, VT type, params Node[] inputs)
    {
        Node node = function.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
    }
    private static Node Parameter(Function function, int index, VT type = VT.I64)
    {
        Node node = function.NewNode(Op.Param, type, null); node.Imm = index; function.Params[index] = node; return node;
    }

    private sealed class Graph
    {
        public readonly Fixture Fixture;
        public readonly Function Function = new() { Address = 0x1000, End = 0x5000, Regs = RegisterModel.Arm64 };
        public readonly Block Entry, Header, FirstReload, FirstMerge, SecondReload, SecondMerge, ThirdReload, Back;
        public readonly Node Root, First, Second, Last, Branch, OrdinaryReload, Initialize;
        public readonly Node[] Leaves;
        private ulong nextLoad = 0x1100;

        public Graph(bool methodRef = false, bool canonical = false)
        {
            Fixture = new Fixture(methodRef);
            Entry = NewBlock(Function); Header = NewBlock(Function); FirstReload = NewBlock(Function);
            FirstMerge = NewBlock(Function); SecondReload = NewBlock(Function); SecondMerge = NewBlock(Function);
            ThirdReload = NewBlock(Function); Back = NewBlock(Function);
            Edge(Entry, Header); Edge(Header, FirstMerge); Edge(Header, FirstReload); Edge(FirstReload, FirstMerge);
            Edge(FirstMerge, SecondMerge); Edge(FirstMerge, SecondReload); Edge(SecondReload, SecondMerge);
            Edge(SecondMerge, Back); Edge(SecondMerge, ThirdReload); Edge(ThirdReload, Back); Edge(Back, Header);
            Root = Phi(Header); First = Phi(FirstMerge); Second = Phi(SecondMerge); Last = Phi(Back);
            Node seed = Leaf(Entry, canonical);
            Append(Function, Entry, Op.Jump, VT.None);
            Node klassAddress = Append(Function, Header, Op.Add, VT.I64, Root, Constant(Function, 4 * Fixture.Image.PointerSize));
            Node klass = Load(Header, VT.I64, klassAddress);
            Node flagsAddress = Append(Function, Header, Op.Add, VT.I64, klass, Constant(Function, Fixture.Analysis.Klass.Bitflags));
            Node flags = Load(Header, VT.I16, flagsAddress);
            Node wide = Append(Function, Header, Op.ZExt, VT.I32, flags);
            Node bit = Append(Function, Header, Op.And, VT.I32, wide, Constant(Function, 1, VT.I32));
            Node condition = Append(Function, Header, Op.CmpNe, VT.I1, bit, Constant(Function, 0, VT.I32));
            Branch = Append(Function, Header, Op.Branch, VT.None, condition);
            Initialize = Append(Function, FirstReload, Op.Call, VT.None, klass);
            Initialize.Aux = new CallInfo { Target = 0x1400, Slots = [new(ArgSlotKind.IntReg, 0)] };
            OrdinaryReload = Load(FirstReload, VT.I64, Parameter(Function, 0));
            Node first = Leaf(FirstReload, canonical);
            Append(Function, FirstReload, Op.Jump, VT.None);
            Append(Function, FirstMerge, Op.Branch, VT.None, Parameter(Function, 1, VT.I1));
            Node second = Leaf(SecondReload, canonical);
            Append(Function, SecondReload, Op.Jump, VT.None);
            Append(Function, SecondMerge, Op.Branch, VT.None, Parameter(Function, 2, VT.I1));
            Node last = Leaf(ThirdReload, canonical);
            Append(Function, ThirdReload, Op.Jump, VT.None);
            Append(Function, Back, Op.Jump, VT.None);
            Root.In = [seed, Last]; First.In = [Root, first]; Second.In = [First, second]; Last.In = [Second, last];
            Leaves = [seed, first, second, last];
        }
        private Node Phi(Block block)
        {
            Node node = Function.NewNode(Op.Phi, VT.I64, block); block.Phis.Add(node); return node;
        }
        private Node Leaf(Block block, bool canonical)
        {
            if (!canonical) return Load(block, VT.I64, Constant(Function, 0x5000));
            Node value = Function.NewNode(Op.SlotValue, VT.I64, null); value.Imm = 0x5000; return value;
        }
        private Node Load(Block block, VT type, Node address)
        {
            Node load = Append(Function, block, Op.Load, type, address); load.Addr = nextLoad; nextLoad += 4;
            Fixture.Image.Word(load.Addr, type == VT.I16 ? 0x79400000U : 0xF9400000U); return load;
        }
        private Normalizer Bind()
        {
            var normalizer = new Normalizer(Fixture.Analysis);
            typeof(Normalizer).GetField("_fn", Instance)!.SetValue(normalizer, Function);
            typeof(Normalizer).GetField("_b", Instance)!.SetValue(normalizer, new IrBuilder(Function));
            typeof(Normalizer).GetField("_result", Instance)!.SetValue(normalizer, new NormalizeResult());
            return normalizer;
        }
        public object? Metadata() => typeof(Normalizer).GetMethod("MethodMetadataOf", Instance)!
            .Invoke(Bind(), [Root, 0, new HashSet<Node>()]);
        public void NormalizeGuard() => typeof(Normalizer).GetMethod("NormalizeInitializationGuards", Instance)!
            .Invoke(Bind(), null);
    }

    private static void Accepted(Graph graph, string message)
    {
        Node[][] incoming = new[] { graph.Root, graph.First, graph.Second, graph.Last }.Select(n => (Node[])n.In.Clone()).ToArray();
        object? metadata = graph.Metadata();
        Check(metadata != null, message);
        Check(ReferenceEquals(metadata!.GetType().GetProperty("Method")!.GetValue(metadata), graph.Fixture.Method),
            "The result is the exact independently decoded method, not an arbitrary member of the owner");
        graph.NormalizeGuard();
        Check(graph.Branch.In[0].IsConstValue(1), "The real metadata-ready pass consumes the proved cyclic MethodInfo identity");
        Check(new[] { graph.Root, graph.First, graph.Second, graph.Last }.Select((n, i) => n.In.SequenceEqual(incoming[i])).All(v => v),
            "The provenance proof does not relabel any phi input");
        Check(graph.Leaves.All(n => !n.Dead) && !graph.OrdinaryReload.Dead && !graph.Initialize.Dead,
            "Original slot reads, ordinary reload and helper remain for their existing normalization stages");
    }

    private static void Cycles()
    {
        Accepted(new Graph(), "Four mutually dependent phis are grounded by the same registered MethodDef slot");
        Accepted(new Graph(methodRef: true), "An exact registered MethodRef retains its own complete instantiation identity");
        Accepted(new Graph(canonical: true), "Canonical SlotValue leaves retain the same original slot identity");
        var directSelf = new Graph(); directSelf.Root.In[1] = directSelf.Root;
        Accepted(directSelf, "A genuine loop-back self input still needs the independently decoded entry seed");

        void Reject(Action<Graph> change, string why)
        {
            var graph = new Graph(); change(graph);
            Check(graph.Metadata() == null, why);
        }
        Reject(g => g.Leaves[2].In[0] = Constant(g.Function, 0x5008),
            "Another physical slot is not accepted merely because it currently resolves to the same MethodDef");
        Reject(g => g.Leaves[2].In[0] = Constant(g.Function, 0x5010),
            "A different method from the same owner rejects the whole family");
        Reject(g => g.Leaves[2].In[0] = Constant(g.Function, 0x5018),
            "An unresolvable usage index cannot become a seed");
        Reject(g => g.Leaves[2].In[0] = Constant(g.Function, 0x5FF9),
            "An unaligned slot is not an exact pointer-sized metadata seed");
        Reject(g => g.Leaves[2].In[0] = Constant(g.Function, 0x6000),
            "An unmapped slot cannot establish metadata");
        Reject(g => g.First.In[1] = Parameter(g.Function, 7),
            "A matching-width runtime parameter is not a method-slot seed");
        Reject(g =>
        {
            Node address = g.Function.NewNode(Op.Add, VT.I64, g.SecondReload, Parameter(g.Function, 7), Constant(g.Function, 0x20));
            g.SecondReload.Nodes.Insert(0, address); g.Leaves[2].In[0] = address;
        }, "An arbitrary object's field is not MethodInfo provenance");
        Reject(g =>
        {
            Node value = g.Function.NewNode(Op.Add, VT.I64, g.Back, g.Last, Constant(g.Function, 0));
            g.Back.Nodes.Insert(0, value); g.Root.In[1] = value;
        }, "Arithmetic around a cycle is outside slot-preserving phi provenance");
        Reject(g => g.Last.In = [g.Last, g.Last],
            "A real seed at the root cannot justify a separate seedless incoming component");
        Reject(g => g.Root.In = [g.Last, g.Last],
            "A loop definition unavailable on the initial edge cannot supply its own first value");
        Reject(g => g.First.In[1] = g.Leaves[3],
            "A later sibling reload cannot provide an earlier incoming edge");
        Reject(g => g.First.In[1] = Constant(g.Function, 0, VT.I32),
            "Every incoming value retains the exact pointer width");
        Reject(g => g.Second.Type = VT.I32, "Every phi in the family must retain full pointer width");
        Reject(g => g.First.In = [], "A zero-input phi has no real seed");
        Reject(g => g.First.In = [g.Root], "Phi operand count must match predecessor count");
        Reject(g =>
        {
            g.Header.Preds.Add(g.Header.Preds[1]); g.Root.In = [g.Root.In[0], g.Last, g.Last];
        }, "Duplicate predecessor identities are not a complete edge binding");
        Reject(g => g.FirstMerge.Phis.Remove(g.First), "A detached phi is not an instruction in its declared merge");
        Reject(g => g.Function.Blocks.Remove(g.FirstMerge), "A foreign block cannot supply a phi to this function");
        Reject(g => g.Entry.Succs.Clear(), "Unreachable cycles cannot establish metadata state");
        Reject(g => g.First.Dead = true, "A removed phi does not prove live metadata provenance");
        Reject(g => g.Leaves[2].Dead = true, "A removed read is not a real seed");
        Reject(g => g.SecondReload.Nodes.Remove(g.Leaves[2]), "A stale cached read outside its block is not a seed");
        Reject(g => g.Leaves[2].Aux = new object(), "An annotated nonordinary read is not silently treated as a slot load");
        Reject(g => g.Fixture.Image.SetPointerSize(4), "The additional proof does not reinterpret a different pointer width");
        Reject(g => g.Fixture.Method.GenericParameters =
            [new GenericParam { Index = 0, Name = "T", IsMethodParameter = true, OwnerMethod = g.Fixture.Method }],
            "A method definition with missing generic arguments remains unproved");
        Reject(g =>
        {
            Node previous = g.Root;
            for (int i = 0; i < 520; i++)
            {
                Node next = g.Function.NewNode(Op.Phi, VT.I64, g.Header, g.Leaves[0], g.Root);
                g.Header.Phis.Add(next); previous.In[1] = next; previous = next;
            }
        }, "A very large closed family cannot exceed the bounded proof");
    }
}
