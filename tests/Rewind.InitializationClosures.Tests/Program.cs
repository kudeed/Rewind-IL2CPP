using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Only the two R30 initialization boundaries. No previous groups or native Recover calls.
internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int Main(string[] args)
    {
        string? journal = null, report = null;
        string group = "named-class-closure";
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group named-class-closure|initialization-try-gate --journal file.jsonl --report file.json");
            }
        }
        if (group is not ("named-class-closure" or "initialization-try-gate") || journal == null)
            throw new ArgumentException("Only named-class-closure and initialization-try-gate exist; --journal is required.");
        var identity = new
        {
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            analysis_sha256 = Hash(typeof(Normalizer).Assembly.Location),
            core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location)
        };
        string key = Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(JsonSerializer.Serialize(identity))));
        bool passed = false;
        if (File.Exists(journal))
            foreach (string line in File.ReadLines(journal))
            {
                if (string.IsNullOrWhiteSpace(line)) continue;
                using JsonDocument doc = JsonDocument.Parse(line);
                JsonElement root = doc.RootElement;
                if (root.GetProperty("identity_key").GetString() == key && root.GetProperty("group").GetString() == group &&
                    root.GetProperty("status").GetString() == "pass") passed = true;
            }
        string? error = null;
        if (!passed)
            try { if (group == "named-class-closure") NamedClassClosures(); else InitializationTryGates(); }
            catch (Exception e) { error = e.ToString(); }
        var row = new
        {
            identity_key = key, group, status = passed ? "skip-pass" : error == null ? "pass" : "fail",
            assertions, error, utc = DateTime.UtcNow.ToString("O")
        };
        string json = JsonSerializer.Serialize(row);
        File.AppendAllText(journal, json + Environment.NewLine);
        Console.WriteLine(json);
        if (report != null)
            File.WriteAllText(report, JsonSerializer.Serialize(new
            {
                suite = "initialization-closures-r30", identity, identity_key = key, assertions, groups = new[] { row },
                scope = "Only closed named-class phis and existing EH gates around initialization. No prior groups or native recovery."
            }, new JsonSerializerOptions { WriteIndented = true }) + Environment.NewLine);
        return error == null ? 0 : 1;
    }

    private static void Check(bool condition, string why)
    {
        assertions++;
        if (!condition) throw new InvalidOperationException(why);
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image()
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
            Sections.Add(new ImageSection("code", 0x1000, 0x800, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection("data", 0x1800, 0x100, SectionFlags.Read));
            Sections.Add(new ImageSection("bss", 0x1900, 0x100, SectionFlags.Read | SectionFlags.Write | SectionFlags.ZeroFill));
        }
    }

    private sealed class Fixture
    {
        public readonly ProgramAnalysis Analysis;
        public Fixture()
        {
            var image = new Image();
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            var model = new Il2CppModel(image, metadata, binary);
            var assembly = new AssemblyModel { Name = "InitializationClosureFixture", ImageName = "InitializationClosureFixture.dll" };
            model.Assemblies = [assembly];
            var owner = new TypeDef { Index = 0, Name = "Owner", Namespace = "Fixture", Assembly = assembly, Token = 0x02000001, Flags = 1 };
            owner.Sig = model.Sigs.TypeDef(owner); model.Types = [owner]; assembly.Types.Add(owner);
            var helpers = new Helpers();
            var table = (Dictionary<ulong, Rewind.Analysis.Runtime.HelperInfo>)typeof(Helpers).GetField("_byAddress", All)!.GetValue(helpers)!;
            table[0x1100] = new(Rewind.Analysis.Runtime.HelperKind.MetadataInit, 1, false, false, "known_metadata_init");
            table[0x1400] = new(Rewind.Analysis.Runtime.HelperKind.ClassInitSlow, 1, false, true, "known_class_init_slow");
            Analysis = new ProgramAnalysis(model, helpers);
            Analysis.Defaults.Slots[0x1800] = owner;
        }
    }

    private static Block Block(Function fn)
    {
        var b = new Block { Id = fn.Blocks.Count, Start = 0x2000 + (ulong)fn.Blocks.Count * 0x100,
            End = 0x2080 + (ulong)fn.Blocks.Count * 0x100 };
        fn.Blocks.Add(b); return b;
    }
    private static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    private static Node Const(Function fn, long value, VT type = VT.I64)
    {
        Node n = fn.NewNode(Op.Const, type, null); n.Imm = value; return n;
    }
    private static Node Append(Function fn, Block block, Op op, VT type, params Node[] inputs)
    {
        Node n = fn.NewNode(op, type, block, inputs); block.Nodes.Add(n); return n;
    }
    private static Node Param(Function fn, int register, VT type = VT.I64)
    {
        Node n = fn.NewNode(Op.Param, type, null); n.Imm = register; fn.Params[register] = n; return n;
    }


    private static Normalizer Bind(Fixture fixture, Function function)
    {
        var normalizer = new Normalizer(fixture.Analysis);
        typeof(Normalizer).GetField("_fn", All)!.SetValue(normalizer, function);
        typeof(Normalizer).GetField("_b", All)!.SetValue(normalizer, new IrBuilder(function));
        typeof(Normalizer).GetField("_result", All)!.SetValue(normalizer, new NormalizeResult());
        return normalizer;
    }
    private static void Invoke(Normalizer normalizer, string method) =>
        typeof(Normalizer).GetMethod(method, All)!.Invoke(normalizer, null);

    // Repeated conditional class reloads inside a loop, as in StreamSplitter. Each phi has the
    // real incoming edges of its block; a final cctor-finished read exercises the production rule.
    private sealed class ClassGraph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x2000, End = 0x20000, Regs = RegisterModel.Arm64 };
        public readonly List<Node> Phis = [], Seeds = [];
        public readonly Node Root, Flag;
        public ClassGraph(int links = 7, bool loop = false)
        {
            Block entry = Block(Function), head = Block(Function);
            Edge(entry, head);
            Node seed = Append(Function, entry, Op.Load, VT.I64, Const(Function, 0x1800)); Seeds.Add(seed);
            Append(Function, entry, Op.Jump, VT.None);
            Node carried = Function.NewNode(Op.Phi, VT.I64, head, seed);
            head.Phis.Add(carried); Phis.Add(carried);
            Node condition = Param(Function, 1, VT.I1);
            Node value = carried; Block current = head;
            for (int i = 0; i < links; i++)
            {
                Block reload = Block(Function), join = Block(Function);
                Edge(current, join); Edge(current, reload); Edge(reload, join);
                Append(Function, current, Op.Branch, VT.None, condition);
                Node fresh = Append(Function, reload, Op.Load, VT.I64, Const(Function, 0x1800));
                Seeds.Add(fresh); Append(Function, reload, Op.Jump, VT.None);
                Node phi = Function.NewNode(Op.Phi, VT.I64, join, value, fresh);
                join.Phis.Add(phi); Phis.Add(phi);
                value = phi; current = join;
            }
            Root = loop ? carried : value;
            Node address = Append(Function, current, Op.Add, VT.I64, Root, Const(Function, Fixture.Analysis.Klass.CctorFinished));
            Flag = Append(Function, current, Op.Load, VT.I32, address);
            if (loop)
            {
                Block exit = Block(Function);
                Edge(current, exit); Edge(current, head);
                carried.In = [seed, value];
                Append(Function, current, Op.Branch, VT.None, condition);
                Append(Function, exit, Op.Return, VT.None, Flag);
            }
            else Append(Function, current, Op.Return, VT.None, Flag);
        }
        public bool Initialized()
        {
            var normalizer = Bind(Fixture, Function);
            Invoke(normalizer, "AssumeClassesInitialized");
            return Flag.Dead;
        }
    }

    private static void NamedClassClosures()
    {
        Check(new ClassGraph().Initialized(), "A named-class chain beyond the old depth-four limit is proved");
        Check(new ClassGraph(loop: true).Initialized(), "The loop of class reloads has a real named metadata seed");
        var unknown = new ClassGraph(loop: true);
        unknown.Phis[3].In[1] = Param(unknown.Function, 2);
        Check(!unknown.Initialized(), "A single unknown incoming class rejects the whole closed graph");

        var seedless = new ClassGraph(loop: true);
        foreach (Node phi in seedless.Phis)
            for (int i = 0; i < phi.In.Length; i++)
                if (seedless.Seeds.Contains(phi.In[i])) phi.In[i] = seedless.Root;
        Check(!seedless.Initialized(), "A mutually recursive phi graph without any named seed is rejected");

        var separate = new ClassGraph(loop: true);
        Block deadLoop = Block(separate.Function); Edge(deadLoop, deadLoop);
        Node unseeded = separate.Function.NewNode(Op.Phi, VT.I64, deadLoop);
        unseeded.In = [unseeded]; deadLoop.Phis.Add(unseeded);
        Append(separate.Function, deadLoop, Op.Jump, VT.None);
        separate.Phis[3].In[1] = unseeded;
        Check(!separate.Initialized(), "A good root seed does not justify an independent seedless subcycle");

        var arithmetic = new ClassGraph(loop: true);
        Node adjusted = arithmetic.Function.NewNode(Op.Add, VT.I64, arithmetic.Root.Block, arithmetic.Root, Const(arithmetic.Function, 1));
        arithmetic.Root.Block!.Nodes.Insert(0, adjusted); arithmetic.Phis[3].In[1] = adjusted;
        Check(!arithmetic.Initialized(), "Arithmetic through a cycle is not a named-class phi closure");

        var arity = new ClassGraph();
        arity.Root.In = [.. arity.Root.In, arity.Seeds[0]];
        Check(!arity.Initialized(), "A phi's operands must match its real predecessor edges");

        var width = new ClassGraph();
        width.Root.In[1] = Const(width.Function, 0, VT.I32);
        Check(!width.Initialized(), "A non-pointer incoming width cannot name the carried class");

        var foreign = new ClassGraph();
        foreign.Seeds[^1].In[0] = Const(foreign.Function, 0x1850);
        Check(!foreign.Initialized(), "An absolute read outside known metadata slots remains unproved");
        Check(!new ClassGraph(links: 130).Initialized(), "The graph proof stays bounded even for a valid very long chain");
    }

    private sealed class GateGraph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x3000, End = 0x4000, Regs = RegisterModel.Arm64 };
        public readonly Block Guard, Gate, Body, Reloads, Ready, Handler;
        public readonly Node Branch, GateBranch, GateCondition, Initialize, Value, Fast, HandlerStore;
        public readonly TryRegionInfo Region;
        public readonly Normalizer Normalizer;
        public GateGraph()
        {
            Guard = Block(Function); Gate = Block(Function); Body = Block(Function); Reloads = Block(Function);
            Ready = Block(Function); Handler = Block(Function); Block exit = Block(Function);
            Gate.End = Gate.Start; Body.Scope = 0; Handler.Scope = 1;
            Region = new TryRegionInfo { Index = 0, Outer = -1, Funclet = Handler.Start }; Function.TryRegions.Add(Region);
            Edge(Guard, Ready); Edge(Guard, Gate); Edge(Gate, Handler); Edge(Gate, Body);
            Edge(Body, Reloads); Edge(Reloads, Ready); Edge(Ready, exit); Edge(Handler, exit);
            Node klass = Param(Function, 0), sp = Param(Function, Function.Regs.StackPointer);
            Node saved = Append(Function, Guard, Op.Add, VT.I64, sp, Const(Function, -16));
            Append(Function, Guard, Op.Store, VT.None, saved, Const(Function, 0));
            Node flagsAddress = Append(Function, Guard, Op.Add, VT.I64, klass, Const(Function, Fixture.Analysis.Klass.Bitflags));
            Node flags = Append(Function, Guard, Op.Load, VT.I16, flagsAddress);
            Node bits = Append(Function, Guard, Op.ZExt, VT.I32, flags);
            Node masked = Append(Function, Guard, Op.And, VT.I32, bits, Const(Function, 1, VT.I32));
            Node condition = Append(Function, Guard, Op.CmpNe, VT.I1, masked, Const(Function, 0, VT.I32));
            Branch = Append(Function, Guard, Op.Branch, VT.None, condition);
            GateCondition = Append(Function, Gate, Op.Idiom, VT.I1);
            GateCondition.Imm = (long)IdiomKind.TryEntry; GateCondition.Aux = 0;
            GateBranch = Append(Function, Gate, Op.Branch, VT.None, GateCondition);
            Initialize = Append(Function, Body, Op.Call, VT.None, klass);
            Initialize.Aux = new CallInfo { Target = 0x1400, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Append(Function, Body, Op.Jump, VT.None);
            Append(Function, Reloads, Op.Load, VT.I32, saved);
            Append(Function, Reloads, Op.Jump, VT.None);
            Fast = Const(Function, 5);
            Value = Function.NewNode(Op.Phi, VT.I64, Ready, Fast, Const(Function, 7));
            Ready.Phis.Add(Value); Append(Function, Ready, Op.Jump, VT.None);
            HandlerStore = Append(Function, Handler, Op.Store, VT.None, Const(Function, 0x1910), Const(Function, 9, VT.I32));
            Append(Function, Handler, Op.Jump, VT.None);
            Node result = Function.NewNode(Op.Phi, VT.I64, exit, Value, Const(Function, 99));
            exit.Phis.Add(result); Append(Function, exit, Op.Return, VT.None, result);
            Normalizer = Bind(Fixture, Function);
        }
        public void BeforeJump(Block block, Node node) => block.Nodes.Insert(block.Nodes.Count - 1, node);
        public bool Folded()
        {
            Invoke(Normalizer, "NormalizeInitializationGuards");
            return Branch.In[0].IsConstValue(0);
        }
    }

    private static void InitializationTryGates()
    {
        var graph = new GateGraph();
        Check(graph.Folded(), "A proved class initializer with an actual two-successor TryEntry gate retains the gate route");
        Check(ReferenceEquals(graph.Value.In[0], graph.Fast) && ReferenceEquals(graph.Value.In[1], graph.Fast),
            "The retained normal route uses the original fast-edge value, not the distinct slow value");
        Check(ReferenceEquals(graph.GateBranch.In[0], graph.GateCondition) &&
            ReferenceEquals(graph.Gate.Succs[0], graph.Handler) && ReferenceEquals(graph.Gate.Succs[1], graph.Body) &&
            ReferenceEquals(graph.Function.TryRegions[0], graph.Region) && graph.Body.Scope == 0 && graph.Handler.Scope == 1 &&
            !graph.HandlerStore.Dead && graph.Handler.Nodes.Contains(graph.HandlerStore),
            "The exact gate, handler effects, region record and scopes survive the outer branch fold");
        Invoke(graph.Normalizer, "RemoveNoOpHelpers");
        Check(graph.Initialize.Dead && !graph.Body.Nodes.Contains(graph.Initialize) &&
            graph.Function.Blocks.Contains(graph.Gate) && graph.Function.Blocks.Contains(graph.Handler),
            "The existing ClassInitSlow normalization removes the one explicit helper without removing its EH graph");

        void Reject(Action<GateGraph> change, string reason)
        {
            var g = new GateGraph(); change(g);
            Node[] incoming = g.Value.In.ToArray();
            Check(!g.Folded() && g.Value.In.SequenceEqual(incoming), reason);
        }
        Reject(g =>
        {
            Node call = g.Function.NewNode(Op.Call, VT.None, g.Body); call.Aux = new CallInfo { Target = 0x1300 };
            g.BeforeJump(g.Body, call);
        }, "A second ordinary call in the protected normal path must not be skipped");
        Reject(g =>
        {
            Node store = g.Function.NewNode(Op.Store, VT.None, g.Reloads, Const(g.Function, 0x1914), Const(g.Function, 4, VT.I32));
            g.BeforeJump(g.Reloads, store);
        }, "An ordinary store after the initializer prevents the transformation");
        Reject(g =>
        {
            Block extra = Block(g.Function); Edge(extra, g.Gate); Append(g.Function, extra, Op.Jump, VT.None);
        }, "A gate with an external entry is not owned by this initialization guard");
        Reject(g =>
        {
            Block extra = Block(g.Function); Edge(extra, g.Body); Append(g.Function, extra, Op.Jump, VT.None);
        }, "An external entry into the protected normal body is rejected");
        Reject(g => g.GateCondition.Aux = 9, "A TryEntry with no matching region record is rejected");
        Reject(g =>
        {
            Node store = g.Function.NewNode(Op.Store, VT.None, g.Gate, Const(g.Function, 0x1914), Const(g.Function, 4, VT.I32));
            g.BeforeJump(g.Gate, store);
        }, "The synthetic gate itself may not conceal a store");
        Reject(g =>
        {
            Node branch = g.Body.Terminator!; branch.Op = Op.Branch; branch.In = [Param(g.Function, 1, VT.I1)];
            Edge(g.Body, g.Ready);
        }, "A branch inside the normal initializer path is not treated as an EH gate");
        Reject(g =>
        {
            g.Value.In = [g.Fast];
        }, "Ambiguous join phi edges cannot be rewritten to preserve fast values");
    }
}
