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

// Only the new loop-carried metadata address boundary. This fixture does not recover game methods.
internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int Main(string[] args)
    {
        string? journal = null, report = null;
        string group = "metadata-slot-loop";
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group metadata-slot-loop --journal file.jsonl --report file.json");
            }
        }
        if (group != "metadata-slot-loop" || journal == null)
            throw new ArgumentException("Only the new metadata-slot-loop group exists; --journal is required.");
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
            try { LoopSlots(); }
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
                suite = "metadata-slot-loops-r26", identity, identity_key = key, assertions, groups = new[] { row },
                scope = "One new metadata-address loop group. No old groups, native recovery, exports or Unity."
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
            Sections.Add(new ImageSection("data", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Write));
        }
    }

    private static ProgramAnalysis Analysis()
    {
        var image = new Image();
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        var model = new Il2CppModel(image, metadata, binary);
        var assembly = new AssemblyModel { Name = "SlotLoopFixture", ImageName = "SlotLoopFixture.dll" };
        model.Assemblies = [assembly];
        var type = new TypeDef { Index = 0, Name = "Owner", Namespace = "Fixture", Assembly = assembly, Token = 0x02000001, Flags = 1 };
        type.Sig = model.Sigs.TypeDef(type); model.Types = [type]; assembly.Types.Add(type);
        var analysis = new ProgramAnalysis(model, new Helpers());
        // Synthetic entries in the existing, trusted defaults table; zero-filled neighboring memory is unknown.
        analysis.Defaults.Slots[0x1800] = type;
        analysis.Defaults.Slots[0x1808] = type;
        return analysis;
    }

    private sealed class Graph
    {
        public readonly Function Function = new() { Address = 0x2000, End = 0x2200, Regs = RegisterModel.Arm64 };
        public readonly Block Loop;
        public readonly Node Address;
        public Graph(int incoming)
        {
            Loop = new Block { Id = incoming, Start = 0x2100, End = 0x2120 };
            for (int i = 0; i < incoming; i++)
            {
                var predecessor = new Block { Id = i, Start = 0x2000 + (ulong)(16 * i), End = 0x2008 + (ulong)(16 * i) };
                Function.Blocks.Add(predecessor); predecessor.Succs.Add(Loop); Loop.Preds.Add(predecessor);
                if (i != 0) { Loop.Succs.Add(predecessor); predecessor.Preds.Add(Loop); }
                predecessor.Nodes.Add(Function.NewNode(Op.Jump, VT.None, predecessor));
            }
            Function.Blocks.Add(Loop);
            Address = Function.NewNode(Op.Phi, VT.I64, Loop, new Node[incoming]);
            Loop.Phis.Add(Address);
        }
        public Node Constant(long value)
        {
            Node n = Function.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n;
        }
        public (Node Read, Node Use) Read(VT width = VT.I64)
        {
            Node read = Function.NewNode(Op.Load, width, Loop, Address);
            Node use = Function.NewNode(Op.Add, width, Loop, read, Constant(8));
            Loop.Nodes.Add(read); Loop.Nodes.Add(use); return (read, use);
        }
        public void Normalize(ProgramAnalysis analysis)
        {
            Node selector = Function.NewNode(Op.Param, VT.I64, null); selector.Imm = 0;
            Function.Params[0] = selector;
            Node terminator = Loop.Succs.Count switch
            {
                1 => Function.NewNode(Op.Jump, VT.None, Loop),
                2 => Function.NewNode(Op.Branch, VT.None, Loop, selector),
                _ => Function.NewNode(Op.Switch, VT.None, Loop, selector)
            };
            if (terminator.Op == Op.Switch) terminator.Aux = Loop.Succs.ToList();
            Loop.Nodes.Add(terminator);
            new Normalizer(analysis).CanonicalizeSlots(Function);
        }
    }

    private static void LoopSlots()
    {
        var analysis = Analysis();

        // The native failing shape: three real entries and two unchanged backedge values, read twice.
        var exact = new Graph(5); Node slot = exact.Constant(0x1800);
        exact.Address.In = [slot, exact.Address, exact.Address, slot, slot];
        var first = exact.Read(); var second = exact.Read(); exact.Normalize(analysis);
        Node value = first.Use.In[0];
        Check(first.Read.Dead && second.Read.Dead && !exact.Loop.Nodes.Contains(first.Read) && !exact.Loop.Nodes.Contains(second.Read),
            "Both loop-carried metadata loads are replaced, not emitted as absolute reads");
        Check(value.Op == Op.Phi && value.In.Length == 5 && ReferenceEquals(second.Use.In[0], value),
            "Repeated reads share one value phi with the original predecessor order");
        Check(value.In[0].Op == Op.SlotValue && value.In[0].Imm == 0x1800 && ReferenceEquals(value.In[3], value.In[0]) &&
              ReferenceEquals(value.In[4], value.In[0]), "Every proved entry names the original metadata slot");
        Check(ReferenceEquals(value.In[1], value) && ReferenceEquals(value.In[2], value),
            "Unchanged loop inputs carry the value phi itself; no recursive expansion or fabricated default");

        var choices = new Graph(3);
        choices.Address.In = [choices.Constant(0x1800), choices.Address, choices.Constant(0x1808)];
        var choiceRead = choices.Read(); choices.Normalize(analysis); Node choice = choiceRead.Use.In[0];
        Check(choice.Op == Op.Phi && choice.In[0].Op == Op.SlotValue && choice.In[2].Op == Op.SlotValue &&
              choice.In[0].Imm == 0x1800 && choice.In[2].Imm == 0x1808 && !ReferenceEquals(choice.In[0], choice.In[2]),
            "Different proved incoming slots retain their path-dependent choice");
        Check(ReferenceEquals(choice.In[1], choice), "A mixed known-slot loop keeps its backedge");

        void Kept(Graph graph, string reason, VT width = VT.I64)
        {
            int phis = graph.Loop.Phis.Count; var read = graph.Read(width); graph.Normalize(analysis);
            Check(!read.Read.Dead && graph.Loop.Nodes.Contains(read.Read) && ReferenceEquals(read.Use.In[0], read.Read) &&
                  graph.Loop.Phis.Count == phis, reason);
        }
        var unknown = new Graph(3);
        unknown.Address.In = [unknown.Constant(0x1800), unknown.Address, unknown.Constant(0x1810)];
        Kept(unknown, "One unknown incoming address prevents metadata recovery");

        var unseeded = new Graph(2); unseeded.Address.In = [unseeded.Address, unseeded.Address];
        Kept(unseeded, "A phi with only self-inputs proves no metadata origin");

        var mutual = new Graph(2);
        Node other = mutual.Function.NewNode(Op.Phi, VT.I64, mutual.Loop, mutual.Constant(0x1800), mutual.Address);
        mutual.Loop.Phis.Add(other); mutual.Address.In = [mutual.Constant(0x1800), other];
        Kept(mutual, "Mutually recursive phis remain rejected by the existing cycle guard");

        var partial = new Graph(2); partial.Address.In = [partial.Constant(0x1800), partial.Address];
        Kept(partial, "A partial-width read is not a complete metadata slot", VT.I32);

        var malformed = new Graph(2); malformed.Address.In = [malformed.Constant(0x1800), malformed.Address];
        malformed.Loop.Preds.RemoveAt(1);
        Kept(malformed, "A phi whose inputs do not match its predecessors is not accepted");
    }
}
