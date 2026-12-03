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

// Only the R28 private-stack reload boundary. No old fixture groups or native Recover calls.
internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int Main(string[] args)
    {
        string? journal = null, report = null;
        string group = "private-stack-reloads";
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group private-stack-reloads --journal file.jsonl --report file.json");
            }
        }
        if (group != "private-stack-reloads" || journal == null)
            throw new ArgumentException("Only private-stack-reloads exists; --journal is required.");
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
            try { StackReloads(); }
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
                suite = "initialization-reloads-r28", identity, identity_key = key, assertions, groups = new[] { row },
                scope = "Only new private-stack reload proof boundaries. No prior groups or native recovery."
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
            var assembly = new AssemblyModel { Name = "ReloadFixture", ImageName = "ReloadFixture.dll" };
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

    private sealed class ReloadGraph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x2000, End = 0x3000, Regs = RegisterModel.Arm64 };
        public readonly Block Entry, Guard, Slow, Ready;
        public readonly Node Sp, Klass, EntryStore, Reload, Initialize, Branch;
        public readonly Node? FlagStore;
        public ReloadGraph(bool metadata = false, VT stored = VT.I64, VT loaded = VT.I32,
            long from = -64, long to = -60, bool nested = false)
        {
            Entry = Block(Function); Guard = Block(Function); Slow = Block(Function); Ready = Block(Function);
            Edge(Entry, Guard); Edge(Guard, Ready); Edge(Guard, Slow); Edge(Slow, Ready);
            Sp = Param(Function, Function.Regs.StackPointer); Klass = Param(Function, 0);
            Node slot = StackAddress(Entry, from, nested);
            EntryStore = Append(Function, Entry, Op.Store, VT.None, slot, Const(Function, 0, stored));
            Append(Function, Entry, Op.Jump, VT.None);
            Node flagAddress;
            if (metadata) flagAddress = Const(Function, 0x1907);
            else flagAddress = Append(Function, Guard, Op.Add, VT.I64, Klass, Const(Function, Fixture.Analysis.Klass.Bitflags));
            Node flag = Append(Function, Guard, Op.Load, metadata ? VT.I8 : VT.I16, flagAddress);
            Node bits = Append(Function, Guard, Op.ZExt, VT.I32, flag);
            Node mask = Append(Function, Guard, Op.And, VT.I32, bits, Const(Function, 1, VT.I32));
            Node condition = Append(Function, Guard, Op.CmpNe, VT.I1, mask, Const(Function, 0, VT.I32));
            Branch = Append(Function, Guard, Op.Branch, VT.None, condition);
            Initialize = Append(Function, Slow, Op.Call, VT.None, metadata ? Const(Function, 0x1800) : Klass);
            Initialize.Aux = new CallInfo { Target = metadata ? 0x1100UL : 0x1400UL, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Reload = Append(Function, Slow, Op.Load, loaded, StackAddress(Slow, to, nested));
            if (metadata) FlagStore = Append(Function, Slow, Op.Store, VT.None, flagAddress, Const(Function, 1, VT.I8));
            Append(Function, Slow, Op.Jump, VT.None);
            Append(Function, Ready, Op.Return, VT.None, Const(Function, 0));
        }
        public Node StackAddress(Block block, long offset, bool nested = false)
        {
            if (!nested) return Append(Function, block, Op.Add, VT.I64, Sp, Const(Function, offset));
            Node frame = Append(Function, block, Op.Sub, VT.I64, Sp, Const(Function, 0xD0));
            return Append(Function, block, Op.Add, VT.I64, frame, Const(Function, 0xD0 + offset));
        }
        public void BeforeJump(Block block, Node node) => block.Nodes.Insert(block.Nodes.Count - 1, node);
        public bool Folded()
        {
            // Exercise this production pass before general scalar cleanup can hide a rejected read.
            var normalizer = new Normalizer(Fixture.Analysis);
            typeof(Normalizer).GetField("_fn", All)!.SetValue(normalizer, Function);
            typeof(Normalizer).GetField("_b", All)!.SetValue(normalizer, new IrBuilder(Function));
            typeof(Normalizer).GetField("_result", All)!.SetValue(normalizer, new NormalizeResult());
            typeof(Normalizer).GetMethod("NormalizeInitializationGuards", All)!.Invoke(normalizer, null);
            return Branch.In[0].IsConstValue(1) && (FlagStore == null || FlagStore.Dead);
        }
    }

    private static void StackReloads()
    {
        var scalar = new ReloadGraph(metadata: true, stored: VT.F32, loaded: VT.F32, from: -156, to: -156, nested: true);
        Check(scalar.Folded(), "A dominating F32 spill covers the metadata path's nested entry-SP reload");
        var pair = new ReloadGraph();
        Node second = pair.Function.NewNode(Op.Load, VT.I32, pair.Slow, pair.EntryStore.In[0]);
        pair.BeforeJump(pair.Slow, second);
        Check(pair.Folded(), "One dominating 64-bit zero store covers both 32-bit class-path reloads");
        void Reject(Action<ReloadGraph> change, string reason)
        {
            var graph = new ReloadGraph(); change(graph); Check(!graph.Folded(), reason);
        }
        Reject(g => g.Entry.Nodes.Remove(g.EntryStore), "An uninitialized private slot is not admitted");
        Reject(g => g.Reload.Type = VT.I64, "A store covering only half of the reload does not cover its full range");
        Reject(g =>
        {
            g.EntryStore.In[0].In[1] = Const(g.Function, 8); g.Reload.In[0].In[1] = Const(g.Function, 12);
        }, "The caller's area is outside the private-frame proof");
        Reject(g =>
        {
            g.EntryStore.In[0].In[1] = Const(g.Function, -4); g.Reload.In[0].In[1] = Const(g.Function, -2);
        }, "A byte range crossing the entry stack pointer is not private");
        Reject(g =>
        {
            g.EntryStore.In[0].In[0] = g.Klass; g.Reload.In[0].In[0] = g.Klass;
        }, "A matching non-stack base does not establish a frame range");
        Reject(g =>
        {
            g.Entry.Nodes.Remove(g.EntryStore);
            Block side = Block(g.Function); Edge(g.Entry, side); Edge(side, g.Guard);
            Node jump = g.Entry.Terminator!; jump.Op = Op.Branch; jump.In = [Param(g.Function, 1, VT.I1)];
            g.EntryStore.Block = side; side.Nodes.Add(g.EntryStore); Append(g.Function, side, Op.Jump, VT.None);
        }, "A store on only one incoming path does not dominate the initialization guard");
        Reject(g =>
        {
            g.Entry.Nodes.Remove(g.EntryStore); g.EntryStore.Block = g.Slow; g.Slow.Nodes.Insert(0, g.EntryStore);
        }, "A store inside the conditional slow path does not initialize the fast path");
        Reject(g =>
        {
            g.Entry.Nodes.Remove(g.EntryStore); Block dead = Block(g.Function); g.EntryStore.Block = dead;
            dead.Nodes.Add(g.EntryStore); Append(g.Function, dead, Op.Return, VT.None, Const(g.Function, 0));
        }, "A write in an unreachable block proves no initialization");
        Reject(g =>
        {
            Node store = g.Function.NewNode(Op.Store, VT.None, g.Slow, Const(g.Function, 0x1910), Const(g.Function, 3, VT.I32));
            g.BeforeJump(g.Slow, store);
        }, "Proving a reload does not admit a subsequent ordinary store");
        Reject(g =>
        {
            Node call = g.Function.NewNode(Op.Call, VT.None, g.Slow); call.Aux = new CallInfo { Target = 0x1300 };
            g.BeforeJump(g.Slow, call);
        }, "Proving a reload does not admit a subsequent ordinary call");
        Reject(g =>
        {
            Block side = Block(g.Function); Edge(g.Slow, side); Edge(side, g.Ready);
            Node jump = g.Slow.Terminator!; jump.Op = Op.Branch; jump.In = [Param(g.Function, 1, VT.I1)];
            Append(g.Function, side, Op.Jump, VT.None);
        }, "A proved reload does not make a branching slow path safe to remove");
        Reject(g => g.Function.Params.Remove(g.Function.Regs.StackPointer), "The address must end at the recorded entry-SP parameter");
        Reject(g => g.EntryStore.Aux = HandlerSave.Instance, "Synthetic exception bookkeeping does not prove an explicit frame write");
    }
}
