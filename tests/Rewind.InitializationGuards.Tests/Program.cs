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

// Only the new initialization-guard boundaries. This fixture never recovers game methods.
internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int Main(string[] args)
    {
        string? journal = null, report = null;
        string group = "loop-metadata-guards";
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group loop-metadata-guards|klass-initialized-bit --journal file.jsonl --report file.json");
            }
        }
        if (group is not ("loop-metadata-guards" or "klass-initialized-bit") || journal == null)
            throw new ArgumentException("Only loop-metadata-guards and klass-initialized-bit exist; --journal is required.");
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
            try { if (group == "loop-metadata-guards") MetadataGuards(); else KlassGuards(); }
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
                suite = "initialization-guards-r27", identity, identity_key = key, assertions, groups = new[] { row },
                scope = "Only new initialization guard boundary cases. No R26 groups, native recovery, exports or Unity."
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
            Word(0x1100, 0xF81F0FFE); Word(0x1104, Branch(0x1104, 0x1200, true)); Word(0x1108, 0xD5033BBF);
            Word(0x110C, 0xF84107FE); Word(0x1110, 0xD65F03C0);
            Word(0x1140, Branch(0x1140, 0x1200, false)); Word(0x1200, 0xD65F03C0);
        }
        public void Word(ulong at, uint word) => System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(
            Memory.AsSpan(checked((int)(at - MemoryBase)), 4), word);
        public static uint Branch(ulong at, ulong to, bool link) => (link ? 0x94000000U : 0x14000000U) |
            ((uint)(((long)to - (long)at) >> 2) & 0x03FFFFFFU);
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly ProgramAnalysis Analysis;
        public Fixture()
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            var model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "InitializationFixture", ImageName = "InitializationFixture.dll" };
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
    private static Node Call(Function fn, Block block, ulong target, Node argument)
    {
        Node call = Append(fn, block, Op.Call, VT.None, argument);
        call.Aux = new CallInfo { Target = target, Slots = [new(ArgSlotKind.IntReg, 0)] }; return call;
    }

    private sealed class MetadataGraph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x2000, End = 0x2500, Regs = RegisterModel.Arm64 };
        public readonly Block Guard, Slow, Ready;
        public readonly Node AddressPhi, OnePhi, FlagLoad, Store, Initialize, Condition;
        public MetadataGraph(ulong target = 0x1100)
        {
            Block entry = Block(Function); Guard = Block(Function); Slow = Block(Function); Ready = Block(Function); Block exit = Block(Function);
            Edge(entry, Guard); Edge(Guard, Ready); Edge(Guard, Slow); Edge(Slow, Ready); Edge(Ready, exit); Edge(Ready, Guard);
            Append(Function, entry, Op.Jump, VT.None);
            AddressPhi = Function.NewNode(Op.Phi, VT.I64, Guard, new Node[2]);
            AddressPhi.In = [Const(Function, 0x1900), AddressPhi]; Guard.Phis.Add(AddressPhi);
            OnePhi = Function.NewNode(Op.Phi, VT.I64, Guard, new Node[2]);
            OnePhi.In = [Const(Function, 1), OnePhi]; Guard.Phis.Add(OnePhi);
            Node address = Append(Function, Guard, Op.Add, VT.I64, AddressPhi, Const(Function, 7));
            FlagLoad = Append(Function, Guard, Op.Load, VT.I8, address);
            Node bits = Append(Function, Guard, Op.ZExt, VT.I32, FlagLoad);
            Node masked = Append(Function, Guard, Op.And, VT.I32, bits, Const(Function, 1, VT.I32));
            Condition = Append(Function, Guard, Op.CmpNe, VT.I1, masked, Const(Function, 0, VT.I32));
            Append(Function, Guard, Op.Branch, VT.None, Condition);
            Initialize = Call(Function, Slow, target, Const(Function, 0x1800));
            Node byteOne = Append(Function, Slow, Op.Trunc, VT.I8, OnePhi);
            Store = Append(Function, Slow, Op.Store, VT.None, address, byteOne);
            Append(Function, Slow, Op.Jump, VT.None);
            Node stop = Function.NewNode(Op.Param, VT.I1, null); stop.Imm = 0; Function.Params[0] = stop;
            Append(Function, Ready, Op.Branch, VT.None, stop);
            Append(Function, exit, Op.Return, VT.None, Const(Function, 0));
        }
        public bool Removed()
        {
            new Normalizer(Fixture.Analysis).Run(Function);
            return Store.Dead && !Function.Blocks.SelectMany(b => b.Nodes).Contains(Store) &&
                !Function.Blocks.SelectMany(b => b.Nodes).Contains(FlagLoad);
        }
    }

    private static void MetadataGuards()
    {
        Check(new MetadataGraph().Removed(), "A known initializer removes the loop-carried byte guard and its store");
        Check(new MetadataGraph(0x1140).Removed(), "A tail branch to the exact trusted metadata core has the same initialization role");
        Check(new MetadataGraph(0x1200).Removed(), "The exact core reached by the trusted wrapper is accepted directly");
        void Reject(Action<MetadataGraph> change, string reason)
        {
            var graph = new MetadataGraph(); change(graph); Check(!graph.Removed(), reason);
        }
        Reject(g => ((CallInfo)g.Initialize.Aux!).Target = 0x1300, "An unknown callee receiving a slot address is insufficient evidence");
        Reject(g => g.Initialize.In[0] = Const(g.Function, 0x1850), "The initialization argument must identify known metadata");
        Reject(g => g.OnePhi.In[1] = Const(g.Function, 2), "A loop that writes another byte value is not initialization-to-one");
        Reject(g => g.AddressPhi.In[1] = Const(g.Function, 0x1910), "Different loop addresses do not prove a single flag");
        Reject(g => g.OnePhi.In[0] = g.OnePhi, "A constant proof needs a real incoming seed");
        Reject(g => { g.Slow.Preds.Add(g.Ready); g.Ready.Succs.Add(g.Slow); }, "Another entry into the slow path invalidates the guard proof");
        Reject(g => { g.Slow.Nodes.Remove(g.Store); g.Slow.Nodes.Insert(0, g.Store); }, "Publishing the flag before initialization is not this compiler pattern");
        Reject(g =>
        {
            int at = g.Slow.Nodes.IndexOf(g.Store);
            Node foreign = g.Function.NewNode(Op.Call, VT.None, g.Slow);
            foreign.Aux = new CallInfo { Target = 0x1300 }; g.Slow.Nodes.Insert(at, foreign);
        }, "A real side-effecting call in the guarded region must remain conditional");
        Reject(g =>
        {
            ((CallInfo)g.Initialize.Aux!).Target = 0x1140;
            g.Fixture.Image.Word(0x1140, Image.Branch(0x1140, 0x1220, false));
        }, "A similar tail branch to a different core is not metadata evidence");
        Reject(g =>
        {
            ((CallInfo)g.Initialize.Aux!).Target = 0x1140;
            g.Fixture.Image.Word(0x1108, 0xD503201F);
        }, "An unproved wrapper body cannot establish an alias role");
        var shared = new MetadataGraph();
        Block exit = shared.Function.Blocks[^1]; Node ret = exit.Terminator!;
        Node observed = shared.Function.NewNode(Op.ZExt, VT.I64, exit, shared.Condition);
        exit.Nodes.Insert(0, observed); ret.In[0] = observed;
        new Normalizer(shared.Fixture.Analysis).Run(shared.Function);
        Check(shared.Store.Dead && !shared.Condition.Dead && !shared.FlagLoad.Dead,
            "Folding this branch does not replace a shared flag comparison's data consumer");
    }

    private sealed class KlassGraph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x2000, End = 0x2300, Regs = RegisterModel.Arm64 };
        public readonly Node Klass, Load, Mask, Initialize, Offset, Condition;
        public KlassGraph(VT width = VT.I16, bool observeOtherBit = false, bool observeComparison = false)
        {
            Block guard = Block(Function), slow = Block(Function), join = Block(Function);
            Edge(guard, join); Edge(guard, slow); Edge(slow, join);
            Klass = Function.NewNode(Op.Param, VT.I64, null); Klass.Imm = 0; Function.Params[0] = Klass;
            Offset = Const(Function, Fixture.Analysis.Klass.Bitflags);
            Node address = Append(Function, guard, Op.Add, VT.I64, Klass, Offset);
            Load = Append(Function, guard, Op.Load, width, address);
            Node bits = Append(Function, guard, Op.ZExt, VT.I32, Load);
            Mask = Const(Function, 1, VT.I32);
            Node masked = Append(Function, guard, Op.And, VT.I32, bits, Mask);
            Condition = Append(Function, guard, Op.CmpNe, VT.I1, masked, Const(Function, 0, VT.I32));
            Append(Function, guard, Op.Branch, VT.None, Condition);
            Initialize = Call(Function, slow, 0x1400, Klass);
            Append(Function, slow, Op.Jump, VT.None);
            Node value = Function.NewNode(Op.Phi, VT.I64, join, Const(Function, 5), Const(Function, 7)); join.Phis.Add(value);
            if (observeOtherBit)
            {
                Node other = Append(Function, join, Op.And, VT.I32, bits, Const(Function, 2, VT.I32));
                Node extended = Append(Function, join, Op.ZExt, VT.I64, other);
                value = Append(Function, join, Op.Add, VT.I64, value, extended);
            }
            if (observeComparison)
            {
                Node extended = Append(Function, join, Op.ZExt, VT.I64, Condition);
                value = Append(Function, join, Op.Add, VT.I64, value, extended);
            }
            Append(Function, join, Op.Return, VT.None, value);
        }
        public void Run() => new Normalizer(Fixture.Analysis).Run(Function);
        public bool IsFastReturn => Function.Blocks.Any(b => b.Terminator is { Op: Op.Return, In.Length: 1 } r && r.In[0].IsConstValue(5));
    }

    private static void KlassGuards()
    {
        var halfword = new KlassGraph(); halfword.Run();
        Check(halfword.IsFastReturn, "The native LDRH initialized-and-no-error bit guard takes the initialized path");
        var single = new KlassGraph(VT.I8); single.Run();
        Check(single.IsFastReturn, "The same first bit may be loaded as one byte");
        var packed = new KlassGraph(observeOtherBit: true); packed.Run();
        Check(!packed.Load.Dead && packed.Function.Blocks.SelectMany(b => b.Nodes).Contains(packed.Load) &&
            !packed.Function.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Branch),
            "Only the initialization test is folded; a separate bit consumer keeps the original packed load");
        void Reject(Action<KlassGraph> change, string reason, VT width = VT.I16)
        {
            var graph = new KlassGraph(width); change(graph); graph.Run(); Check(!graph.IsFastReturn && !graph.Load.Dead, reason);
        }
        Reject(g => g.Mask.Imm = 2, "Another class flag bit is not initialized-and-no-error");
        Reject(g => g.Offset.Imm++, "A neighboring class field is not the initialization flags field");
        Reject(g => g.Initialize.In[0] = Const(g.Function, 0x1800), "The helper must initialize the exact class whose bit is tested");
        Reject(g => ((CallInfo)g.Initialize.Aux!).Target = 0x1300, "An unknown slow helper does not prove class initialization");
        Reject(_ => { }, "A wider unproved packed access is outside this byte/halfword rule", VT.I32);
        Reject(g =>
        {
            Block slow = g.Initialize.Block!;
            Node store = g.Function.NewNode(Op.Store, VT.None, slow, Const(g.Function, 0x1910), Const(g.Function, 7, VT.I32));
            slow.Nodes.Insert(slow.Nodes.Count - 1, store);
        }, "A normal store after ClassInitSlow must not be skipped");
        Reject(g =>
        {
            Block slow = g.Initialize.Block!;
            Node call = g.Function.NewNode(Op.Call, VT.None, slow);
            call.Aux = new CallInfo { Target = 0x1300 }; slow.Nodes.Insert(slow.Nodes.Count - 1, call);
        }, "An additional ordinary call after ClassInitSlow must not be skipped");
        Reject(g =>
        {
            Block slow = g.Initialize.Block!;
            Node address = g.Function.NewNode(Op.Add, VT.I64, slow, g.Klass, Const(g.Function, 16));
            Node read = g.Function.NewNode(Op.Load, VT.I32, slow, address);
            slow.Nodes.Insert(slow.Nodes.Count - 1, address); slow.Nodes.Insert(slow.Nodes.Count - 1, read);
        }, "An unknown read after ClassInitSlow is outside the complete-path proof");
        var shared = new KlassGraph(observeComparison: true); shared.Run();
        Check(!shared.Condition.Dead && !shared.Load.Dead && !shared.Function.Blocks.SelectMany(b => b.Nodes).Any(n => n.Op == Op.Branch),
            "The class-initialization branch folds without changing another consumer of its comparison");
    }
}

