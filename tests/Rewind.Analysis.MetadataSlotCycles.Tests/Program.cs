using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    private static int assertions;
    private static void Check(bool value, string message)
    { assertions++; if (!value) throw new InvalidOperationException(message); }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image(uint word)
        {
            Arch = CpuArch.Arm64; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x2000];
            Sections.Add(new ImageSection(".text", 0x1000, 0x100, SectionFlags.Read | SectionFlags.Execute));
            Sections.Add(new ImageSection(".data", 0x2000, 0x100, SectionFlags.Read | SectionFlags.Write));
            BitConverter.GetBytes(word).CopyTo(Memory, 0);
        }
    }
    private sealed class Scene
    {
        public readonly Function Fn = new() { Address = 0x1000, End = 0x1004, Regs = RegisterModel.Arm64 };
        public readonly Block Entry = new() { Id = 0 }, Loop = new() { Id = 1 };
        public readonly Node First, Second, Read, Use;
        public readonly Normalizer Normalizer;
        public Scene(uint word = 0xF9400000)
        {
            var image = new Image(word);
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
            var model = new Il2CppModel(image, metadata, binary);
            var analysis = new ProgramAnalysis(model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            var type = new TypeDef { Index = 0, Name = "Subject", Assembly = new AssemblyModel { Name = "Fixture" } };
            type.Sig = model.Sigs.TypeDef(type);
            analysis.Defaults.Slots[0x2000] = type; analysis.Defaults.Slots[0x2008] = type;
            Fn.Blocks = [Entry, Loop]; Entry.Succs = [Loop]; Loop.Preds = [Entry, Loop]; Loop.Succs = [Loop];
            Entry.Nodes.Add(Fn.NewNode(Op.Jump, VT.None, Entry));
            First = Fn.NewNode(Op.Phi, VT.I64, Loop); Second = Fn.NewNode(Op.Phi, VT.I64, Loop);
            First.In = [Constant(0x2000), Second]; Second.In = [Constant(0x2000), First]; Loop.Phis = [First, Second];
            Read = Fn.NewNode(Op.Load, VT.I64, Loop, First); Read.Addr = 0x1000;
            Use = Fn.NewNode(Op.Store, VT.None, Loop, Constant(0x2080), Read);
            Loop.Nodes = [Read, Use, Fn.NewNode(Op.Jump, VT.None, Loop)];
            Normalizer = new Normalizer(analysis);
            typeof(Normalizer).GetField("_fn", All)!.SetValue(Normalizer, Fn);
            typeof(Normalizer).GetField("_b", All)!.SetValue(Normalizer, new IrBuilder(Fn));
            typeof(Normalizer).GetField("_result", All)!.SetValue(Normalizer, new NormalizeResult());
        }
        public Node Constant(long value, VT type = VT.I64)
        { Node node = Fn.NewNode(Op.Const, type, null); node.Imm = value; return node; }
        public Node Expression(Op op, VT type, params Node[] inputs)
        { Node node = Fn.NewNode(op, type, Loop, inputs); Loop.Nodes.Insert(0, node); return node; }
        public bool Address(out ulong slot)
        {
            object[] args = [Read.In[0], 0UL];
            bool proven = (bool)typeof(Normalizer).GetMethod("ProvenMetadataSlotAddress", All)!.Invoke(Normalizer, args)!;
            slot = (ulong)args[1]; return proven;
        }
        public void Fold()
        {
            typeof(Normalizer).GetMethod("CanonicalizeSlotLoads", All)!.Invoke(Normalizer, null);
            typeof(Normalizer).GetMethod("ApplyReplacements", All)!.Invoke(Normalizer, null);
        }
    }
    private static long UnprovedLeafAllocations(Scene scene)
    {
        scene.Read.In[0] = scene.Fn.NewNode(Op.Param, VT.I64, null);
        for (int i = 0; i < 16; i++) scene.Address(out _);
        long before = GC.GetAllocatedBytesForCurrentThread();
        for (int i = 0; i < 128; i++)
            Check(!scene.Address(out _), "An ordinary unknown pointer never proves a metadata slot");
        return GC.GetAllocatedBytesForCurrentThread() - before;
    }

    private static void ReachabilityCost()
    {
        long small = UnprovedLeafAllocations(new Scene());
        var large = new Scene();
        Block previous = large.Loop;
        for (int i = 0; i < 5000; i++)
        {
            var next = new Block { Id = i + 2, Preds = [previous] };
            previous.Succs.Add(next); large.Fn.Blocks.Add(next); previous = next;
        }
        long big = UnprovedLeafAllocations(large);
        Check(big <= small + 65536, "Plain nonmetadata reads must not allocate a whole CFG per proof");
        Console.WriteLine($"ordinary-load-allocation small={small} large5002Blocks={big} repetitions=128");
        var changing = new Scene();
        Check(changing.Address(out _), "Initial reachable metadata cycle proves");
        changing.Entry.Succs.Clear();
        Check(!changing.Address(out _), "A subsequent proof observes removed reachability");
        changing.Entry.Succs.Add(changing.Loop);
        Check(changing.Address(out _), "A subsequent proof observes restored reachability");
        var reachable = (HashSet<Block>)typeof(Normalizer).GetMethod("ReachableBlocks", All)!.Invoke(large.Normalizer, null)!;
        var cfg = new Cfg(large.Fn);
        Check(large.Fn.Blocks.All(block => reachable.Contains(block) == cfg.IsReachable(block)),
            "Reachability-only traversal agrees with the full CFG over a deep cyclic graph");
    }

    private static void Main()
    {
        ReachabilityCost();
        var good = new Scene();
        Check(good.Address(out ulong slot) && slot == 0x2000, "Mutually recursive grounded phis preserve exact metadata slot");
        good.Fold();
        Check(good.Read.Dead && good.Use.In[1].Op == Op.SlotValue && good.Use.In[1].UImm == 0x2000,
            "Production normalizer canonicalizes the full-width ordinary load");
        Check(good.First.Op == Op.Phi && good.Second.Op == Op.Phi, "Address phis remain untouched");
        var selected = new Scene();
        selected.Read.In[0] = selected.Expression(Op.Select, VT.I64, selected.Constant(1, VT.I1), selected.First, selected.Constant(0x2000));
        Check(selected.Address(out slot) && slot == 0x2000, "Select and grounded cycle agree on one slot");
        selected.Fold(); Check(selected.Read.Dead, "Matching select also canonicalizes");
        Action<Scene>[] bad = [
            s => s.Second.In[0] = s.Constant(0x2008),
            s => { s.First.In = [s.Second, s.Second]; s.Second.In = [s.First, s.First]; },
            s => s.Second.In[0] = s.Expression(Op.Add, VT.I64, s.First, s.Constant(8)),
            s => s.Second.Dead = true,
            s => s.Second.Type = VT.I32,
            s => s.Second.In = [s.First],
            s => s.Loop.Phis.Remove(s.Second),
            s => s.Entry.Succs.Clear(),
            s => s.Loop.Preds = [s.Entry, s.Entry],
            s => s.First.In[0] = s.Constant(0x2001),
            s => s.First.In[0] = s.Constant(0x5000),
            s => { var orphan = s.Fn.NewNode(Op.Phi, VT.I64, s.Loop); orphan.In = [orphan, orphan]; s.Loop.Phis.Add(orphan); s.Second.In[1] = orphan; }
        ];
        foreach (Action<Scene> mutate in bad)
        {
            var s = new Scene(); mutate(s);
            Check(!s.Address(out _), "Conflicting, ungrounded, arithmetic, dead or malformed address graph is rejected");
        }
        foreach (uint word in new uint[] { 0xC8DFFC00, 0xF8408400, 0xA8400000, 0xB9400000 })
        {
            var s = new Scene(word); s.Fold();
            Check(!s.Read.Dead && s.Use.In[1] == s.Read, "Acquire, writeback, LDNP and narrow native access retain original load");
        }
        Console.WriteLine($"METADATA_SLOT_CYCLES_PASS assertions={assertions} grounding identity native-width boundaries");
    }
}
