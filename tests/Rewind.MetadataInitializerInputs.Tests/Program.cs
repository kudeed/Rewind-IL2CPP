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

// Synthetic IR only. No native game input, model construction pipeline, Lift or Recover.
internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private static int assertions;
    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));

    private static int Main(string[] args)
    {
        string group = "metadata-input-shape";
        string? journal = null, report = null;
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            switch (args[i])
            {
                case "--group": group = args[i + 1]; break;
                case "--journal": journal = args[i + 1]; break;
                case "--report": report = args[i + 1]; break;
                default: throw new ArgumentException("Use --group metadata-input-shape|metadata-input-boundaries --journal file --report file");
            }
        }
        if (group is not ("metadata-input-shape" or "metadata-input-boundaries") || journal == null)
            throw new ArgumentException("An explicit supported group and --journal are required.");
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
            try { if (group == "metadata-input-shape") Shapes(); else Boundaries(); }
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
                suite = "metadata-initializer-inputs-r41", identity, identity_key = key, assertions, groups = new[] { row },
                scope = "Only new synthetic input-ABI boundaries and observable-effect equivalence. No historical groups or native recovery."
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
            Sections.Add(new ImageSection("metadata", 0x1800, 0x100, SectionFlags.Read));
            Sections.Add(new ImageSection("bss", 0x1900, 0x100, SectionFlags.Read | SectionFlags.Write | SectionFlags.ZeroFill));
            Sections.Add(new ImageSection("state", 0x1A00, 0x600, SectionFlags.Read | SectionFlags.Write));
            Word(0x1100, 0xF81F0FFE); Word(0x1104, Branch(0x1104, 0x1200, true));
            Word(0x1108, 0xD5033BBF); Word(0x110C, 0xF84107FE); Word(0x1110, 0xD65F03C0);
            Word(0x1140, Branch(0x1140, 0x1200, false));
            Word(0x1200, 0xD65F03C0);
        }
        public void Word(ulong at, uint value) => System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(
            Memory.AsSpan(checked((int)(at - MemoryBase)), 4), value);
        public static uint Branch(ulong at, ulong to, bool link) => (link ? 0x94000000U : 0x14000000U) |
            ((uint)(((long)to - (long)at) >> 2) & 0x03FFFFFFU);
        public void SetArchitecture(CpuArch arch, int pointerSize) { Arch = arch; PointerSize = pointerSize; }
        public void CodeEnd(ulong end) => Sections[0] = new ImageSection("code", 0x1000, end - 0x1000, SectionFlags.Read | SectionFlags.Execute);
        public void NoExecutableCode() => Sections[0] = new ImageSection("code-data", 0x1000, 0x800, SectionFlags.Read);
        public void Truncate(ulong end) => Memory = Memory[..checked((int)(end - MemoryBase))];
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly ProgramAnalysis Analysis;
        public readonly Dictionary<ulong, HelperInfo> HelpersByAddress;
        public Fixture()
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            var model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "MetadataInputFixture", ImageName = "MetadataInputFixture.dll" };
            model.Assemblies = [assembly];
            var owner = new TypeDef { Index = 0, Name = "Owner", Namespace = "Fixture", Assembly = assembly, Token = 0x02000001, Flags = 1 };
            owner.Sig = model.Sigs.TypeDef(owner); model.Types = [owner]; assembly.Types.Add(owner);
            var helpers = new Helpers();
            HelpersByAddress = (Dictionary<ulong, HelperInfo>)typeof(Helpers).GetField("_byAddress", All)!.GetValue(helpers)!;
            HelpersByAddress[0x1100] = new(HelperKind.MetadataInit, 1, false, false, "trusted_one_argument_metadata_wrapper");
            Analysis = new ProgramAnalysis(model, helpers);
            Analysis.Defaults.Slots[0x1800] = owner;
        }
    }

    private static Block Block(Function fn)
    {
        var block = new Block { Id = fn.Blocks.Count, Start = 0x2000 + (ulong)fn.Blocks.Count * 0x100,
            End = 0x2080 + (ulong)fn.Blocks.Count * 0x100 };
        fn.Blocks.Add(block); return block;
    }
    private static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    private static Node Const(Function fn, long value, VT type = VT.I64)
    {
        Node node = fn.NewNode(Op.Const, type, null); node.Imm = value; return node;
    }
    private static Node Append(Function fn, Block block, Op op, VT type, params Node[] inputs)
    {
        Node node = fn.NewNode(op, type, block, inputs); block.Nodes.Add(node); return node;
    }
    private static Node Call(Function fn, Block block, ulong target, Node[] inputs, params ArgSlot[] slots)
    {
        Node node = Append(fn, block, Op.Call, VT.None, inputs);
        node.Aux = new CallInfo { Target = target, Slots = slots.ToList() }; node.Addr = block.Start + 0x40; return node;
    }

    private sealed class Graph
    {
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x2000, End = 0x2400, Regs = RegisterModel.Arm64 };
        public readonly Node Flag, ExternalRead, ForeignCall, ExternalStore, Initializer, Return;
        public readonly Node[] Results;
        public Graph(bool guarded = false, bool observeFlag = false, bool observeExternal = false, bool invalidGuard = false)
        {
            Block entry = Block(Function), body = entry;
            Flag = Append(Function, entry, Op.Load, VT.I8, Const(Function, 0x1900));
            Node flagValue = Append(Function, entry, Op.ZExt, VT.I64, Flag);
            Node capture = flagValue;
            if (guarded)
            {
                Block slow = Block(Function); body = Block(Function);
                Edge(entry, body); Edge(entry, slow); Edge(slow, body);
                Node bits = Append(Function, entry, Op.And, VT.I64, flagValue, Const(Function, 1));
                Node condition = Append(Function, entry, Op.CmpNe, VT.I1, bits, Const(Function, 0));
                Append(Function, entry, Op.Branch, VT.None, condition);
                Call(Function, slow, 0x1100, [Const(Function, 0x1800)], new ArgSlot(ArgSlotKind.IntReg, 0));
                Append(Function, slow, Op.Store, VT.None, Const(Function, 0x1900), Const(Function, invalidGuard ? 2 : 1, VT.I8));
                Append(Function, slow, Op.Jump, VT.None);
                capture = Function.NewNode(Op.Phi, VT.I64, body, flagValue, Const(Function, 1));
                body.Phis.Add(capture);
            }
            ExternalRead = Append(Function, body, Op.Load, VT.I64, Const(Function, 0x1A10));
            ForeignCall = Call(Function, body, 0x1500, []);
            Node foreignResult = Append(Function, body, Op.Proj, VT.I64, ForeignCall);
            foreignResult.Imm = CallResult.IntReturn;
            ExternalStore = Append(Function, body, Op.Store, VT.None, Const(Function, 0x1A00), Const(Function, 37));
            Initializer = Call(Function, body, 0x1140,
                [Const(Function, 0x1800), foreignResult, capture, ExternalRead, Const(Function, 11), Const(Function, 12), Const(Function, 13)],
                new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 8),
                new(ArgSlotKind.IntReg, 7), new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.FloatReg, 31), new(ArgSlotKind.Stack, 0));
            Results = [
                Append(Function, body, Op.Proj, VT.I64, Initializer),
                Append(Function, body, Op.Proj, VT.I64, Initializer),
                Append(Function, body, Op.Proj, VT.F64, Initializer)
            ];
            Results[0].Imm = CallResult.IntReturn; Results[1].Imm = CallResult.IntReturn2; Results[2].Imm = CallResult.FloatLane0;
            var returned = Results.ToList();
            if (observeFlag) returned.Add(flagValue);
            if (observeExternal) returned.Add(ExternalRead);
            Return = Append(Function, body, Op.Return, VT.None, returned.ToArray());
        }
        public IEnumerable<Node> Nodes => Function.Blocks.SelectMany(b => b.Nodes);
        public void Run() => new Normalizer(Fixture.Analysis).Run(Function);
        public void CheckPreservedEffects()
        {
            Check(!Initializer.Dead && Nodes.Contains(Initializer) && Initializer.Op == Op.Call, "The metadata operation itself remains an ordered call");
            Check(((CallInfo)Initializer.Aux!).Target is 0x1140 or 0x1200, "The direct target is retained");
            Check(Nodes.Contains(ForeignCall) && Nodes.Contains(ExternalStore), "Calls and externally observable stores survive unused capture removal");
            Check(Results.All(p => Nodes.Contains(p) && !p.Dead && ReferenceEquals(p.In[0], Initializer)),
                "All integer and floating result projections remain attached to the original call");
            Check(Results.All(p => Return.In.Contains(p)), "No return projection is guessed or replaced");
            Check(Fixture.Analysis.Helpers.At(0x1140) == null && Fixture.Analysis.Helpers.At(0x1200) == null,
                "An input-only proof does not publish a complete helper identity");
        }
    }

    // Execute the fixture's IR with an independent one-input metadata operation. Return registers are
    // deliberately opaque and vary independently: input refinement must not invent any of their values.
    private sealed record Observation(string Returned, string Effects);
    private static Observation Observe(Graph graph, long flag, long seed)
    {
        var values = new Dictionary<Node, long>();
        var memory = new Dictionary<long, long> { [0x1900] = flag, [0x1A10] = seed + 19 };
        var effects = new List<string>();
        var callResults = new Dictionary<Node, long>();
        long Value(Node node) => node.IsConst ? node.Imm : values[node];
        Block current = graph.Function.Entry;
        Block? previous = null;
        for (int step = 0; step < 20; step++)
        {
            int predecessor = previous == null ? -1 : current.Preds.IndexOf(previous);
            var phiValues = current.Phis.ToDictionary(p => p, p => Value(p.In[predecessor]));
            foreach (var pair in phiValues) values[pair.Key] = pair.Value;
            Block? next = null;
            foreach (Node node in current.Nodes)
            {
                switch (node.Op)
                {
                    case Op.Load: values[node] = memory[Value(node.In[0])]; break;
                    case Op.ZExt: values[node] = Value(node.In[0]) & (long)node.In[0].Type.Mask(); break;
                    case Op.And: values[node] = Value(node.In[0]) & Value(node.In[1]); break;
                    case Op.CmpNe: values[node] = Value(node.In[0]) != Value(node.In[1]) ? 1 : 0; break;
                    case Op.Store:
                    {
                        long address = Value(node.In[0]), data = Value(node.In[1]); memory[address] = data;
                        if (address != 0x1900) effects.Add($"store:{address:X}:{data}");
                        break;
                    }
                    case Op.Call:
                    {
                        var info = (CallInfo)node.Aux!;
                        if (info.Target == 0x1100) break; // initialized metadata is implicit in the managed model
                        if (info.Target == 0x1500) { effects.Add("foreign"); callResults[node] = seed - 17; break; }
                        if (info.Target is not (0x1140 or 0x1200)) throw new InvalidOperationException("Unexpected fixture call");
                        long argument = Value(Normalizer.IntArg(node, 0)!);
                        effects.Add($"metadata:{argument:X}"); callResults[node] = seed + argument;
                        break;
                    }
                    case Op.Proj: values[node] = callResults[node.In[0]] + node.Imm * 101; break;
                    case Op.Branch: next = current.Succs[Value(node.In[0]) != 0 ? 0 : 1]; break;
                    case Op.Jump: next = current.Succs.Single(); break;
                    case Op.Return: return new Observation(string.Join(",", node.In.Select(Value)), string.Join("|", effects));
                    default: throw new InvalidOperationException("Unexpected fixture op " + node.Op);
                }
            }
            previous = current; current = next ?? throw new InvalidOperationException("Missing fixture successor");
        }
        throw new InvalidOperationException("Fixture did not terminate");
    }

    private static void Shapes()
    {
        foreach (bool guarded in new[] { false, true })
        foreach (ulong target in new[] { 0x1140UL, 0x1200UL })
        {
            var graph = new Graph(guarded); ((CallInfo)graph.Initializer.Aux!).Target = target;
            var before = (from flag in new long[] { 0, 1 } from seed in new long[] { -11, 0, 4097 }
                          select (flag, seed, observation: Observe(graph, flag, seed))).ToArray();
            graph.Run();
            Check(graph.Initializer.In.Length == 1 && ((CallInfo)graph.Initializer.Aux!).Slots.SequenceEqual(
                new[] { new ArgSlot(ArgSlotKind.IntReg, 0) }), "An exact core or single B alias keeps only its real input");
            Check(!graph.Nodes.Contains(graph.Flag), "An unobserved flag dies through ordinary DCE after fake r8 capture removal");
            Check(!graph.Nodes.Contains(graph.ExternalRead), "A read used only by a proven nonargument no longer keeps a false dependency");
            graph.CheckPreservedEffects();
            foreach (var row in before) Check(Observe(graph, row.flag, row.seed) == row.observation,
                "Return registers and ordered observable effects agree before/after for both flag states");
            graph.Run();
            Check(graph.Initializer.In.Length == 1 && graph.Results.All(p => !p.Dead), "Input refinement is idempotent");
        }

        var reordered = new Graph();
        CallInfo reorderedInfo = (CallInfo)reordered.Initializer.Aux!;
        Array.Reverse(reordered.Initializer.In); reorderedInfo.Slots.Reverse();
        reordered.Run();
        Check(reordered.Initializer.In.Single().IsConstValue(0x1800), "The r0 slot, rather than input position zero, chooses the real input");

        var observed = new Graph(guarded: true, observeFlag: true, observeExternal: true);
        var observedBefore = Observe(observed, 0, 123); observed.Run();
        Check(observed.Nodes.Contains(observed.Flag) && observed.Nodes.Contains(observed.ExternalRead),
            "Independent observable users retain both the guard byte and a foreign memory read");
        Check(Observe(observed, 0, 123) == observedBefore, "Observable byte and external read values are not replaced with initialized constants");
        observed.CheckPreservedEffects();

        var invalidGuard = new Graph(guarded: true, invalidGuard: true);
        invalidGuard.Run();
        Check(invalidGuard.Initializer.In.Length == 1 && invalidGuard.Nodes.Contains(invalidGuard.Flag),
            "Input ABI proof alone cannot erase an unproved initialization condition");
        Check(invalidGuard.Nodes.Any(n => n.Op == Op.Branch), "A flag set to two retains its conditional control flow");

        var mappedPointer = new Graph();
        Node argument = mappedPointer.Function.NewNode(Op.Add, VT.I64, null, Const(mappedPointer.Function, 0x17F8), Const(mappedPointer.Function, 8));
        mappedPointer.Initializer.In[0] = argument; mappedPointer.Run();
        Check(mappedPointer.Initializer.In.Length == 1, "An invariant computed metadata slot is accepted without address hardcoding");
    }

    private static void Boundaries()
    {
        void Reject(Action<Graph> change, string why)
        {
            var graph = new Graph(); change(graph);
            Node[] inputs = graph.Initializer.In.ToArray();
            ArgSlot[] slots = ((CallInfo)graph.Initializer.Aux!).Slots.ToArray();
            graph.Run();
            Check(graph.Initializer.In.SequenceEqual(inputs) && ((CallInfo)graph.Initializer.Aux!).Slots.SequenceEqual(slots), why);
            Check(graph.Nodes.Contains(graph.Flag), "Rejected proof must preserve the captured flag dependency: " + why);
        }
        Reject(g => g.Fixture.HelpersByAddress.Clear(), "No trusted wrapper means no inferred input ABI");
        foreach (ulong instruction in new[] { 0x1100UL, 0x1104UL, 0x1108UL, 0x110CUL, 0x1110UL })
            Reject(g => g.Fixture.Image.Word(instruction, 0xD503201F), "Every LR save/call/barrier/LR restore/return word is required");
        Reject(g => g.Fixture.Image.Word(0x1104, Image.Branch(0x1104, 0x1200, false)), "The wrapper must call and resume for its exact epilogue");
        Reject(g => g.Fixture.Image.Word(0x1108, 0xD5033ABF), "A different barrier is not the trusted wrapper shape");
        Reject(g => g.Fixture.Image.Word(0x110C, 0xF84107FD), "Restoring another register does not establish the LR-preserving wrapper");
        Reject(g => g.Fixture.Image.Word(0x1140, Image.Branch(0x1140, 0x1200, true)), "A BL is not a unique tail transfer");
        Reject(g => g.Fixture.Image.Word(0x1140, 0xD61F0000), "An indirect transfer cannot identify a unique core");
        Reject(g => g.Fixture.Image.Word(0x1140, 0xD503201F), "A nonbranch prefix is not accepted by proximity");
        Reject(g => g.Fixture.Image.Word(0x1140, Image.Branch(0x1140, 0x1240, false)), "A branch to another core is insufficient");
        Reject(g => { g.Fixture.Image.Word(0x1140, Image.Branch(0x1140, 0x1240, false)); g.Fixture.Image.Word(0x1240, Image.Branch(0x1240, 0x1200, false)); },
            "Multiple tail hops are outside this bounded proof");
        Reject(g => g.Fixture.Image.Word(0x1104, Image.Branch(0x1104, 0x2100, true)), "An unmapped core is rejected");
        Reject(g => g.Fixture.Image.NoExecutableCode(), "Mapped data cannot stand in for executable wrapper code");
        Reject(g => g.Fixture.Image.CodeEnd(0x1110), "The exact wrapper cannot cross the executable section end");
        Reject(g => g.Fixture.Image.Truncate(0x1110), "A truncated mapped wrapper cannot establish an ABI");
        Reject(g => g.Fixture.Image.SetArchitecture(CpuArch.X64, 8), "The ARM64 proof does not apply to another architecture");
        Reject(g => g.Fixture.Image.SetArchitecture(CpuArch.Arm64, 4), "The proof requires the 64-bit pointer ABI");

        Reject(g => g.Fixture.HelpersByAddress[0x1100] = g.Fixture.HelpersByAddress[0x1100] with { IntArgs = 2 },
            "A wrapper with a second true integer input cannot justify dropping r1");
        Reject(g => g.Fixture.HelpersByAddress[0x1100] = g.Fixture.HelpersByAddress[0x1100] with { FloatArgs = 1 },
            "A wrapper with a true floating argument cannot justify dropping vector captures");
        Reject(g => g.Fixture.HelpersByAddress[0x1100] = g.Fixture.HelpersByAddress[0x1100] with { BufferFirst = true },
            "An implicit result buffer is an additional true input");
        Reject(g => g.Fixture.HelpersByAddress[0x1100] = g.Fixture.HelpersByAddress[0x1100] with { ReturnsValue = true },
            "Only the exact trusted void wrapper signature is used");
        Reject(g => g.Fixture.HelpersByAddress[0x1100] = g.Fixture.HelpersByAddress[0x1100] with { NoReturn = true },
            "A no-return wrapper is incompatible with the shape");
        Reject(g => g.Fixture.HelpersByAddress[0x1100] = g.Fixture.HelpersByAddress[0x1100] with { Kind = HelperKind.ObjectNew },
            "An unrelated known one-argument routine cannot prove metadata inputs");
        Reject(g => g.Fixture.HelpersByAddress[0x1200] = new(HelperKind.MetadataInitInline, 2, false, true, "conflicting_core"),
            "Conflicting core input signatures are rejected");
        Reject(g => g.Fixture.HelpersByAddress[0x1140] = new(HelperKind.ObjectNew, 1, false, true, "other_known_role"),
            "A target's existing classification is not overridden");

        Reject(g => ((CallInfo)g.Initializer.Aux!).Indirect = true, "An indirect call is not proven by its Target field");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Intrinsic = "opaque", "An intrinsic is not this ABI");
        Reject(g => ((CallInfo)g.Initializer.Aux!).NoReturn = true, "A contradictory no-return call remains unchanged");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Target = 0x1141, "Unaligned targets are rejected");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots.Add(new(ArgSlotKind.Stack, 1)), "Mismatched slot/input arrays are rejected");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots[1] = new(ArgSlotKind.IntReg, 0), "Duplicate r0 captures are ambiguous");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots[0] = new(ArgSlotKind.IntReg, 2), "A missing r0 input is not guessed");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots[1] = new(ArgSlotKind.CheckedReceiver, 0), "Receiver proof evidence is not an expendable ABI capture");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots[1] = new(ArgSlotKind.Target, 0), "Additional target evidence is preserved");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots[1] = new(ArgSlotKind.IntReg, 9), "Unrecognized integer capture ranges are rejected");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots[1] = new(ArgSlotKind.FloatReg, 32), "Unrecognized floating capture ranges are rejected");
        Reject(g => ((CallInfo)g.Initializer.Aux!).Slots[1] = new(ArgSlotKind.Stack, -1), "A negative stack capture is not an outgoing argument");
        Reject(g => g.Initializer.In[0] = Const(g.Function, 0x1850), "An arbitrary address is not evidence of a metadata operation");
        Reject(g => g.Initializer.In[0] = Const(g.Function, 0x1800, VT.I32), "A truncated pointer cannot establish this 64-bit ABI");
        Reject(g => g.Initializer.In[0] = g.ExternalRead, "A mutable memory value is not an invariant metadata slot address");
    }
}
