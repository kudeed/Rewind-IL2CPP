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

// Synthetic CFG and metadata fixtures only. This executable never lifts or recovers native methods.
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
                default: throw new ArgumentException("Use --group metadata-ready-bridges|merged-metadata-ready-bridges|metadata-ready-width-bridges --journal file.jsonl --report file.json");
            }
        }
        if (group is not ("metadata-ready-bridges" or "merged-metadata-ready-bridges" or "metadata-ready-width-bridges") ||
            journal == null || report == null)
            throw new ArgumentException("One explicit group, journal and new report path are required.");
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
            try
            {
                if (group == "metadata-ready-width-bridges") { WidthPaths(false); WidthPaths(true); }
                else ReadyPaths(group == "merged-metadata-ready-bridges");
            }
            catch (Exception exception) { error = exception.ToString(); }
        var result = new
        {
            identity_key = key, group, status = priorPass ? "skip-pass" : error == null ? "pass" : "fail",
            assertions, error, utc = DateTime.UtcNow.ToString("O")
        };
        string json = JsonSerializer.Serialize(result);
        File.AppendAllText(journal, json + Environment.NewLine);
        Console.WriteLine(json);
        using (var stream = new FileStream(report, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            JsonSerializer.Serialize(stream, new
            {
                suite = "class-metadata-ready-paths", identity, identity_key = key, assertions,
                groups = new[] { result },
                scope = "Dedicated ready-edge bridges, exact retained width pair, original phi values and helper/path boundaries; no native recovery."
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
        public void Word(ulong address, uint opcode) =>
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(address - MemoryBase), 4), opcode);
    }

    private sealed class Fixture
    {
        public readonly Image Image = new();
        public readonly ProgramAnalysis Analysis;
        public readonly TypeDef Owner, Other;
        public readonly Helpers Helpers = new();
        public Fixture()
        {
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Instance, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Instance, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            var model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "ReadyPathFixture", ImageName = "ReadyPathFixture.dll" };
            Owner = new TypeDef { Index = 0, Name = "Owner", Namespace = "Fixture", Assembly = assembly, Token = 0x02000001, Flags = 1 };
            Other = new TypeDef { Index = 1, Name = "Other", Namespace = "Fixture", Assembly = assembly, Token = 0x02000002, Flags = 1 };
            Owner.Sig = model.Sigs.TypeDef(Owner); Other.Sig = model.Sigs.TypeDef(Other);
            model.Assemblies = [assembly]; model.Types = [Owner, Other]; assembly.Types.AddRange([Owner, Other]);
            Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "known_class_init_slow"));
            Analysis = new ProgramAnalysis(model, Helpers);
            Analysis.Defaults.Slots[0x5000] = Owner; Analysis.Defaults.Slots[0x5010] = Other;
        }
    }

    private static Block NewBlock(Function function)
    {
        var block = new Block
        {
            Id = function.Blocks.Count, Start = 0x1000 + (ulong)function.Blocks.Count * 0x80,
            End = 0x1080 + (ulong)function.Blocks.Count * 0x80
        };
        function.Blocks.Add(block);
        return block;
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
        public readonly Fixture Fixture = new();
        public readonly Function Function = new() { Address = 0x1000, End = 0x5000, Regs = RegisterModel.Arm64 };
        public readonly Block Entry, Guard, Slow, Join;
        public readonly List<Block> Bridges = [];
        public readonly List<Node> Flags = [], FlagAddresses = [];
        public readonly Node Klass, FastValue, Reload, Initialize, Branch, Condition, Mask, Merge, SideUse;
        public readonly bool Merged, Nonzero;
        private ulong nextLoad = 0x1100;

        public Graph(bool merged, int bridges = 1, bool nonzero = true)
        {
            Merged = merged; Nonzero = nonzero;
            Entry = NewBlock(Function);
            Block? left = null, right = null;
            if (merged)
            {
                left = NewBlock(Function); right = NewBlock(Function); Guard = NewBlock(Function);
            }
            else Guard = Entry;
            Slow = NewBlock(Function);
            for (int i = 0; i < bridges; i++) Bridges.Add(NewBlock(Function));
            Join = NewBlock(Function);

            Klass = Load(Entry, VT.I64, Constant(Function, 0x5000));
            Node ordinary = Parameter(Function, 0);
            FastValue = Load(Entry, VT.I64, ordinary);
            Node packed;
            if (merged)
            {
                Append(Function, Entry, Op.Branch, VT.None, Parameter(Function, 1, VT.I1));
                Edge(Entry, left!); Edge(Entry, right!);
                Node first = Flag(left!), second = Flag(right!);
                Append(Function, left!, Op.Jump, VT.None); Append(Function, right!, Op.Jump, VT.None);
                Edge(left!, Guard); Edge(right!, Guard);
                packed = Function.NewNode(Op.Phi, VT.I16, Guard, first, second); Guard.Phis.Add(packed);
            }
            else packed = Flag(Guard);
            Node wide = Append(Function, Guard, Op.ZExt, VT.I32, packed);
            Mask = Append(Function, Guard, Op.And, VT.I32, wide, Constant(Function, 1, VT.I32));
            Condition = Append(Function, Guard, nonzero ? Op.CmpNe : Op.CmpEq, VT.I1, Mask, Constant(Function, 0, VT.I32));
            Branch = Append(Function, Guard, Op.Branch, VT.None, Condition);
            Block fast = Bridges.Count == 0 ? Join : Bridges[0];
            if (nonzero) { Edge(Guard, fast); Edge(Guard, Slow); }
            else { Edge(Guard, Slow); Edge(Guard, fast); }

            Initialize = Append(Function, Slow, Op.Call, VT.None, Klass);
            Initialize.Aux = new CallInfo { Target = 0x1400, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Reload = Load(Slow, VT.I64, ordinary);
            Append(Function, Slow, Op.Jump, VT.None); Edge(Slow, Join);
            for (int i = 0; i < Bridges.Count; i++)
            {
                Append(Function, Bridges[i], Op.Jump, VT.None);
                Edge(Bridges[i], i + 1 == Bridges.Count ? Join : Bridges[i + 1]);
            }

            Merge = Function.NewNode(Op.Phi, VT.I64, Join,
                Join.Preds.Select(p => ReferenceEquals(p, Slow) ? Reload : FastValue).ToArray());
            Join.Phis.Add(Merge);
            SideUse = Append(Function, Join, Op.Select, VT.I64, Condition, Constant(Function, 3), Constant(Function, 7));
            Append(Function, Join, Op.Return, VT.None, Merge);
        }

        private Node Flag(Block block)
        {
            Node address = Append(Function, block, Op.Add, VT.I64, Klass, Constant(Function, Fixture.Analysis.Klass.Bitflags));
            FlagAddresses.Add(address);
            Node load = Load(block, VT.I16, address); Flags.Add(load); return load;
        }
        public Node Load(Block block, VT type, Node address)
        {
            Node load = Append(Function, block, Op.Load, type, address);
            load.Addr = nextLoad; nextLoad += 4;
            Fixture.Image.Word(load.Addr, type == VT.I16 ? 0x79400000U : 0xF9400000U);
            return load;
        }
        public Node BeforeJump(Block block, Op op, VT type, params Node[] inputs)
        {
            Node node = Function.NewNode(op, type, block, inputs);
            block.Nodes.Insert(block.Nodes.Count - 1, node); return node;
        }
        public Node OtherKlass()
        {
            Node load = Function.NewNode(Op.Load, VT.I64, Entry, Constant(Function, 0x5010));
            load.Addr = nextLoad; nextLoad += 4; Fixture.Image.Word(load.Addr, 0xF9400000U);
            Entry.Nodes.Insert(0, load); return load;
        }
        public void Run()
        {
            var normalizer = new Normalizer(Fixture.Analysis);
            typeof(Normalizer).GetField("_fn", Instance)!.SetValue(normalizer, Function);
            typeof(Normalizer).GetField("_b", Instance)!.SetValue(normalizer, new IrBuilder(Function));
            typeof(Normalizer).GetField("_result", Instance)!.SetValue(normalizer, new NormalizeResult());
            typeof(Normalizer).GetMethod(Merged ? "NormalizeMergedClassMetadataGuards" : "NormalizeInitializationGuards",
                Instance)!.Invoke(normalizer, null);
        }
        public bool Folded => Branch.In[0].IsConstValue(Nonzero ? 1 : 0);
    }

    private static void Accepted(Graph graph, string why)
    {
        Node[] inputs = (Node[])graph.Merge.In.Clone();
        Block[] predecessors = graph.Join.Preds.ToArray(), successors = graph.Guard.Succs.ToArray();
        graph.Run();
        Check(graph.Folded, why);
        Check(graph.Merge.In.SequenceEqual(inputs) && graph.Join.Preds.SequenceEqual(predecessors),
            "The proof keeps the original fast and slow phi inputs and predecessor order");
        Check(graph.Guard.Succs.SequenceEqual(successors), "The guard keeps its original successor edges");
        Check(!graph.Reload.Dead && graph.Slow.Nodes.Contains(graph.Reload) && !ReferenceEquals(graph.FastValue, graph.Reload),
            "An ordinary slow reload is neither forwarded nor substituted for the fast captured value");
        Check(graph.Flags.All(flag => !flag.Dead) && ReferenceEquals(graph.SideUse.In[0], graph.Condition),
            "Other consumers keep the packed flags and the original condition");
        Check(!graph.Initialize.Dead, "This path proof does not itself remove or execute the initializer");
    }

    private static (Node Narrow, Node Wide) WidthBridge(Graph graph, Node? source = null, Block? at = null)
    {
        Block bridge = at ?? graph.Bridges[^1];
        Node narrow = graph.BeforeJump(bridge, Op.Trunc, VT.I32, source ?? graph.FastValue);
        Node wide = graph.BeforeJump(bridge, Op.ZExt, VT.I64, narrow);
        graph.Merge.In[graph.Join.Preds.IndexOf(graph.Bridges[^1])] = wide;
        return (narrow, wide);
    }

    private static void WidthPaths(bool merged)
    {
        void AcceptWidth(Graph graph, Node? input, string why)
        {
            var pair = WidthBridge(graph, input);
            Node original = pair.Narrow.In[0];
            Accepted(graph, why);
            Check(!pair.Narrow.Dead && !pair.Wide.Dead &&
                graph.Bridges[^1].Nodes.Contains(pair.Narrow) && graph.Bridges[^1].Nodes.Contains(pair.Wide),
                "Both original width-conversion nodes remain on the original ready route");
            Check(ReferenceEquals(pair.Narrow.In[0], original) && ReferenceEquals(pair.Wide.In[0], pair.Narrow) &&
                ReferenceEquals(graph.Merge.In[graph.Join.Preds.IndexOf(graph.Bridges[^1])], pair.Wide),
                "The truncation and zero extension are not replaced with their potentially different full-width source");
        }
        AcceptWidth(new Graph(merged), null, "An exact retained truncation/zero-extension bridge is proved");
        AcceptWidth(new Graph(merged, nonzero: false), null, "Both original guard polarities retain the same conversion route");
        AcceptWidth(new Graph(merged, bridges: 8), null, "The final width pair can follow bounded dedicated jump bridges");
        var constant = new Graph(merged);
        AcceptWidth(constant, Constant(constant.Function, unchecked((long)0xFFFFFFFF80000000UL)),
            "High bits are intentionally truncated; the original pair is retained even when it cannot equal its source");
        var parameter = new Graph(merged);
        AcceptWidth(parameter, Parameter(parameter.Function, 6), "A canonical entry value is available before the bridge");
        if (merged)
        {
            var phiGraph = new Graph(true);
            Node phi = phiGraph.Function.NewNode(Op.Phi, VT.I64, phiGraph.Guard,
                phiGraph.Guard.Preds.Select(_ => phiGraph.FastValue).ToArray());
            phiGraph.Guard.Phis.Add(phi);
            AcceptWidth(phiGraph, phi, "A full-width phi in a dominating block is an available existing SSA value");
        }

        void Reject(Action<Graph, Node, Node> change, string why, int bridges = 1)
        {
            var graph = new Graph(merged, bridges);
            var pair = WidthBridge(graph);
            change(graph, pair.Narrow, pair.Wide);
            Node condition = graph.Branch.In[0];
            graph.Run();
            Check(!graph.Folded && ReferenceEquals(graph.Branch.In[0], condition), why);
        }
        Reject((g, n, w) => { }, "Nine ready bridges remain outside the bounded proof", bridges: 9);
        Reject((g, n, w) => w.Op = Op.SExt, "A sign extension is not this exact zero-extension bridge");
        Reject((g, n, w) => n.Type = VT.I16, "A different truncation width remains unproved");
        Reject((g, n, w) => w.Type = VT.I32, "The final value must retain its original full width");
        Reject((g, n, w) => n.In[0] = Constant(g.Function, 3, VT.I32), "The source width is exact");
        Reject((g, n, w) => w.In[0] = Constant(g.Function, 3, VT.I32), "Two independent conversions are not a pair");
        Reject((g, n, w) => n.Aux = new object(), "An annotated conversion is not silently generalized");
        Reject((g, n, w) => w.Aux = new object(), "The extension must have no additional semantics");
        Reject((g, n, w) => n.Block = g.Guard, "The truncation must belong to its actual bridge");
        Reject((g, n, w) => w.Block = g.Join, "The extension must belong to its actual bridge");
        Reject((g, n, w) => n.Dead = true, "A removed definition cannot supply a live extension");
        Reject((g, n, w) =>
        {
            Block bridge = g.Bridges[^1]; bridge.Nodes.Remove(w); bridge.Nodes.Insert(0, w);
        }, "The source conversion must precede its user in the original block");
        Reject((g, n, w) => g.BeforeJump(g.Bridges[^1], Op.Add, VT.I64, w, Constant(g.Function, 1)),
            "No additional pure arithmetic is admitted");
        Reject((g, n, w) => g.BeforeJump(g.Bridges[^1], Op.Load, VT.I64, Parameter(g.Function, 5)),
            "An additional read is not part of a conversion bridge");
        Reject((g, n, w) => g.BeforeJump(g.Bridges[^1], Op.Call, VT.None).Aux = new CallInfo { Target = 0x1500 },
            "An additional call is never hidden by width normalization");
        Reject((g, n, w) => g.BeforeJump(g.Join, Op.ZExt, VT.I64, n),
            "The intermediate truncation has no second user");
        Reject((g, n, w) => g.BeforeJump(g.Join, Op.Add, VT.I64, w, Constant(g.Function, 1)),
            "The full-width result is carried only by its original join edge");
        Reject((g, n, w) =>
        {
            g.Merge.In[g.Join.Preds.IndexOf(g.Bridges[^1])] = g.FastValue;
            g.Merge.In[g.Join.Preds.IndexOf(g.Slow)] = w;
        }, "A phi input from the opposite predecessor does not prove a ready-edge value");
        Reject((g, n, w) => g.Merge.In[g.Join.Preds.IndexOf(g.Bridges[^1])] = g.FastValue,
            "An unrelated unused width pair does not widen the bridge allowance");
        Reject((g, n, w) => g.Merge.In = [w], "The receiving phi must match both original predecessors");
        Reject((g, n, w) => g.Merge.In[g.Join.Preds.IndexOf(g.Slow)] = Constant(g.Function, 1, VT.I32),
            "Every receiving phi input remains full width");
        Reject((g, n, w) => n.In[0] = g.Reload, "A slow-only definition cannot supply the ready arm");
        Reject((g, n, w) => n.In[0] = w, "A same-block cyclic value is unavailable before the bridge");
        Reject((g, n, w) => n.In[0].Dead = true, "A removed earlier definition is not available");
        Reject((g, n, w) => n.In[0] = g.Function.NewNode(Op.Param, VT.I64, null),
            "A detached noncanonical parameter is not an entry value");
        Reject((g, n, w) => n.In[0] = g.Function.NewNode(Op.Add, VT.I64, null,
            Constant(g.Function, 1), Constant(g.Function, 2)), "A detached computed value is not an existing SSA definition");
        Reject((g, n, w) =>
        {
            Block source = NewBlock(g.Function);
            Node value = Append(g.Function, source, Op.Add, VT.I64, Constant(g.Function, 1), Constant(g.Function, 2));
            Append(g.Function, source, Op.Return, VT.None, value); n.In[0] = value;
        }, "An unreachable definition cannot supply the ready edge");
        if (merged)
        {
            Reject((g, n, w) =>
            {
                Node phi = g.Function.NewNode(Op.Phi, VT.I64, g.Guard, g.FastValue);
                g.Guard.Phis.Add(phi); n.In[0] = phi;
            }, "A dominating phi still needs the full predecessor arity");
            Reject((g, n, w) =>
            {
                Node phi = g.Function.NewNode(Op.Phi, VT.I64, g.Guard, g.FastValue, Constant(g.Function, 1, VT.I32));
                g.Guard.Phis.Add(phi); n.In[0] = phi;
            }, "A dominating phi still needs full-width incoming values");
        }

        var intermediate = new Graph(merged, bridges: 2);
        WidthBridge(intermediate, at: intermediate.Bridges[0]);
        intermediate.Run();
        Check(!intermediate.Folded, "The width pair must feed its immediate original join, not cross another bridge");
    }

    private static void ReadyPaths(bool merged)
    {
        foreach (int bridges in new[] { 0, 1, 3, 8 })
            Accepted(new Graph(merged, bridges), "The exact ready path reaches its join through a bounded pure jump chain");
        Accepted(new Graph(merged, nonzero: false), "An equality test keeps the original opposite ready edge");
        var dead = new Graph(merged);
        dead.BeforeJump(dead.Bridges[0], Op.Add, VT.I64, Constant(dead.Function, 1), Constant(dead.Function, 2)).Dead = true;
        Accepted(dead, "An already-dead instruction is not a live effect or value in the bridge");

        void Reject(Action<Graph> change, string why, int bridges = 1)
        {
            var graph = new Graph(merged, bridges);
            change(graph);
            Node condition = graph.Branch.In[0];
            graph.Run();
            Check(!graph.Folded && ReferenceEquals(graph.Branch.In[0], condition), why);
        }

        Reject(_ => { }, "The ready bridge traversal has a finite bound", bridges: 9);
        Reject(g => g.BeforeJump(g.Bridges[0], Op.Load, VT.I64, Parameter(g.Function, 5)),
            "A read on the ready arm is not a pure jump bridge");
        Reject(g => g.BeforeJump(g.Bridges[0], Op.Store, VT.None, Parameter(g.Function, 5), Constant(g.Function, 1)),
            "A store on the ready arm is not discarded");
        Reject(g => g.BeforeJump(g.Bridges[0], Op.Call, VT.None).Aux = new CallInfo { Target = 0x1500 },
            "A call on the ready arm is not discarded");
        Reject(g => g.BeforeJump(g.Bridges[0], Op.Add, VT.I64, Constant(g.Function, 1), Constant(g.Function, 2)),
            "A live computed value is outside the pure jump bridge proof");
        Reject(g =>
        {
            Block bridge = g.Bridges[0];
            Node phi = g.Function.NewNode(Op.Phi, VT.I64, bridge, g.FastValue); bridge.Phis.Add(phi);
        }, "A bridge with its own phi is not silently bypassed");
        Reject(g =>
        {
            Block side = NewBlock(g.Function); Append(g.Function, side, Op.Jump, VT.None); Edge(side, g.Bridges[0]);
        }, "A ready bridge with another entrance is not owned by this guard");
        Reject(g => g.Bridges[0].Scope = 0, "The ready path cannot cross into a protected region or handler");
        Reject(g => g.Join.Scope = 1, "The join cannot cross an exception scope");
        Reject(g =>
        {
            g.Bridges[0].Terminator!.Op = Op.Branch;
            g.Bridges[0].Terminator!.In = [Constant(g.Function, 1, VT.I1)];
            Edge(g.Bridges[0], g.Slow);
        }, "A conditional ready path is not a jump bridge");
        Reject(g => g.Bridges[0].Terminator!.In = [Constant(g.Function, 0)],
            "A malformed jump with operands is not admitted");
        Reject(g =>
        {
            Block bridge = g.Bridges[0]; bridge.Succs[0] = bridge;
            g.Join.Preds.Remove(bridge); bridge.Preds.Add(bridge);
        }, "A ready-arm cycle does not prove a normal join");
        Reject(g =>
        {
            Block side = NewBlock(g.Function); Append(g.Function, side, Op.Jump, VT.None); Edge(side, g.Join);
        }, "An unrelated third incoming edge prevents joining the two proved paths");
        Reject(g => g.Join.Preds.Add(g.Join.Preds[0]), "Duplicate join predecessor entries are not accepted");
        Reject(g => g.Merge.In = [g.FastValue], "Every join phi must match the two original edges");
        Reject(g => g.Merge.In[0] = Constant(g.Function, 3, VT.I32), "Join phi inputs must keep their exact width");
        Reject(g => g.Merge.Block = g.Guard, "A phi attached to another block does not establish this join");

        Reject(g => g.Slow.Scope = 0, "The slow path cannot cross an exception scope");
        Reject(g =>
        {
            Block side = NewBlock(g.Function); Append(g.Function, side, Op.Jump, VT.None); Edge(side, g.Slow);
        }, "The slow path must have the original unique entry");
        Reject(g =>
        {
            g.Slow.Terminator!.Op = Op.Branch; g.Slow.Terminator!.In = [Constant(g.Function, 1, VT.I1)];
            Block side = NewBlock(g.Function); Append(g.Function, side, Op.Return, VT.None); Edge(g.Slow, side);
        }, "A conditional slow exit after reloading ordinary state stays unproved");
        Reject(g => g.BeforeJump(g.Slow, Op.Store, VT.None, Parameter(g.Function, 5), Constant(g.Function, 1)),
            "An ordinary store after the initializer must not be skipped");
        Reject(g => g.BeforeJump(g.Slow, Op.Call, VT.None).Aux = new CallInfo { Target = 0x1500 },
            "An additional unknown call must not be skipped");
        Reject(g =>
        {
            Node call = g.BeforeJump(g.Slow, Op.Call, VT.None, g.Klass);
            call.Aux = new CallInfo { Target = 0x1400, Slots = [new(ArgSlotKind.IntReg, 0)] };
        }, "Two metadata helpers are not the exact single-initializer path");
        Reject(g =>
        {
            g.Slow.Nodes.Remove(g.Reload); g.Slow.Nodes.Insert(0, g.Reload);
        }, "An ordinary read before initialization is outside the reload proof");
        Reject(g => ((CallInfo)g.Initialize.Aux!).Target = 0x1500, "An unidentified helper cannot prove readiness");
        Reject(g => ((CallInfo)g.Initialize.Aux!).NoReturn = true, "A nonreturning call cannot be a ready initializer");
        Reject(g => g.Fixture.Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInit, 1, false, false, "cctor")),
            "A class-constructor trigger is not a metadata-ready projection");
        Reject(g => g.Fixture.Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInitSlow, 2, false, true, "wrong_abi")),
            "The initializer must retain the exact one-argument ABI");
        Reject(g => g.Fixture.Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "wrong_float_abi") { FloatArgs = 1 }),
            "Additional floating arguments are not silently ignored");
        Reject(g => g.Fixture.Helpers.Add(0x1400, new HelperInfo(HelperKind.ClassInitSlow, 1, false, false, "no_result")),
            "The initializer must have the expected metadata return contract");
        Reject(g => g.Initialize.In[0] = g.OtherKlass(), "The helper must initialize the same independently named class");
        Reject(g =>
        {
            Node unknown = Parameter(g.Function, 6);
            foreach (Node address in g.FlagAddresses) address.In[0] = unknown;
            g.Initialize.In[0] = unknown;
        }, "Matching an arbitrary pointer does not establish loaded CLR metadata");
        Reject(g => g.Mask.In[1] = Constant(g.Function, 2, VT.I32),
            "Another bit of the packed class flags does not mean initialized-and-no-error");
        Reject(g =>
        {
            foreach (Node address in g.FlagAddresses)
                address.In[1] = Constant(g.Function, g.Fixture.Analysis.Klass.Bitflags + 1);
        }, "A neighboring field does not prove class readiness");
        if (merged)
        {
            Reject(g => g.Fixture.Image.Word(g.Reload.Addr, 0xC8DFFC00U),
                "A slow acquire load is not treated as an ordinary table reload");
            Reject(g => g.FlagAddresses[1].In[0] = g.OtherKlass(),
                "Every packed-flag phi input must name the same loaded class");
            Reject(g => g.Function.TryRegions.Add(new TryRegionInfo { Index = 0 }),
                "The merged readiness pass retains its existing exclusion of exceptional graphs");
        }
    }
}
