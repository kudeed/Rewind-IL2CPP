using System.Collections;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private const ulong BoxTarget = 0x7777;
    private static int assertions;
    private static void Check(bool ok, string why) { assertions++; if (!ok) throw new InvalidOperationException(why); }
    private static bool Known(ulong slot) => slot is >= 0x8000 and < 0x9000;
    private static bool Run(Function fn, Func<ulong, bool>? closed = null) =>
        ClassMerges.Run(fn, Known, null, closed ?? Known);
    private static Node Constant(Function fn, long value, VT type = VT.I64) { var n = fn.NewNode(Op.Const, type, null); n.Imm = value; return n; }
    private static Node Slot(Function fn, int index) { var n = fn.NewNode(Op.SlotValue, VT.I64, null); n.Imm = 0x8000 + index * 8; return n; }
    private static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    private static void Jump(Function fn, Block block) => block.Nodes.Add(fn.NewNode(Op.Jump, VT.None, block));
    private static Node Phi(Function fn, Block block, params Node[] inputs)
    { Node n = fn.NewNode(Op.Phi, VT.I64, block, inputs); block.Phis.Add(n); return n; }
    private static Node Call(Function fn, Block block, params Node[] inputs)
    {
        Node n = fn.NewNode(Op.Call, VT.None, block, inputs);
        n.Addr = block.Start + 4;
        n.Aux = new CallInfo { Target = BoxTarget, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        block.Nodes.Add(n); return n;
    }

    private sealed class Fixture
    {
        public readonly Function Function = new() { Address = 0x1000, End = 0x5000, Regs = RegisterModel.Arm64 };
        public readonly Block Entry, Join, Exit;
        public readonly List<Block> Leaves = [];
        public readonly Node ClassPhi, Box, Result, ReturnPhi;
        public readonly int Ways;
        public Fixture(int ways = 8, bool nested = true, int scope = -1, int extraNodes = 0, int firstGroup = 5)
        {
            Ways = ways;
            Block New()
            {
                var b = new Block { Id = Function.Blocks.Count, Start = (ulong)(0x1000 + Function.Blocks.Count * 64),
                    End = (ulong)(0x1040 + Function.Blocks.Count * 64), Scope = scope };
                Function.Blocks.Add(b); return b;
            }
            Entry = New();
            Node selector = Function.NewNode(Op.Param, VT.I32, Entry); selector.Imm = 0; Function.Params[0] = selector;
            Node address = Constant(Function, 0x4000);
            var slots = new Node[ways];
            for (int i = 0; i < ways; i++)
            {
                Block leaf = New(); Leaves.Add(leaf); Edge(Entry, leaf);
                slots[i] = Slot(Function, i);
                Node value = Constant(Function, 0x1020304000000000L + i);
                leaf.Nodes.Add(Function.NewNode(Op.Store, VT.None, leaf, address, value));
                Node highAddress = Constant(Function, 0x4008), high = Constant(Function, 0x5566770000000000L + i);
                leaf.Nodes.Add(Function.NewNode(Op.Store, VT.None, leaf, highAddress, high));
                Jump(Function, leaf);
            }
            Node choose = Function.NewNode(Op.Switch, VT.None, Entry, selector); choose.Aux = new List<Block>(Leaves); Entry.Nodes.Add(choose);
            if (nested)
            {
                Block first = New(), second = New();
                for (int i = 0; i < ways; i++) Edge(Leaves[i], i < firstGroup ? first : second);
                Node a = Phi(Function, first, slots.Take(firstGroup).ToArray()), b = Phi(Function, second, slots.Skip(firstGroup).ToArray());
                Jump(Function, first); Jump(Function, second);
                Join = New(); Edge(first, Join); Edge(second, Join); ClassPhi = Phi(Function, Join, a, b);
            }
            else
            {
                Join = New(); foreach (Block leaf in Leaves) Edge(leaf, Join);
                ClassPhi = Phi(Function, Join, slots);
            }
            for (int i = 0; i < extraNodes; i++)
                Join.Nodes.Add(Function.NewNode(Op.Add, VT.I64, Join, Constant(Function, i), Constant(Function, i + 1)));
            Box = Call(Function, Join, ClassPhi, address);
            Result = Function.NewNode(Op.Proj, VT.I64, Join, Box); Result.Imm = 0; Join.Nodes.Add(Result); Jump(Function, Join);
            Exit = New(); Edge(Join, Exit); ReturnPhi = Phi(Function, Exit, Result);
            Exit.Nodes.Add(Function.NewNode(Op.Return, VT.None, Exit, ReturnPhi));
            if (scope >= 0) Function.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 });
        }
    }

    private sealed record Outcome(string Status, ulong Value, string Trace);
    // A small operational interpreter for the fixture's ordinary SSA/control/memory semantics. It does
    // not know ClassMerges or its normalization: calls read the actual selected bytes and record scope.
    private static Outcome Execute(Function fn, int choice, ulong? throwsFor = null)
    {
        var values = new Dictionary<Node, ulong>();
        var memory = new Dictionary<ulong, byte>();
        var events = new List<string>();
        ulong Value(Node n)
        {
            if (values.TryGetValue(n, out ulong known)) return known;
            return n.Op switch
            {
                Op.Const or Op.SlotValue => n.UImm,
                Op.Param => (ulong)choice,
                Op.Phi when n.In.Length == 1 => Value(n.In[0]),
                _ => throw new InvalidOperationException("Value not executed " + n)
            };
        }
        Block current = fn.Entry; Block? previous = null;
        for (int steps = 0; steps < 128; steps++)
        {
            var incoming = new Dictionary<Node, ulong>();
            foreach (Node phi in current.Phis.Where(p => !p.Dead))
            {
                int edge = current.Preds.IndexOf(previous!);
                if (edge < 0 || edge >= phi.In.Length) throw new InvalidOperationException("Broken phi edge");
                incoming[phi] = Value(phi.In[edge]);
            }
            foreach (var pair in incoming) values[pair.Key] = pair.Value;
            Block? next = null;
            foreach (Node node in current.Nodes.Where(n => !n.Dead))
            {
                switch (node.Op)
                {
                    case Op.Store:
                    {
                        ulong at = Value(node.In[0]), value = Value(node.In[1]);
                        for (int b = 0; b < node.In[1].Type.Bytes(); b++) memory[at + (ulong)b] = (byte)(value >> (b * 8));
                        events.Add($"store:{at:X}:{value:X}");
                        break;
                    }
                    case Op.Add: values[node] = Value(node.In[0]) + Value(node.In[1]); break;
                    case Op.Call:
                    {
                        var info = (CallInfo)node.Aux!;
                        if (info.Target != BoxTarget || info.Indirect || info.Intrinsic != null || info.NoReturn)
                            throw new InvalidOperationException("Changed call metadata");
                        ulong klass = Value(node.In[0]), address = Value(node.In[1]);
                        int index = (int)((klass - 0x8000) / 8);
                        int size = new[] { 4, 4, 4, 1, 8, 12, 16, 4 }[index % 8];
                        string bytes = Convert.ToHexString(Enumerable.Range(0, size).Select(i => memory[address + (ulong)i]).ToArray());
                        events.Add($"call:{klass:X}:{bytes}:scope={current.Scope}");
                        if (throwsFor == klass) return new Outcome("throw", 0, string.Join('|', events));
                        values[node] = klass ^ memory[address]; break;
                    }
                    case Op.Proj: values[node] = Value(node.In[0]); break;
                    case Op.Jump: next = current.Succs.Single(); break;
                    case Op.Switch: next = ((List<Block>)node.Aux!)[choice]; break;
                    case Op.Return: return new Outcome("return", Value(node.In[0]), string.Join('|', events));
                    default: throw new InvalidOperationException("Unexpected fixture op " + node.Op);
                }
            }
            if (next == null) throw new InvalidOperationException("No outgoing edge");
            previous = current; current = next;
        }
        throw new InvalidOperationException("Fixture control flow did not finish");
    }

    private static void Shape(Function fn)
    {
        foreach (Block b in fn.Blocks)
        {
            Check(b.Phis.All(p => p.Dead || p.In.Length == b.Preds.Count), "Every phi keeps its predecessor-to-input mapping");
            foreach (Block successor in b.Succs.Distinct())
                Check(b.Succs.Count(s => ReferenceEquals(s, successor)) == successor.Preds.Count(p => ReferenceEquals(p, b)),
                    "CFG predecessor/successor edge multiplicities agree");
        }
    }
    private static void ClosedFlow()
    {
        foreach ((int ways, int firstGroup) in new[] { (8, 5), (10, 9) })
        foreach (int scope in new[] { -1, 0 })
        {
            var fixture = new Fixture(ways, scope: scope, firstGroup: firstGroup);
            var before = Enumerable.Range(0, ways).Select(i => Execute(fixture.Function, i)).ToArray();
            var thrown = Execute(fixture.Function, 3, 0x8018);
            Check(Run(fixture.Function), "Two-level closed value classes can specialize");
            Shape(fixture.Function);
            for (int i = 0; i < ways; i++)
            {
                Outcome after = Execute(fixture.Function, i);
                Check(after == before[i], "Each path retains exact class, bytes, effects, return, and scope");
                Check(after.Trace.Split('|').Count(e => e.StartsWith("call:")) == 1, "Exactly one call occurs on each execution path");
            }
            Check(Execute(fixture.Function, 3, 0x8018) == thrown, "A throwing call retains its effects and exception scope");
            var calls = fixture.Function.Blocks.SelectMany(b => b.Nodes).Where(n => !n.Dead && n.Op == Op.Call).ToArray();
            Check(calls.Length == ways, "The shared box is specialized into every closed class alternative");
            foreach (Node call in calls)
            {
                Node type = call.In[0]; var seen = new HashSet<Node>();
                while (type.Op == Op.Phi && type.In.Length == 1 && seen.Add(type)) type = type.In[0];
                Check(type.Op == Op.SlotValue && Known(type.UImm), "Every specialized call has one exact class identity");
                var info = (CallInfo)call.Aux!;
                Check(info.Target == BoxTarget && !info.Indirect && info.Intrinsic == null && !info.NoReturn &&
                    info.Slots.SequenceEqual(new ArgSlot[] { new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1) }),
                    "CallInfo target, flags and ABI slots survive copying");
            }
            Check(calls.Select(c => ((CallInfo)c.Aux!).Slots).Distinct(ReferenceEqualityComparer.Instance).Count() == ways,
                "Copied call metadata does not share mutable slot lists");
        }
    }

    private static void Rejections()
    {
        void Reject(Fixture fixture, string reason, Func<ulong, bool>? closed = null)
        {
            string before = fixture.Function.Dump();
            Check(!Run(fixture.Function, closed), reason + " is not expanded");
            Check(fixture.Function.Dump() == before, reason + " leaves the complete IR unchanged");
        }
        var unknown = new Fixture(5, false);
        Reject(unknown, "Unknown/open layout callback", slot => Known(slot) && slot != 0x8020);
        var dynamic = new Fixture(5, false);
        dynamic.ClassPhi.In[0] = dynamic.Function.NewNode(Op.Param, VT.I64, dynamic.Entry);
        Reject(dynamic, "Dynamic class input");
        var missing = new Fixture(5, false); missing.ClassPhi.In = missing.ClassPhi.In[..4];
        Reject(missing, "Incomplete predecessor-to-phi mapping");
        var width = new Fixture(5, false); width.ClassPhi.Type = VT.I32;
        Reject(width, "Metadata phi has the wrong width");
        var incomingEdge = new Fixture(5, false); incomingEdge.Leaves[0].Succs.Clear();
        Reject(incomingEdge, "Missing reciprocal incoming edge");
        var outgoingEdge = new Fixture(5, false); outgoingEdge.Exit.Preds.Clear(); outgoingEdge.ReturnPhi.In = [];
        Reject(outgoingEdge, "Missing reciprocal outgoing edge");
        var singleWidth = new Fixture(5, false);
        var bridge = new Block { Id = singleWidth.Function.Blocks.Count, Start = 0x6300, End = 0x6310 };
        singleWidth.Function.Blocks.Add(bridge);
        singleWidth.Leaves[0].Succs.Clear(); Edge(singleWidth.Leaves[0], bridge);
        bridge.Succs.Add(singleWidth.Join); singleWidth.Join.Preds[0] = bridge;
        Node narrow = Phi(singleWidth.Function, bridge, Slot(singleWidth.Function, 0)); narrow.Type = VT.I32; Jump(singleWidth.Function, bridge);
        singleWidth.ClassPhi.In[0] = narrow;
        Reject(singleWidth, "Traversed single-input phi has the wrong width");
        var missingSingle = new Fixture(5, false);
        var detached = new Block { Id = missingSingle.Function.Blocks.Count, Start = 0x6400, End = 0x6410 };
        missingSingle.Function.Blocks.Add(detached); detached.Preds.Add(missingSingle.Entry);
        missingSingle.ClassPhi.In[0] = Phi(missingSingle.Function, detached, Slot(missingSingle.Function, 0));
        Reject(missingSingle, "Single-input phi owner lacks its reciprocal incoming edge");
        var scope = new Fixture(5, false); scope.Leaves[0].Scope = 0;
        Reject(scope, "Incoming exception scope differs from join");
        var escaped = new Fixture(5, false); escaped.Exit.Nodes[0].In = [escaped.Result];
        Reject(escaped, "A computed result escapes outside successor phis");
        var gate = new Fixture(5, false);
        Node tryEntry = gate.Function.NewNode(Op.Idiom, VT.I1, gate.Leaves[0]); tryEntry.Imm = (long)IdiomKind.TryEntry; tryEntry.Aux = 0;
        gate.Leaves[0].Nodes[^1] = gate.Function.NewNode(Op.Branch, VT.None, gate.Leaves[0], tryEntry);
        Reject(gate, "Adjacent try gate");

        var loop = new Fixture(5, false);
        var latch = new Block { Id = loop.Function.Blocks.Count, Start = 0x6000, End = 0x6010 };
        loop.Function.Blocks.Add(latch); Edge(loop.Join, latch); Edge(latch, loop.Join); Jump(loop.Function, latch);
        loop.ClassPhi.In = [..loop.ClassPhi.In, Slot(loop.Function, 0)];
        Node carried = Phi(loop.Function, loop.Join, loop.Leaves.Select((_, i) => Constant(loop.Function, i)).Append(Constant(loop.Function, 0)).ToArray());
        Node increment = loop.Function.NewNode(Op.Add, VT.I64, latch, carried, Constant(loop.Function, 1)); latch.Nodes.Insert(0, increment);
        carried.In[^1] = increment;
        Node condition = loop.Function.NewNode(Op.CmpNe, VT.I1, loop.Join, loop.Entry.Nodes[0].In[0], Constant(loop.Function, 0, VT.I32));
        loop.Join.Nodes.Insert(loop.Join.Nodes.Count - 1, condition);
        loop.Join.Nodes[^1] = loop.Function.NewNode(Op.Branch, VT.None, loop.Join, condition);
        Reject(loop, "Join-latch-join cycle with a nonmetadata loop-carried phi");

        var remoteCycle = new Fixture(5, false);
        var owner = new Block { Id = remoteCycle.Function.Blocks.Count, Start = 0x6100, End = 0x6110 };
        var ownerLatch = new Block { Id = owner.Id + 1, Start = 0x6120, End = 0x6130 };
        remoteCycle.Function.Blocks.AddRange([owner, ownerLatch]); Edge(owner, ownerLatch); Edge(ownerLatch, owner);
        Node one = Phi(remoteCycle.Function, owner, Slot(remoteCycle.Function, 0)); Jump(remoteCycle.Function, owner); Jump(remoteCycle.Function, ownerLatch);
        remoteCycle.ClassPhi.In[0] = one;
        Reject(remoteCycle, "A single-input phi owner belongs to a remote CFG cycle");

        var phiCycle = new Fixture(5, false);
        var a = new Block { Id = phiCycle.Function.Blocks.Count, Start = 0x6200, End = 0x6210 };
        var b = new Block { Id = a.Id + 1, Start = 0x6220, End = 0x6230 };
        phiCycle.Function.Blocks.AddRange([a, b]); Edge(phiCycle.Entry, a); Edge(phiCycle.Entry, b);
        ((List<Block>)phiCycle.Entry.Nodes[0].Aux!).AddRange([a, b]);
        Node x = Phi(phiCycle.Function, a, Slot(phiCycle.Function, 0)), y = Phi(phiCycle.Function, b, x); x.In[0] = y;
        phiCycle.ClassPhi.In[0] = x;
        Reject(phiCycle, "Cyclic single-phi data dependencies");
        var deep = new Fixture(5, false);
        deep.Leaves[0].Succs.Clear(); Block previous = deep.Leaves[0]; Node last = Slot(deep.Function, 0);
        for (int i = 0; i < 18; i++)
        {
            var relay = new Block { Id = deep.Function.Blocks.Count, Start = (ulong)(0x6500 + 16 * i), End = (ulong)(0x6510 + 16 * i) };
            deep.Function.Blocks.Add(relay); Edge(previous, relay); last = Phi(deep.Function, relay, last); Jump(deep.Function, relay); previous = relay;
        }
        previous.Succs.Add(deep.Join); deep.Join.Preds[0] = previous; deep.ClassPhi.In[0] = last;
        Reject(deep, "Overlong transparent phi chain");
        var legacy = new Fixture(5, false);
        Check(!ClassMerges.Run(legacy.Function, Known, null), "Existing three-argument API retains its four-way resource limit");
        Reject(new Fixture(13, false), "More than twelve class alternatives");
        Reject(new Fixture(12, false, extraNodes: 46), "Expanded node budget");
    }

    private static void Budgets()
    {
        // Seven independent five-way joins in one function require 28 extra blocks. Only six fit.
        var fixtures = Enumerable.Range(0, 7).Select(_ => new Fixture(5, false)).ToArray();
        Function fn = fixtures[0].Function;
        foreach (Fixture fixture in fixtures.Skip(1)) fn.Blocks.AddRange(fixture.Function.Blocks);
        for (int i = 0; i < fn.Blocks.Count; i++) fn.Blocks[i].Id = i;
        var entry = new Block { Id = fn.Blocks.Count, Start = 0x7000, End = 0x7010 };
        Node group = fn.NewNode(Op.Param, VT.I32, entry), leaf = fn.NewNode(Op.Param, VT.I32, entry); leaf.Imm = 1;
        fn.Params.Clear(); fn.Params[0] = group; fn.Params[1] = leaf;
        foreach (Fixture fixture in fixtures) { Edge(entry, fixture.Entry); fixture.Entry.Nodes[0].In[0] = leaf; }
        Node choose = fn.NewNode(Op.Switch, VT.None, entry, group); choose.Aux = fixtures.Select(f => f.Entry).ToList(); entry.Nodes.Add(choose);
        fn.Blocks.Insert(0, entry);
        var nodes = new HashSet<Node>();
        void Visit(Node n) { if (!nodes.Add(n)) return; foreach (Node input in n.In) Visit(input); }
        foreach (Block block in fn.Blocks) foreach (Node n in block.Phis.Concat(block.Nodes)) Visit(n);
        int nodeId = 0; foreach (Node n in nodes) n.Id = nodeId++; fn.NextId = nodeId;
        for (int i = 0; i < fn.Blocks.Count; i++) fn.Blocks[i].Id = i;
        int before = fn.Blocks.Count;
        Check(Run(fn), "Some closed class joins fit the shared invocation budget");
        Check(fn.Blocks.Count - before == 24, "The block budget is cumulative across every normalization round");
        Check(fixtures.Count(f => f.Join.Preds.Count == 5) == 1, "The seventh join remains explicit when budget is exhausted");
    }

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        public Image() { Arch = CpuArch.Arm64; PointerSize = 8; Memory = new byte[64]; }
    }
    private static void LayoutPredicate()
    {
        var image = new Image();
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, 3900]);
        var model = new Il2CppModel(image, metadata, binary);
        var assembly = new AssemblyModel { Name = "MergeLayoutFixture" };
        TypeDef Type(string name, int index, int offset = 16, bool isValue = true)
        {
            var t = new TypeDef { Name = name, Index = index, Assembly = assembly, IsValueType = isValue };
            t.Sig = model.Sigs.TypeDef(t);
            t.Fields = [new FieldDef { Index = index, DeclaringType = t, Name = "value",
                Type = model.Sigs.Primitive(Il2CppTypeEnum.I4), Offset = offset }];
            assembly.Types.Add(t); return t;
        }
        TypeDef known = Type("Known", 0), unknown = Type("Unknown", 1, -1), reference = Type("Reference", 2, isValue: false),
            open = Type("Open", 3), large = Type("Large", 4, 316), enumeration = Type("Enum", 5);
        open.GenericParameters = [new GenericParam { Index = 0, Name = "T", Position = 0, OwnerType = open }];
        open.Sizes = new RawTypeSizes(20, 4, 0, 0); // even a recorded size does not close a generic definition
        enumeration.IsEnum = true; enumeration.EnumUnderlyingType = model.Sigs.Primitive(Il2CppTypeEnum.U4);
        model.Types = assembly.Types.ToArray(); model.Assemblies = [assembly];
        var analysis = new ProgramAnalysis(model, new Helpers());
        for (int i = 0; i < model.Types.Length; i++) analysis.Defaults.Slots[(ulong)(0x8000 + i * 8)] = model.Types[i];
        var pipeline = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(typeof(MethodPipeline));
        typeof(MethodPipeline).GetField("_program", All)!.SetValue(pipeline, analysis);
        MethodInfo predicate = typeof(MethodPipeline).GetMethod("IsClosedValueClassSlot", All)!;
        bool Accept(int index) => (bool)predicate.Invoke(pipeline, [(ulong)(0x8000 + index * 8)])!;
        Check(Accept(0) && Accept(5), "The real pipeline predicate accepts closed known struct and enum layouts");
        Check(!Accept(1), "The real pipeline predicate rejects unknown field layout");
        Check(!Accept(2), "The expanded path does not infer arbitrary reference classes");
        Check(!Accept(3), "The real pipeline predicate rejects open generic layouts");
        Check(!Accept(4), "The real pipeline predicate bounds large value layouts");
    }

    private static string Hash(string path) => Convert.ToHexStringLower(SHA256.HashData(File.ReadAllBytes(path)));
    private static int Main(string[] args)
    {
        string selection = "closed-flow,rejections,budgets,layout-predicate"; string? report = null;
        for (int i = 0; i < args.Length; i += 2)
        {
            if (i + 1 == args.Length) throw new ArgumentException("Missing option value");
            if (args[i] == "--group") selection = args[i + 1];
            else if (args[i] == "--report") report = args[i + 1];
            else throw new ArgumentException("--group names --report file");
        }
        var groups = new Dictionary<string, Action> { ["closed-flow"] = ClosedFlow, ["rejections"] = Rejections,
            ["budgets"] = Budgets, ["layout-predicate"] = LayoutPredicate };
        var rows = new List<object>(); bool failed = false;
        foreach (string id in selection.Split(',').Distinct())
        {
            int before = assertions; string? error = null;
            try { groups[id](); } catch (Exception e) { error = e.ToString(); failed = true; }
            var row = new { group = id, status = error == null ? "pass" : "fail", assertions = assertions - before, error };
            rows.Add(row); Console.WriteLine(JsonSerializer.Serialize(row));
        }
        string json = JsonSerializer.Serialize(new { suite = "closed-value-class-merges", assertions, groups = rows,
            analysis_sha256 = Hash(typeof(ClassMerges).Assembly.Location), core_sha256 = Hash(typeof(Il2CppModel).Assembly.Location),
            fixture_sha256 = Hash(typeof(Program).Assembly.Location),
            scope = "New bounded class-merge proof only; actual ClassMerges.Run and real pipeline layout predicate. No native model or historical suite." },
            new JsonSerializerOptions { WriteIndented = true });
        if (report != null) File.WriteAllText(report, json + Environment.NewLine);
        Console.WriteLine(json); return failed ? 1 : 0;
    }
}
