using System.Buffers.Binary;
using System.Globalization;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

// Exercises production lifting followed by a genuinely unknown CaptureArguments.
// Original call/load words are frozen inputs; the register observations and later
// unknown call are synthetic probes, not full recovered original methods.
internal static class Program
{
    private const ulong Helper = 0x1F2D778;
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks, _cases;
    private static void Check(bool ok, string reason)
    { if (!ok) throw new InvalidOperationException(reason); _checks++; }

    private static void Main()
    {
        using JsonDocument native = JsonDocument.Parse(File.ReadAllText(
            Path.Combine(AppContext.BaseDirectory, "metadata-field-native.json")));
        var image = new ProofImage(native.RootElement);
        var helpers = new Helpers();
        Type recognizer = typeof(ProgramAnalysis).Assembly.GetType(
            "Rewind.Analysis.Runtime.Arm64MetadataFieldHelperShape", true)!;
        MethodInfo identify = recognizer.GetMethod("Add", BindingFlags.Static | BindingFlags.NonPublic)!;
        int added = (int)identify.Invoke(null, new object?[]
            { image, (Func<ulong, bool>)(_ => false), helpers, null })!;
        Check(added > 0 && helpers.At(Helper) is { MetadataFieldCallerProof: true },
            "same target has a complete API-anchored native field-address proof");
        CallShape exact = new ProgramAnalysis(EmptyModel(image), helpers).ShapeOf(Helper)!;
        Check(exact.Returns == CallReturn.Unknown &&
            exact.Arm64Clobbers == new A64CallClobbers(0x701, 0, true) &&
            exact.Slots is { Count: 2 } &&
            exact.Slots.SequenceEqual(new[] { new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1) }),
            "production ShapeOf retains exact physical writes while logical result is unknown");

        using JsonDocument originals = JsonDocument.Parse(File.ReadAllText(
            Path.Combine(AppContext.BaseDirectory, "original-call-sites.json")));
        JsonElement[] sites = originals.RootElement.GetProperty("sites").EnumerateArray().ToArray();
        Check(sites.Length == 7 && sites.Select(s => s.GetProperty("identity").GetString()).Distinct().Count() == 4,
            "seven existing prepared native sites in four original methods, not new accepted methods");
        foreach (JsonElement site in sites)
        {
            string label = site.GetProperty("identity").GetString()! + "/" + site.GetProperty("native_site").GetString();
            byte[] window = Convert.FromHexString(site.GetProperty("window_bytes").GetString()!);
            Check(Hex(SHA256.HashData(window)) == site.GetProperty("window_sha256").GetString(),
                label + " frozen native window hash");
            Probe probe = Make(site, exact);
            Check(probe.First.Aux is CallInfo { Target: Helper, Indirect: false } && probe.First.Addr == Address(site),
                label + " original helper instruction and site retained");
            Check(probe.Second.Aux is CallInfo { Intrinsic: null, Indirect: false } info &&
                info.Slots.Count(s => s.Kind == ArgSlotKind.FloatReg) == 16,
                label + " later unknown call captures all candidate low FP lanes");
            Check(Enumerable.Range(0, 8).All(v => Enumerable.Range(0, 2).All(l =>
                ReferenceEquals(Captured(probe, v, l), probe.Function.Params[A64Lifter.VarV + v * 4 + l]))),
                label + " later unknown arguments retain the incoming FP SSA identity");
            Check(!Projections(probe).Any(p => p.Imm is not (CallResult.IntReturn or CallResult.IntReturn2)),
                label + " no FP result is invented by the proved non-FP-writing callee");
            Check(IntegerGuard(probe), label + " actual lifted call passes the unchanged integer-lane guard");
            Check(probe.Function.Blocks.SelectMany(b => b.Nodes).Count(n => n.Op == Op.Call) == 2,
                label + " both original call effects remain");
        }

        JsonElement representative = sites[0];
        Probe all = Make(representative, exact, observeAll: true);
        Check(Enumerable.Range(0, 32).All(v => SameStores(all, v, 0) && SameStores(all, v, 1)),
            "unknown result plus exact zero-vector-write proof preserves all four lanes of all 32 registers");
        Check(IntegerGuard(all), "full-width observations do not create fake helper FP returns");

        // Null is not an exact empty write set. Both a known argument shape without
        // proof and a truly unknown target retain the existing conservative results.
        Probe noProof = Make(representative, Shape(CallReturn.Unknown, null));
        Probe unknown = Make(representative, null);
        Probe otherTarget = Make(representative, exact, callTarget: Helper + 4);
        foreach (Probe probe in new[] { noProof, unknown, otherTarget })
        {
            Check(Lanes(probe).SequenceEqual(new long[] { 0, 1, 2, 5, 6, 7, 8, 9, 10, 11 }),
                "unproved/same-name-adjacent target retains every ordinary unknown result lane");
            Check(Enumerable.Range(0, 4).All(v => Enumerable.Range(0, 2).All(l =>
                IsProjection(Captured(probe, v, l), probe.First, FpLane(v, l)))),
                "later unknown call really uses the unproved first call's possible FP results");
            Check(!IntegerGuard(probe), "used FP return guard remains a rejection without same-target proof");
        }

        // A complete physical proof may include vector writes. Written result
        // registers must still have possible result lanes; v8/v20 must not acquire
        // accidental AAPCS preservation when the exact body writes them.
        uint written = (1U << 0) | (1U << 2) | (1U << 8) | (1U << 20);
        Probe partial = Make(representative,
            Shape(CallReturn.Unknown, new A64CallClobbers(0x701, written, true)), observeAll: true);
        Check(Lanes(partial).SequenceEqual(new long[] { 0, 1, 2, 5, 8, 9 }),
            "only physically written v0/v2 retain possible FP result projections");
        Check(new[] { 0, 2 }.All(v => Enumerable.Range(0, 2).All(l =>
            IsProjection(Captured(partial, v, l), partial.First, FpLane(v, l)))),
            "possible clobbered FP return lanes reach the later unknown call");
        Check(new[] { 8, 20 }.All(v => UndefinedStore(partial, v, 0) && UndefinedStore(partial, v, 1)),
            "written non-result FP registers invalidate all four lanes, including callee-saved low halves");
        Check(Enumerable.Range(0, 32).Where(v => (written & (1U << v)) == 0)
            .All(v => SameStores(partial, v, 0) && SameStores(partial, v, 1)),
            "every unwritten register retains every prior lane");
        Check(!IntegerGuard(partial), "physical FP writes do not weaken the managed integer-lane guard");

        // Explicit FP signatures are authoritative about logical results and keep
        // their previous behavior even with a contradictory empty physical mask.
        foreach (CallReturn returns in new[] { CallReturn.Float, CallReturn.Double })
        foreach (int count in new[] { 1, 4 })
        {
            Probe probe = Make(representative, Shape(returns, exact.Arm64Clobbers, count));
            long[] expected = Enumerable.Range(0, count)
                .SelectMany(v => returns == CallReturn.Double ? new[] { FpLane(v, 0), FpLane(v, 1) } : new[] { FpLane(v, 0) })
                .Order().ToArray();
            Check(Lanes(probe).SequenceEqual(expected), returns + " explicit result count " + count + " remains projected");
            Check(Enumerable.Range(0, count).All(v =>
                IsProjection(Captured(probe, v, 0), probe.First, FpLane(v, 0)) &&
                (returns == CallReturn.Double
                    ? IsProjection(Captured(probe, v, 1), probe.First, FpLane(v, 1))
                    : Captured(probe, v, 1).Op == Op.Undef)),
                returns + " explicit FP result reaches the subsequent capture");
            Check(!IntegerGuard(probe), "explicit FP results never become a recovered integer-only helper");
        }

        Probe explicitInteger = Make(representative, Shape(CallReturn.Integer, exact.Arm64Clobbers), observeAll: true);
        Check(Lanes(explicitInteger).SequenceEqual(new long[] { 0 }) &&
            Enumerable.Range(0, 8).All(v => Enumerable.Range(0, 2).All(l => Captured(explicitInteger, v, l).Op == Op.Undef)),
            "known integer signatures retain the existing ordinary FP invalidation behavior");
        Probe exactVoid = Make(representative, Shape(CallReturn.Void, new A64CallClobbers(0, 0, false)), observeAll: true);
        Check(!Projections(exactVoid).Any() &&
            Enumerable.Range(0, 32).All(v => SameStores(exactVoid, v, 0) && SameStores(exactVoid, v, 1)),
            "existing exact-void preservation still leaves all untouched vector lanes intact");

        Console.WriteLine(JsonSerializer.Serialize(new
        {
            suite = "arm64-physical-result", pass = true, checks = _checks, runtime_cases = 0,
            lifted_probe_cases = _cases, original_methods = 4, original_native_sites = 7,
            full_original_methods_executed = 0, whole_method_semantic_acceptances = 0,
            real_model_loaded = false
        }));
        Console.WriteLine("ARM64_PHYSICAL_RESULT_SMOKE_PASS");
    }

    private static CallShape Shape(CallReturn returns, A64CallClobbers? writes, int floats = 1) =>
        new() { Count = 2, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)],
            Returns = returns, FloatResults = floats, Arm64Clobbers = writes };

    private sealed record Probe(Function Function, ProbeImage Image, Node First, Node Second,
        ulong[] Before, ulong[] After);

    private static Probe Make(JsonElement site, CallShape? shape, bool observeAll = false, ulong callTarget = Helper)
    {
        ulong at = Address(site), start = at - 33 * 4;
        uint word = Word(site.GetProperty("call_word_hex").GetString()!);
        A64Instruction decoded = A64Decoder.Decode(word, at);
        Check(decoded.Op == A64Op.Bl && decoded.Target == Helper, "frozen call word decodes at its original PC");
        uint read = Word(site.GetProperty("following_read_word_hex").GetString()!);
        A64Instruction load = A64Decoder.Decode(read, at + 4);
        Check(load.Op == A64Op.Ldr && load.Rn == 0 &&
            load.Size == site.GetProperty("read_width").GetInt32(), "frozen following read consumes actual x0 address");
        var words = new List<uint> { 0xA9BF7BFD };
        var before = new ulong[32]; var after = new ulong[32];
        for (int v = 0; v < 32; v++)
        {
            before[v] = start + (ulong)words.Count * 4;
            words.Add(StoreQ(v, v * 16));
        }
        Check(start + (ulong)words.Count * 4 == at, "synthetic observation prefix preserves original call PC");
        words.Add(callTarget == Helper ? word : BranchLink(at, callTarget));
        words.Add(read);
        // x1 is not the subject of this repair. Kill its possible secondary result
        // explicitly, so the test isolates FP liveness instead of weakening that guard.
        words.Add(0xAA1F03E1); // mov x1, xzr
        if (observeAll)
            for (int v = 0; v < 32; v++)
            {
                after[v] = start + (ulong)words.Count * 4;
                words.Add(StoreQ(v, 0x400 + v * 16));
            }
        ulong secondAt = start + (ulong)words.Count * 4, secondTarget = at + 0x100000;
        words.Add(BranchLink(secondAt, secondTarget));
        words.AddRange([0xA8C17BFD, 0xD65F03C0]);
        var image = new ProbeImage(start, words);
        var lifter = new A64Lifter(new Context(image, shape, secondTarget));
        Function function = lifter.Lift(start);
        Check(function.Problems.Count == 0 && lifter.UnsupportedCounts.Count == 0, "production ARM64 probe lifts without unsupported instructions");
        Node[] calls = function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Call).ToArray();
        Check(calls.Length == 2, "exactly two ordered call effects are lifted");
        _cases++;
        return new Probe(function, image, calls.Single(n => n.Addr == at), calls.Single(n => n.Addr == secondAt), before, after);
    }

    private static Node Captured(Probe probe, int v, int lane)
    {
        var info = (CallInfo)probe.Second.Aux!;
        int index = info.Slots.FindIndex(s => s.Kind == ArgSlotKind.FloatReg && s.Index == v * 4 + lane);
        if (index < 0) throw new InvalidOperationException("missing captured FP argument");
        return probe.Second.In[index];
    }
    private static IEnumerable<Node> Projections(Probe probe) => probe.Function.Blocks.SelectMany(b => b.Nodes)
        .Where(n => n.Op == Op.Proj && n.In.Length == 1 && ReferenceEquals(n.In[0], probe.First));
    private static long[] Lanes(Probe probe) => Projections(probe).Select(n => n.Imm).Order().ToArray();
    private static bool IsProjection(Node node, Node call, long lane) => node.Op == Op.Proj &&
        node.Type == VT.I32 && node.Imm == lane && node.In.Length == 1 && ReferenceEquals(node.In[0], call);
    private static long FpLane(int v, int lane) => lane == 0
        ? new[] { CallResult.FloatLane0, CallResult.Float1Lane0, CallResult.Float2Lane0, CallResult.Float3Lane0 }[v]
        : new[] { CallResult.FloatLane1, CallResult.Float1Lane1, CallResult.Float2Lane1, CallResult.Float3Lane1 }[v];
    private static Node Stored(Probe probe, ulong address, int half)
    {
        Node[] stores = probe.Function.Blocks.SelectMany(b => b.Nodes).Where(n => n.Op == Op.Store && n.Addr == address).ToArray();
        if (stores.Length != 2) throw new InvalidOperationException("128-bit vector observation must be two 64-bit stores");
        return stores[half].In[1];
    }
    private static bool SameStores(Probe probe, int v, int half) =>
        SamePure(Stored(probe, probe.Before[v], half), Stored(probe, probe.After[v], half));
    private static bool UndefinedStore(Probe probe, int v, int half)
    {
        Node[] tree = Reach(Stored(probe, probe.After[v], half)).ToArray();
        return tree.Any(n => n.Op == Op.Undef) && !tree.Any(n => n.Op is Op.Param or Op.Proj or Op.Call or Op.Load);
    }
    private static bool SamePure(Node a, Node b, int depth = 0) => ReferenceEquals(a, b) || depth < 16 &&
        a.Op == b.Op && a.Type == b.Type && a.Imm == b.Imm &&
        a.Op is not (Op.Param or Op.Undef or Op.Load or Op.Call or Op.Proj) &&
        a.In.Length == b.In.Length && a.In.Zip(b.In).All(p => SamePure(p.First, p.Second, depth + 1));
    private static IEnumerable<Node> Reach(Node start)
    {
        var seen = new HashSet<Node>(); var pending = new Stack<Node>(); pending.Push(start);
        while (pending.Count != 0)
        {
            Node n = pending.Pop(); if (!seen.Add(n)) continue; yield return n;
            foreach (Node input in n.In) pending.Push(input);
        }
    }
    private static bool IntegerGuard(Probe probe)
    {
        var model = EmptyModel(probe.Image);
        var owner = new TypeDef { Name = "Probe", Assembly = new AssemblyModel { Name = "PhysicalResultFixture" } };
        owner.Sig = model.Sigs.TypeDef(owner);
        var method = new MethodDef { Name = "Run", DeclaringType = owner, Flags = MethodDef.Static | 6,
            ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void) };
        var program = new ProgramAnalysis(model, new Helpers());
        var builder = new HirBuilder(program, new LiftedMethod { Method = method,
            Abi = program.Abi.For(method, [], []), Function = probe.Function, Normalization = new NormalizeResult() });
        var positions = (Dictionary<Node, int>)typeof(HirBuilder).GetField("_position", Private)!.GetValue(builder)!;
        foreach (Block block in probe.Function.Blocks)
            for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
        return (bool)typeof(HirBuilder).GetMethod("DispatchReturnLanes", Private)!
            .Invoke(builder, new object[] { probe.First, ReturnKind.Integer })!;
    }
    private static Il2CppModel EmptyModel(NativeImage image)
    {
        var meta = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }
    private static ulong Address(JsonElement site) => ulong.Parse(site.GetProperty("native_site").GetString()![2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture);
    private static uint Word(string hex) => BinaryPrimitives.ReadUInt32LittleEndian(Convert.FromHexString(hex));
    private static string Hex(byte[] bytes) => Convert.ToHexString(bytes).ToLowerInvariant();
    private static uint StoreQ(int register, int offset) => 0x3D800000U | ((uint)(offset / 16) << 10) | (19U << 5) | (uint)register;
    private static uint BranchLink(ulong from, ulong to) => 0x94000000U | ((uint)(((long)to - (long)from) / 4) & 0x03FFFFFFU);
    private sealed class Context(ProbeImage image, CallShape? shape, ulong later) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong at) => at == image.MemoryStart || at == Helper || at == Helper + 4 || at == later;
        public ulong NextFunctionStart(ulong at) => at < image.MemoryEnd ? image.MemoryEnd : 0;
        public bool IsNoReturn(ulong target) => false;
        public CallShape? ShapeOf(ulong target) => target == Helper ? shape : null;
    }
    private sealed class ProbeImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ProbeImage(ulong start, List<uint> words)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = start;
            Memory = new byte[words.Count * 4];
            for (int i = 0; i < words.Count; i++) BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i * 4), words[i]);
            Sections.Add(new ImageSection("probe", start, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
            FunctionTable.Add(new FunctionRange(start, start + (ulong)Memory.Length, 0));
        }
    }
    private sealed class ProofImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal ProofImage(JsonElement data)
        {
            Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
            JsonElement[] functions = data.GetProperty("functions").EnumerateArray().ToArray();
            MemoryBase = functions.Min(f => f.GetProperty("address").GetUInt64());
            ulong end = functions.Max(f => f.GetProperty("address").GetUInt64() + (ulong)f.GetProperty("length").GetInt32());
            Memory = new byte[checked((int)(end - MemoryBase))];
            foreach (JsonElement f in functions)
            {
                ulong at = f.GetProperty("address").GetUInt64();
                byte[] bytes = Convert.FromHexString(f.GetProperty("bytes").GetString()!);
                Check(bytes.Length == f.GetProperty("length").GetInt32() &&
                    Hex(SHA256.HashData(bytes)) == f.GetProperty("sha256").GetString(), "complete original helper/API body hash");
                bytes.CopyTo(Memory, checked((int)(at - MemoryBase)));
                FunctionTable.Add(new FunctionRange(at, at + (ulong)bytes.Length, 0));
                Sections.Add(new ImageSection("proof", at, (ulong)bytes.Length, SectionFlags.Read | SectionFlags.Execute));
            }
            foreach (JsonProperty p in data.GetProperty("exports").EnumerateObject()) Exports[p.Name] = p.Value.GetUInt64();
        }
    }
}
