using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private const int PairWriterAddress = 0x1000, PairAssertAddress = 0x1800;
    private static int assertions;
    private static void Check(bool value, string reason)
    { assertions++; if (!value) throw new InvalidOperationException(reason); }
    private static object Get(object value, string name) => value.GetType().GetField(name, All)!.GetValue(value)!;
    private static object? Invoke(object value, string name, params object?[] args) => value.GetType().GetMethod(name, All)!.Invoke(value, args);
    private const int PairHeader = 0x200, PairCie = 0x300, PairWriterFde = 0x320,
        PairAssertFde = 0x340, PairNames = 0x2800, PairSections = 0x3000, PairFileSize = 0x3400;

    private static void Pair16(byte[] bytes, int at, ushort value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at, 2), value);
    private static void Pair32(byte[] bytes, int at, uint value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), value);
    private static void Pair64(byte[] bytes, int at, ulong value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at, 8), value);
    private static byte[] FactoryElf(uint[] body, uint[] callee)
    {
        byte[] bytes = new byte[PairFileSize];
        bytes[0] = 0x7F; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        Pair16(bytes, 16, 3); Pair16(bytes, 18, 183); Pair32(bytes, 20, 1);
        Pair64(bytes, 32, 0x40); Pair64(bytes, 40, PairSections);
        Pair16(bytes, 52, 64); Pair16(bytes, 54, 56); Pair16(bytes, 56, 1);
        Pair16(bytes, 58, 64); Pair16(bytes, 60, 5); Pair16(bytes, 62, 4);
        Pair32(bytes, 0x40, 1); Pair32(bytes, 0x44, 5);
        Pair64(bytes, 0x48, 0); Pair64(bytes, 0x50, 0); Pair64(bytes, 0x58, 0);
        Pair64(bytes, 0x60, PairFileSize); Pair64(bytes, 0x68, PairFileSize); Pair64(bytes, 0x70, 0x1000);
        var names = new List<byte> { 0 };
        uint Name(string value)
        {
            uint at = (uint)names.Count;
            names.AddRange(System.Text.Encoding.ASCII.GetBytes(value)); names.Add(0); return at;
        }
        uint textName = Name(".text"), headerName = Name(".eh_frame_hdr"),
            frameName = Name(".eh_frame"), namesName = Name(".shstrtab");
        void Section(int index, uint name, uint kind, ulong flags, ulong address, ulong offset, ulong size)
        {
            int at = PairSections + index * 64;
            Pair32(bytes, at, name); Pair32(bytes, at + 4, kind); Pair64(bytes, at + 8, flags);
            Pair64(bytes, at + 16, address); Pair64(bytes, at + 24, offset); Pair64(bytes, at + 32, size);
            Pair64(bytes, at + 48, 8);
        }
        Section(1, textName, 1, 6, 0x1000, 0x1000, 0x1100);
        Section(2, headerName, 1, 2, PairHeader, PairHeader, 28);
        Section(3, frameName, 1, 2, PairCie, PairCie, 0x100);
        Section(4, namesName, 3, 0, 0, PairNames, (ulong)names.Count);
        names.CopyTo(bytes, PairNames);

        bytes[PairHeader] = 1; bytes[PairHeader + 1] = 0x1B;
        bytes[PairHeader + 2] = 3; bytes[PairHeader + 3] = 0x3B;
        Pair32(bytes, PairHeader + 4, PairCie - PairHeader - 4); Pair32(bytes, PairHeader + 8, 2);
        Pair32(bytes, PairHeader + 12, PairWriterAddress - PairHeader);
        Pair32(bytes, PairHeader + 16, PairWriterFde - PairHeader);
        Pair32(bytes, PairHeader + 20, PairAssertAddress - PairHeader);
        Pair32(bytes, PairHeader + 24, PairAssertFde - PairHeader);
        Pair32(bytes, PairCie, 16); Pair32(bytes, PairCie + 4, 0);
        byte[] cie = [1, (byte)'z', (byte)'R', 0, 1, 0x78, 30, 1, 0x1B, 0x0C, 31, 0];
        cie.CopyTo(bytes, PairCie + 8);
        void Fde(int at, int start, int length)
        {
            Pair32(bytes, at, 16); Pair32(bytes, at + 4, (uint)(at + 4 - PairCie));
            Pair32(bytes, at + 8, (uint)(start - at - 8)); Pair32(bytes, at + 12, (uint)length);
            bytes[at + 16] = 0;
        }
        Fde(PairWriterFde, PairWriterAddress, body.Length * 4); Fde(PairAssertFde, PairAssertAddress, callee.Length * 4);
        for (int i = 0; i < body.Length; i++) Pair32(bytes, PairWriterAddress + i * 4, body[i]);
        for (int i = 0; i < callee.Length; i++) Pair32(bytes, PairAssertAddress + i * 4, callee[i]);
        return bytes;
    }

    private sealed class Fixture
    {
        public readonly ElfImage Image;
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly MethodDef Method, Callee;
        public readonly object Proof;
        private readonly Type proofType = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.NativeArgumentCapture", true)!;
        public Fixture(uint[] body, uint[]? callee = null, bool returnsPointer = false, int? cacheEntries = null, long graphBudget = 65536)
        {
            Image = new ElfImage(FactoryElf(body, callee ?? [0xD65F03C0]), "capture-proof.so");
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "CaptureFixture", ImageName = "CaptureFixture.dll" };
            var owner = new TypeDef { Index = 0, Token = 0x02000001, Assembly = assembly,
                Namespace = "Fixture", Name = "Methods", Flags = 1 };
            owner.Sig = Model.Sigs.TypeDef(owner); assembly.Types.Add(owner);
            TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I8), empty = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
            MethodDef Define(int index, ulong address, TypeSig result) => new()
            {
                Index = index, Token = 0x06000001U + (uint)index, DeclaringType = owner,
                Name = "Method" + index, Address = address, ReturnType = result,
                Flags = (ushort)(6 | MethodDef.Static), Slot = MethodDef.InvalidSlot,
                Parameters = [new ParamDef { Position = 0, Name = "value", Type = Model.Sigs.ByRef(integer) }]
            };
            Method = Define(0, 0x1000, returnsPointer ? integer : empty);
            Callee = Define(1, 0x1800, empty);
            owner.Methods = [Method, Callee]; Model.Assemblies = [assembly]; Model.Types = [owner];
            Model.Methods = [Method, Callee]; Model.MethodsByAddress[0x1000] = [Method]; Model.MethodsByAddress[0x1800] = [Callee];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Proof = Activator.CreateInstance(proofType, All, null,
                cacheEntries is int capacity ? [Analysis, capacity, graphBudget] : [Analysis], null)!;
        }
        public bool Safe(ulong address = 0x1000, int register = 0) =>
            (bool)proofType.GetMethod("DoesNotRetain", All, [typeof(ulong), typeof(ArgSlot)])!
                .Invoke(Proof, [address, new ArgSlot(ArgSlotKind.IntReg, register)])!;
        public bool CallSafe(Node call, ulong? excluded = null) => excluded is ulong body
            ? (bool)proofType.GetMethod("DoesNotRetain", All, [typeof(Node), typeof(int), typeof(ulong)])!.Invoke(Proof, [call, 0, body])!
            : (bool)proofType.GetMethod("DoesNotRetain", All, [typeof(Node), typeof(int)])!.Invoke(Proof, [call, 0])!;
    }

    private static void Bodies()
    {
        foreach (uint[] body in new uint[][] {
            [0xD65F03C0], // ret: void return's speculative x0 lane does not escape
            [0xF9400001, 0xD65F03C0], // ldr x1, [x0]; ret
            [0xF9000001, 0xD65F03C0], // str x1, [x0]; ret
            [0x91002000, 0xF9400001, 0xD65F03C0] // add x0, x0, #8; ldr x1, [x0]; ret
        })
        {
            var f = new Fixture(body);
            Check(f.Safe(), "Complete ordinary pointee access does not retain its address");
            Check(f.Safe(), "Repeated complete proof remains valid");
        }
        foreach (uint[] body in new uint[][] {
            [0xF9000020, 0xD65F03C0], // str x0, [x1]
            [0xF90003E0, 0xD65F03C0], // str x0, [sp]
            [0x91002001, 0xF9000041, 0xD65F03C0], // add x1, x0, #8; str x1, [x2]
            [0xFFFFFFFF, 0xD65F03C0], // unknown instruction
            [0xD65F0000], // ret x0
            [0xD503233F, 0xD65F03C0] // paciasp
        }) Check(!new Fixture(body).Safe(), "Publication, unsupported effects and nonstandard returns reject proof");
        Check(!new Fixture([0xD65F03C0], returnsPointer: true).Safe(), "Actual pointer return escapes");
        var shared = new Fixture([0xD65F03C0]);
        shared.Analysis.Abi.For(shared.Method, [], []).UsesFullySharedRuntime = true;
        Check(!shared.Safe(), "Fully shared runtime ABI cannot borrow an ordinary physical contract");
        var buffer = new Fixture([0xD65F03C0]);
        buffer.Analysis.Abi.For(buffer.Method, [], []).UsesFullySharedReturnBuffer = true;
        Check(!buffer.Safe(), "Fully shared return-buffer ABI is rejected");
        Check(!new Fixture([0xD65F03C0]).Safe(register: 9), "Out-of-range register is not an absent ABI argument");
    }

    private static void Forwarding()
    {
        var f = new Fixture([0x14000200]); // b 0x1800
        Check(f.Safe(), "Complete tail forwarding to non-retaining callee is accepted");
        Check(!new Fixture([0x14000200], [0xF9000020, 0xD65F03C0]).Safe(), "Tail callee publishing pointer rejects caller");
        var fn = new Function(); var block = new Block(); fn.Blocks.Add(block);
        Node value = fn.NewNode(Op.Param, VT.I64, null);
        Node call = fn.NewNode(Op.Call, VT.None, block, value); block.Nodes.Add(call);
        call.Aux = new CallInfo { Target = 0x1000, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
        Check(f.CallSafe(call), "Call's physical input contract uses established complete summary");
        Check(!f.CallSafe(call, 0x1800), "Excluded downstream body invalidates otherwise cached forwarding proof");
        Check(f.CallSafe(call), "Scoped rejection does not poison unrestricted proof");
        ((CallInfo)call.Aux).Indirect = true;
        Check(!f.CallSafe(call), "Unknown indirect dispatch is not direct forwarding");
    }

    private static void Pipeline()
    {
        foreach (bool captures in new[] { false, true })
        {
            var f = new Fixture([0xD503201F, 0xD503201F, 0xD65F03C0],
                captures ? [0xF9000020, 0xD65F03C0] : [0xD65F03C0]);
            var fn = new Function { Address = 0x1000, End = 0x100C, Regs = RegisterModel.Arm64 };
            var block = new Block(); fn.Blocks.Add(block);
            Node sp = fn.NewNode(Op.Param, VT.I64, null), reference = fn.NewNode(Op.Param, VT.I64, null);
            fn.Params[fn.Regs.StackPointer] = sp; fn.Params[0] = reference;
            Node offset = fn.NewNode(Op.Const, VT.I64, null); offset.Imm = -32;
            Node slot = fn.NewNode(Op.Add, VT.I64, block, sp, offset);
            Node call = fn.NewNode(Op.Call, VT.None, block, slot);
            call.Aux = new CallInfo { Target = 0x1800, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
            Node park = fn.NewNode(Op.Store, VT.None, block, slot, reference);
            Node load = fn.NewNode(Op.Load, VT.I64, block, slot);
            Node use = fn.NewNode(Op.Return, VT.None, block, load);
            block.Nodes = [slot, call, park, load, use];
            var pipeline = (MethodPipeline)System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(typeof(MethodPipeline));
            typeof(MethodPipeline).GetField("_program", All)!.SetValue(pipeline, f.Analysis);
            bool changed = (bool)Invoke(pipeline, "ResolveEarlyReferenceParks", fn, f.Analysis.Abi.For(f.Method, [], []))!;
            Check(changed == !captures, "Early pipeline ends old cell lifetime only for non-retaining native call");
            Check(load.Dead == !captures && park.Dead == !captures, "Captured storage must survive; private storage may disappear");
            if (!captures) Check(use.In[0] == reference, "Resolved reload retains exact own byref identity");
        }
    }

    private static Node DirectCall(ulong address)
    {
        var fn = new Function(); var block = new Block(); fn.Blocks.Add(block);
        Node value = fn.NewNode(Op.Param, VT.I64, null);
        Node call = fn.NewNode(Op.Call, VT.None, block, value); block.Nodes.Add(call);
        call.Aux = new CallInfo { Target = address, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
        return call;
    }

    private static void CacheInvariant(Fixture fixture)
    {
        var bodies = (IDictionary)Get(fixture.Proof, "_bodies");
        var positions = (IDictionary)Get(fixture.Proof, "_bodyPositions");
        var order = (LinkedList<ulong>)Get(fixture.Proof, "_bodyOrder");
        Check(bodies.Count == positions.Count && bodies.Count == order.Count &&
              order.Distinct().Count() == order.Count && order.ToHashSet().SetEquals(bodies.Keys.Cast<ulong>()),
            "Body cache has exactly one FIFO position for every retained entry");
        long sum = bodies.Values.Cast<object?>().Where(body => body != null)
            .Sum(body => (long)body!.GetType().GetProperty("GraphUnits", All)!.GetValue(body)!);
        Check(sum == (long)Get(fixture.Proof, "_bodyGraphUnits"), "Retained graph weight equals the exact cached sum");
    }

    private static void BoundedBodies()
    {
        foreach (bool captures in new[] { false, true })
        {
            var f = new Fixture(captures ? [0xF9000020, 0xD65F03C0] : [0xF9400001, 0xD65F03C0], cacheEntries: 1);
            Node a = DirectCall(0x1000), b = DirectCall(0x1800);
            var bodies = (IDictionary)Get(f.Proof, "_bodies");
            // The unrelated exclusion forces an actual body check instead of an _answers hit.
            Check(f.CallSafe(a, 0x9000) == !captures, "Scoped initial native-body proof has the real result");
            CacheInvariant(f);
            object original = bodies[0x1000UL]!;
            object raw = original.GetType().GetProperty("Raw", All)!.GetValue(original)!;
            Check(f.CallSafe(b, 0x9000), "Independent callee proves without retaining its argument");
            Check(bodies.Count == 1 && !bodies.Contains(0x1000UL), "Capacity one actually evicts the first raw graph");
            CacheInvariant(f);
            Check(f.CallSafe(a, 0x9000) == !captures, "Evicted positive and negative bodies are fully re-proved");
            object replacement = bodies[0x1000UL]!;
            Check(!ReferenceEquals(raw, replacement.GetType().GetProperty("Raw", All)!.GetValue(replacement)),
                "Re-proof lifts a new graph rather than reusing an evicted object");
            Check((long)Get(f.Proof, "_bodyGraphUnits") <= 65536 && bodies.Count <= 1, "Retained graph weight and entries stay bounded");
            Check(f.Safe() == !captures, "Unrestricted query establishes the same answer");
            Check(f.CallSafe(b, 0x9000), "Second eviction remains a real query");
            Check((bool)Invoke(f.Proof, "KnownNotRetained", a, 0)! == !captures,
                "Raw eviction preserves established KnownNotRetained answers");
            Check(!f.CallSafe(a, 0x1000), "Excluded own body stays rejected after eviction");
            CacheInvariant(f);
        }
        var measured = new Fixture([0xF9400001, 0xD65F03C0]);
        Check(measured.CallSafe(DirectCall(0x1000), 0x9000) && measured.CallSafe(DirectCall(0x1800), 0x9000),
            "Measure two genuine immutable proof graphs");
        var measuredBodies = (IDictionary)Get(measured.Proof, "_bodies");
        long Weight(ulong address)
        {
            object body = measuredBodies[address]!;
            return (long)body.GetType().GetProperty("GraphUnits", All)!.GetValue(body)!;
        }
        long budget = Math.Max(Weight(0x1000), Weight(0x1800));
        var weighted = new Fixture([0xF9400001, 0xD65F03C0], cacheEntries: 128, graphBudget: budget);
        var weightedBodies = (IDictionary)Get(weighted.Proof, "_bodies");
        Check(weighted.CallSafe(DirectCall(0x1000), 0x9000) && weightedBodies.Contains(0x1000UL),
            "First graph fits the weight budget independently");
        CacheInvariant(weighted);
        Check(weighted.CallSafe(DirectCall(0x1800), 0x9000) && weightedBodies.Contains(0x1800UL) &&
              !weightedBodies.Contains(0x1000UL) && (long)Get(weighted.Proof, "_bodyEvictions") > 0,
            "Combined graph weight triggers actual eviction before the entry bound");
        CacheInvariant(weighted);
        Check(weighted.CallSafe(DirectCall(0x1000), 0x9000), "Weight-evicted graph is successfully re-proved");
        CacheInvariant(weighted);
        var rejected = new Fixture([0xFFFFFFFF, 0xD65F03C0], cacheEntries: 1);
        Check(!rejected.CallSafe(DirectCall(0x1000), 0x9000) && !rejected.CallSafe(DirectCall(0x1000), 0x9000),
            "Repeated incomplete-body rejection remains false");
        Check(((IDictionary)Get(rejected.Proof, "_bodies")).Count == 1 &&
              ((IDictionary)Get(rejected.Proof, "_bodies"))[0x1000UL] == null,
            "Rejected body keeps one bounded null entry");
        CacheInvariant(rejected);
        var recursive = new Fixture([0x14000200], cacheEntries: 1);
        Check(recursive.Safe(), "Recursive forwarding remains valid when its active parent graph is evicted");
        Check(((IDictionary)Get(recursive.Proof, "_bodies")).Count <= 1, "Recursive cache stays bounded");
        CacheInvariant(recursive);
        var oversized = new Fixture([0xF9400001, 0xD65F03C0], cacheEntries: 1, graphBudget: 1);
        Check(oversized.CallSafe(DirectCall(0x1000), 0x9000) && oversized.CallSafe(DirectCall(0x1000), 0x9000),
            "An oversized graph is still fully proved on every uncached query");
        Check(((IDictionary)Get(oversized.Proof, "_bodies")).Count == 0 &&
              (long)Get(oversized.Proof, "_bodyGraphUnits") == 0, "Oversized graph and placeholder are not retained");
        CacheInvariant(oversized);
    }

    private static void Main()
    {
        Bodies(); Forwarding(); Pipeline(); BoundedBodies();
        Console.WriteLine($"NATIVE_ARGUMENT_CAPTURE_PASS assertions={assertions} complete-bodies forwarding exclusions early-pipeline");
    }
}
