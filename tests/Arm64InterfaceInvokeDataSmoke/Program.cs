using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    private const ulong Entry = 0x1F4D06C;
    private static int _checks, _mutations;
    internal static void Check(bool ok, string label) { if (!ok) throw new Exception(label); _checks++; }
    private static KlassLayout Layout() => KlassLayout.For(MetaVersion.V31_1, 8, new UnityVersion(2022, 3, 62, 'f', 2));
    private static Helpers Identify(FixtureImage image, IEnumerable<ulong>? knownEntries = null)
    {
        var helpers = new Helpers();
        Arm64InterfaceInvokeDataShape.Add(image, _ => false, helpers, Layout(), knownEntries);
        return helpers;
    }
    private static void RunDiscovery(string binary, string metadata, string[] signatures)
    {
        var image = NativeImage.Load(File.ReadAllBytes(binary), binary);
        var model = Il2CppModel.Load(image, File.ReadAllBytes(metadata), new UnityVersion(2022, 3, 62, 'f', 2));
        // Deliberately provide no signatures: complete native/API discovery must still run.
        var found = HelperDiscovery.Discover(model, Array.Empty<string>(), Console.WriteLine);
        Check(found.Helpers.At(0x1F4D06C)?.Kind == HelperKind.InterfaceInvokeDataEntry,
            "model helper discovery registers the API-proven interface invoke-data entry");
        Check(found.Helpers.At(0x1EC2A68) is
            { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true, IntArgs: 1, ReturnsValue: false },
            "model helper discovery registers the API-proven mark-only write barrier");
        Check(found.Context.NoReturn.Contains(0x1C51BF8),
            "complete 12-byte C++ begin-catch/terminate wrapper is a proven no-return CFG target");
        var signed = HelperDiscovery.Discover(model, signatures, _ => { });
        var analysis = new ProgramAnalysis(model, signed.Helpers, signed.Context);
        if (analysis.RangeOf(0x1C57598) is not { } x1Range)
            throw new Exception("actual Bus Fever x1-independent native helper has no exact function range");
        Func<ulong, bool> terminal = at => signed.Context.NoReturn.Contains(at);
        Check(Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(signed.Context,
                x1Range.Start, x1Range.End, analysis.RangeOf, 1, 1, terminal),
            "complete actual native helper 0x1C57598 never observes incoming x1 before overwrite/return");
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(signed.Context,
                x1Range.Start, x1Range.End, analysis.RangeOf, 0, 0, terminal),
            "same complete native helper rejects x0 as unused because it is read");
        foreach (ulong alias in new ulong[] { 0x1F2D6F8, 0x1F33658 })
            Check(found.Helpers.At(alias) is
                { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true, IntArgs: 1, ReturnsValue: false },
                $"model helper discovery registers complete mark-only barrier alias 0x{alias:X}");
        Console.WriteLine("model-only helper discovery smoke passed; no Recover/Lift/Emit was invoked");
    }

    private static void RunRealBinary(string path)
    {
        var image = new ElfImage(File.ReadAllBytes(path), path);
        var native = new Arm64CompleteHelperBodies(image, _ => false);
        var layout = KlassLayout.For(MetaVersion.V31_1, 8, new UnityVersion(2022, 3, 62, 'f', 2));
        var proof = Arm64InterfaceInvokeDataShape.FromExports(image.Exports, native, layout);
        var helpers = new Helpers();
        int added = Arm64InterfaceInvokeDataShape.Add(image, _ => false, helpers, layout);
        ulong? mark = Arm64MarkOnlyWriteBarrierShape.Identify(image.Exports, native.Body);
        Check(proof is { ObjectEntry: Entry, ClassEntry: 0x1F4CFDC }, "real binary interface API contract matches");
        Check(added == 1 && helpers.At(Entry)?.Kind == HelperKind.InterfaceInvokeDataEntry,
            "real binary interface entry is registered");
        Check(mark == 0x1EC2A68, "real binary mark-only barrier matches its complete public API contract");
        Console.WriteLine("real-binary interface and mark-only barrier helper smoke passed");
    }

    private static void Main(string[] args)
    {
        if (args.Length >= 3 && args[0] == "--discover")
        {
            RunDiscovery(args[1], args[2], args.Skip(3).ToArray());
            return;
        }
        if (args.Length == 1)
        {
            RunRealBinary(args[0]);
            return;
        }
        using var json = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        JsonElement fixture = json.RootElement;
        foreach (JsonElement function in fixture.GetProperty("functions").EnumerateArray())
        {
            byte[] bytes = Convert.FromHexString(function.GetProperty("bytes").GetString()!);
            Check(bytes.Length == function.GetProperty("length").GetInt32() &&
                Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == function.GetProperty("sha256").GetString(),
                "actual native complete body hash");
        }
        var image = new FixtureImage(fixture);
        Helpers found = Identify(image);
        Check(found.ByAddress.Count == 1 && found.At(Entry) is
            { Kind: HelperKind.InterfaceInvokeDataEntry, IntArgs: 3, ReturnsValue: true, NoReturn: false },
            "public API anchors exactly the effectful object-entry producer");
        foreach (ulong at in new ulong[] { 0x1F4CFDC, 0x1F02D70, 0x1EF5260, 0x1F08CC8, 0x1EE57C0, 0x1F4D0F0 })
            Check(found.At(at) == null, "class overload/public API/opaque descendants are not object-entry helpers");
        var proof = Arm64InterfaceInvokeDataShape.FromExports(image.Exports,
            new Arm64CompleteHelperBodies(image, _ => false), Layout());
        Check(proof is { ObjectEntry: Entry, ClassEntry: 0x1F4CFDC, Variance: 0x1EE57C0, Rcw: 0x1F08CC8,
            MetadataInitialize: 0x1EE05B4, Failure: 0x1F4D0F0 }, "complete role edges are bound, not address allowlisted");
        Check(Arm64InterfaceInvokeDataShape.Add(image, _ => false, found, Layout()) == 0, "registration is idempotent");
        var legacy = new Helpers();
        legacy.Add(Entry, new HelperInfo(HelperKind.InterfaceInvokeDataSlow, 3, false, true, "legacy broad lookup"));
        Check(Arm64InterfaceInvokeDataShape.Add(image, _ => false, legacy, Layout()) == 1 &&
            legacy.At(Entry)?.Kind == HelperKind.InterfaceInvokeDataEntry, "complete contract strengthens only the same legacy role");
        var conflict = new Helpers();
        conflict.Add(Entry, new HelperInfo(HelperKind.SzArrayNew, 2, false, true, "conflicting role"));
        Check(Arm64InterfaceInvokeDataShape.Add(image, _ => false, conflict, Layout()) == 0 &&
            conflict.At(Entry)?.Kind == HelperKind.SzArrayNew, "conflicting recognized kind is not silently replaced");

        void Reject(string label, Action<FixtureImage> change)
        {
            var bad = new FixtureImage(fixture); change(bad);
            Check(Identify(bad).At(Entry) == null, label); _mutations++;
        }
        // Every instruction used for the semantic/ABI proof is exact except link-time branch
        // relocations. Flipping their low target bit points inside a body and must fail the FDE gate.
        foreach (ulong at in new ulong[] { 0x1F02D70, 0x1EF5260, Entry, 0x1F4CFDC, 0x1F02514,
            0x1F02CF4, 0x1F0FC98, 0x1F02D00, 0x1F0FF04, 0x1ECA808, 0x1F0FDF0, 0x1F3C2DC })
        {
            int count = checked((int)(image.FunctionTable.Single(f => f.Start == at).End - at) / 4);
            for (int i = 0; i < count; i++)
            {
                ulong instruction = at + (ulong)i * 4;
                Reject($"proof word 0x{instruction:X} changed", bad => bad.Word(instruction, bad.U32(instruction) ^ 1U));
            }
        }
        Reject("public method slot must be ushort", im => im.Word(0x1EF5260 + 16 * 4, 0xB9405262));
        Reject("entry MethodInfo load must be pointer width", im => im.Word(0x1EF5260 + 34 * 4, 0xB9400114));
        Reject("class slow slot addition must truncate to ushort", im => im.Word(0x1F4CFDC + 32 * 4, 0x0B134108));
        Reject("normal return keeps the entry register", im => im.Word(Entry + 26 * 4, 0xAA1603E0));
        Reject("RCW flag test cannot disappear", im => im.Word(Entry + 12 * 4, 0xD503201F));
        Reject("failure call is part of the whole object body", im => im.Word(Entry + 32 * 4, 0xD65F03C0));
        Reject("object lookup cannot be substituted by nullable class lookup", im => im.Word(0x1EF5260 + 27 * 4, Branch(0x1EF5260 + 27 * 4, 0x1F4CFDC, true)));
        foreach (string export in new[] { "il2cpp_object_get_virtual_method", "il2cpp_method_get_class", "il2cpp_class_is_interface", "il2cpp_method_get_flags" })
            Reject("missing public anchor " + export, im => im.Exports.Remove(export));
        Reject("wrong public lookup anchor", im => im.Exports["il2cpp_object_get_virtual_method"] = 0x1F02CF4);
        foreach (ulong at in new ulong[] { 0x1F02D70, 0x1EF5260, Entry, 0x1F4CFDC, 0x1F08CC8, 0x1EE57C0,
            0x1EE05B4, 0x1F4D0F0, 0x1F3C348, 0x1F02514 })
            Reject($"missing whole FDE 0x{at:X}", im => im.FunctionTable.RemoveAll(f => f.Start == at));
        Reject("object extra code is not a prefix match", im => im.Extent(Entry, 136));
        Reject("public API truncated before final ordinary-vtable branch", im => im.Extent(0x1EF5260, 192));
        Reject("conflicting FDE length", im => im.FunctionTable.Add(new FunctionRange(Entry, Entry + 128, 0)));
        Reject("chained FDE collision", im => im.FunctionTable.Add(new FunctionRange(Entry, Entry + 132, 0, true)));
        Reject("partial writable code alias", im => im.Sections.Add(new ImageSection("partial", Entry + 1, 1, SectionFlags.Read | SectionFlags.Write)));
        Reject("partial executable code alias", im => im.Sections.Add(new ImageSection("partial", Entry + 1, 1, SectionFlags.Read | SectionFlags.Execute)));
        Reject("native body must be readable", im => im.FlagsAt(Entry, SectionFlags.Execute));
        Reject("native body must be executable", im => im.FlagsAt(Entry, SectionFlags.Read));
        Reject("zero-fill code is not frozen native", im => im.FlagsAt(Entry, SectionFlags.Read | SectionFlags.Execute | SectionFlags.ZeroFill));
        Reject("interior exported entry", im => im.Exports["interior"] = Entry + 4);
        Reject("interior symbol entry", im => im.Symbols[Entry + 4] = "interior");
        Check(Identify(image, [Entry + 4]).At(Entry) == null, "full caller-model FunctionStarts gates interior entries");
        Check(Arm64InterfaceInvokeDataShape.Add(image, at => at == Entry, new Helpers(), Layout()) == 0, "managed function cannot be reclassified");
        var wrongLayout = Layout(); wrongLayout.VTable += 8;
        Check(Arm64InterfaceInvokeDataShape.Add(image, _ => false, new Helpers(), wrongLayout) == 0, "different class layout is unresolved");
        var unaligned = new FixtureImage(fixture, 1);
        Check(Identify(unaligned).ByAddress.Count == 0, "copied FDE/API addresses +1 are not legal ARM64 entries");
        var moved = new FixtureImage(fixture, 0x1000000);
        Check(Identify(moved).At(Entry + 0x1000000)?.Kind == HelperKind.InterfaceInvokeDataEntry,
            "whole native proof survives relocation and contains no address allowlist");
        var aliases = new FixtureImage(fixture);
        const ulong alias = 0x1F60000;
        aliases.AddFunction(alias, [Branch(alias, Entry)]);
        aliases.AddFunction(alias + 8, [0x2A0203E2, Branch(alias + 12, Entry)]);
        aliases.AddFunction(alias + 20, [Branch(alias + 20, Entry, true), 0xD65F03C0]);
        aliases.AddFunction(alias + 32, [Branch(alias + 32, Entry), 0xD503201F]);
        aliases.AddFunction(alias + 48, [Branch(alias + 48, alias + 52)]);
        aliases.AddFunction(alias + 52, [Branch(alias + 52, alias + 48)]);
        Helpers withAliases = Identify(aliases);
        Check(withAliases.At(alias)?.Kind == HelperKind.InterfaceInvokeDataEntry, "whole B-only unchanged-argument alias accepted");
        foreach (ulong refused in new ulong[] { alias + 8, alias + 20, alias + 32, alias + 48, alias + 52 })
            Check(withAliases.At(refused) == null, "argument transform/BL/prefix/cycle not promoted by broad thunk logic");

        // Resolve has its own reachable-CFG thunk shortcut. It must not bypass the complete-body
        // registration gate when the bytes after a B are unreachable, or the alias has no FDE.
        aliases.AddFunction(alias + 64, [Branch(alias + 64, Entry)]);
        aliases.FunctionTable.RemoveAll(f => f.Start == alias + 64);
        aliases.AddFunction(alias + 72, [Branch(alias + 72, alias + 80), 0xD503201F]);
        aliases.AddFunction(alias + 80, [0xD65F03C0]);
        withAliases.Add(alias + 80, new HelperInfo(HelperKind.ClassInitSlow, 1, false, true, "other helper contract"));
        var aliasProgram = new ProgramAnalysis(EmptyModel(aliases), withAliases);
        Check(aliasProgram.Resolve(alias).Helper?.Kind == HelperKind.InterfaceInvokeDataEntry, "strict registered alias resolves by its own address");
        Check(aliasProgram.Resolve(alias + 32).Helper == null, "reachable one-instruction CFG does not promote an eight-byte entry prefix");
        Check(aliasProgram.Resolve(alias + 64).Helper == null, "reachable one-instruction CFG does not promote an alias without its FDE");
        Check(aliasProgram.Resolve(alias + 72).Helper?.Kind == HelperKind.ClassInitSlow, "other helper thunk behavior is unchanged");

        // Exercise actual ShapeOf and the ARM64 SeparateCounters copy. Unknown physical results do
        // not assert a managed pair; they prevent a still-live x1 from silently becoming Undef/zero.
        var program = new ProgramAnalysis(EmptyModel(image), found);
        CallShape shape = program.ShapeOf(Entry)!;
        Check(shape is { Count: 3, Returns: CallReturn.Unknown } && shape.Slots is { Count: 3 } &&
            shape.Slots.SequenceEqual(new[] { new ArgSlot(ArgSlotKind.IntReg, 0), new ArgSlot(ArgSlotKind.IntReg, 1), new ArgSlot(ArgSlotKind.IntReg, 2) }),
            "three logical arguments preserve conservative physical result lanes");
        Check(ReferenceEquals(shape, program.ShapeOf(Entry)), "shape cache keeps the conservative return contract");
        foreach (bool used in new[] { false, true })
        {
            var (fn, call) = MakeCall(used);
            var normalized = new Normalizer(program).Run(fn); DeadCode.Run(fn);
            Node[] nodes = fn.Blocks.SelectMany(b => b.Nodes).ToArray();
            Check(nodes.Count(n => n.Op == Op.Call) == 1 && nodes.Contains(call) && !call.Dead && call.Addr == 0x100C,
                "used or unused effectful helper remains once at its original call site");
            Check(normalized.HelpersRemoved == 0 && !nodes.Any(n => n.Op == Op.Idiom && n.Imm == (long)IdiomKind.InterfaceEntry),
                "new contract does not enter old pure InterfaceEntry normalization");
        }
        var laneImage = new FixtureImage(fixture);
        laneImage.AddFunction(alias, [0xA9BF7BFD, Branch(alias + 4, Entry, true), 0xF9000261, 0xA8C17BFD, 0xD65F03C0]);
        var lifter = new A64Lifter(new Context(laneImage, shape));
        Function laneFn = lifter.Lift(alias);
        Check(laneFn.Problems.Count == 0 && lifter.UnsupportedCounts.Count == 0, "physical-lane fixture lifts through production ARM64 lifter");
        Node[] lifted = laneFn.Blocks.SelectMany(b => b.Nodes).ToArray();
        Node producer = lifted.Single(n => n.Op == Op.Call);
        Node stored = lifted.Single(n => n.Op == Op.Store && n.Addr == alias + 8).In[1];
        Check(stored.Op == Op.Proj && stored.Imm == CallResult.IntReturn2 && stored.In.Length == 1 && ReferenceEquals(stored.In[0], producer),
            "x1 remains attached to its real call rather than Undef");
        DeadCode.Run(laneFn);
        Check(laneFn.Blocks.SelectMany(b => b.Nodes).Count(n => n.Op == Op.Call) == 1 && !producer.Dead && !stored.Dead,
            "DCE retains one effect and its live secondary lane");
        Console.WriteLine(JsonSerializer.Serialize(new { pass = true, checks = _checks, native_mutations = _mutations,
            scope = "public API anchored effectful interface entry; complete native boundaries and IR effect/lane preservation",
            real_model_loaded = false, transitive_callee_equivalence_proved = false, managed_dispatch_proved = false }));
    }

    private static (Function Function, Node Call) MakeCall(bool used)
    {
        var fn = new Function { Address = 0x1000, End = 0x1020, Regs = RegisterModel.Arm64 };
        var block = new Block { Id = 0, Start = 0x1000, End = 0x1020 }; fn.Blocks.Add(block);
        Node Add(Op op, VT type, params Node[] args)
        { Node n = fn.NewNode(op, type, block, args); n.Addr = 0x1000 + (ulong)block.Nodes.Count * 4; block.Nodes.Add(n); return n; }
        Node obj = Add(Op.Param, VT.I64); obj.Imm = 0; fn.Params[0] = obj;
        Node iface = Add(Op.Param, VT.I64); iface.Imm = 1; fn.Params[1] = iface;
        Node slot = Add(Op.Const, VT.I64); slot.Imm = 0;
        Node call = Add(Op.Call, VT.None, obj, iface, slot);
        call.Aux = new CallInfo { Target = Entry, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Node result = Add(Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        Add(Op.Return, VT.None, used ? [result] : []);
        return (fn, call);
    }

    private static Il2CppModel EmptyModel(NativeImage image)
    {
        const BindingFlags hidden = BindingFlags.Instance | BindingFlags.NonPublic;
        var meta = typeof(MetadataFile).GetConstructor(hidden, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(hidden, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }
    private static uint Branch(ulong at, ulong to, bool link = false) =>
        (link ? 0x94000000U : 0x14000000U) | ((uint)(((long)to - (long)at) / 4) & 0x03FFFFFFU);
    private sealed class Context(FixtureImage image, CallShape shape) : ILiftContext
    {
        public NativeImage Image => image;
        public bool IsFunctionStart(ulong at) => image.FunctionTable.Any(f => f.Start == at);
        public ulong NextFunctionStart(ulong at) => image.FunctionTable.Where(f => f.Start > at).Select(f => f.Start).DefaultIfEmpty(0UL).Min();
        public bool IsNoReturn(ulong at) => false;
        public CallShape? ShapeOf(ulong at) => at == Entry ? shape : null;
    }
}

internal sealed class FixtureImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal FixtureImage(JsonElement fixture, ulong delta = 0)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        var pieces = fixture.GetProperty("functions").EnumerateArray().Select(f =>
            (Address: f.GetProperty("address").GetUInt64() + delta, Bytes: Convert.FromHexString(f.GetProperty("bytes").GetString()!))).ToArray();
        MemoryBase = pieces.Min(p => p.Address);
        Memory = new byte[checked((int)(0x1F62000UL + delta - MemoryBase))];
        foreach (var piece in pieces)
        {
            piece.Bytes.CopyTo(Memory, checked((int)(piece.Address - MemoryBase)));
            FunctionTable.Add(new FunctionRange(piece.Address, piece.Address + (ulong)piece.Bytes.Length, 0));
            Sections.Add(new ImageSection("native", piece.Address, (ulong)piece.Bytes.Length, SectionFlags.Read | SectionFlags.Execute));
        }
        foreach (JsonProperty e in fixture.GetProperty("exports").EnumerateObject()) Exports[e.Name] = e.Value.GetUInt64() + delta;
    }
    internal void Word(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at - MemoryBase)), 4), word);
    internal void Extent(ulong at, int length)
    { int i = FunctionTable.FindIndex(f => f.Start == at); FunctionTable[i] = FunctionTable[i] with { End = at + (ulong)length }; }
    internal void FlagsAt(ulong at, SectionFlags flags)
    { int i = Sections.FindIndex(s => s.Va == at); Sections[i] = Sections[i] with { Flags = flags }; }
    internal void AddFunction(ulong at, uint[] words)
    {
        for (int i = 0; i < words.Length; i++) Word(at + (ulong)i * 4, words[i]);
        FunctionTable.Add(new FunctionRange(at, at + (ulong)words.Length * 4, 0));
        Sections.Add(new ImageSection("synthetic", at, (ulong)words.Length * 4, SectionFlags.Read | SectionFlags.Execute));
    }
}
