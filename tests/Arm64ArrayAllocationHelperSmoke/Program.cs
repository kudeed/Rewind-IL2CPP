using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Reflection;
using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using Helpers = Rewind.Analysis.Runtime.RuntimeHelpers;

internal static class Program
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks;
    internal static void Check(bool condition, string text) { if (!condition) throw new Exception(text); _checks++; }
    private static void Main(string[] args)
    {
        if (args.SequenceEqual(new[] { "--managed-constant-scope-only" }))
        {
            ManagedConstantScopeCases.Run();
            return;
        }
        if (args.SequenceEqual(new[] { "--b14-array-range-only" }))
        {
            ArrayAllocationRangeCases.Run();
            return;
        }
        if (args.SequenceEqual(new[] { "--b14-array-address-only" }))
        {
            ArrayInteriorAddressCases.Run();
            return;
        }
        if (args.SequenceEqual(new[] { "--b15-shared-array-producer-only" }))
        {
            ArrayInteriorAddressCases.Run(sharedProducerOnly: true);
            return;
        }
        if (args.Length == 0) ManagedConstantScopeCases.Run();
        if (args.Length != 0) throw new ArgumentException("Expected --b14-array-range-only, --b14-array-address-only, --b15-shared-array-producer-only or no arguments");
        using JsonDocument data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "native-bodies.json")));
        JsonElement fixture = data.RootElement;
        var image = new FixtureImage(fixture);
        var helpers = Identify(image);
        Check(helpers.At(0x1EF4B38) is { Kind: HelperKind.SzArrayNew, IntArgs: 2, ReturnsValue: true, NoReturn: false,
            ArrayLengthUInt32: false, ArrayLengthNeedsRangeProof: true }, "specific core keeps size_t contract");
        Check(helpers.At(0x1F02454) is { ArrayLengthUInt32: false }, "public specific is a complete pure tail alias");
        Check(helpers.At(0x1F2D83C) is { ArrayLengthUInt32: true, ArrayLengthNeedsRangeProof: true }, "MOV w1,w1 contract survives helper registration");
        foreach (ulong at in new ulong[] { 0x1F02450, 0x1EF4B1C, 0x1F02458, 0x1EF4874, 0x1F2D844, 0x1F2D770, 0x1F2D8D0, 0x1C5AB4C })
            Check(helpers.At(at) == null, "ordinary/full/other metadata-taking runtime call is not a specific allocator or initializer");
        Check(helpers.At(0x1F2D754) is { Kind: HelperKind.MetadataInit, ReturnsValue: false }, "DMB wrapper stays the original void MetadataInit");
        Check(helpers.At(0x1F2D768) is { Kind: HelperKind.MetadataInitInline, ReturnsValue: true, IntArgs: 1 }, "no-DMB branch alias keeps real initialized-slot return");
        Check(helpers.At(0x1EE55CC) is { Kind: HelperKind.MetadataInitInline, IntArgs: 1 }, "fixed flag makes this a unary initializer");
        Check(helpers.At(0x1F0D588) == null, "two-argument core is not misclassified as unary");
        // Reproduce the branch-protected target without treating parameter narrowing as an alias.
        const uint bti = 0xD503245F;
        var protectedImage = new FixtureImage(fixture);
        protectedImage.AddFunction(0x1F30000, [bti, Branch(0x1F30004, 0x1EF4B38)]);
        protectedImage.Exports["il2cpp_array_new_specific"] = 0x1F30000;
        protectedImage.AddFunction(0x1F30010, [bti, 0x2A0103E1, Branch(0x1F30018, 0x1EF4B38)]);
        Helpers protectedHelpers = Identify(protectedImage);
        Check(protectedHelpers.At(0x1F30000) is { Kind: HelperKind.SzArrayNew, ArrayLengthUInt32: false, ArrayLengthNeedsRangeProof: true }, "BTI API tail anchor preserves size_t");
        Check(protectedHelpers.At(0x1F30010) is { Kind: HelperKind.SzArrayNew, ArrayLengthUInt32: true, ArrayLengthNeedsRangeProof: true }, "BTI narrow wrapper preserves uint32 proof");
        foreach (uint bad in new uint[] { 0xD503201F, 0xD503233F, 0xD50323BF })
        {
            protectedImage.Word(0x1F30000, bad);
            Check(Identify(protectedImage).At(0x1F30010) == null, "arbitrary hint/PAC cannot anchor array " + bad);
        }
        protectedImage.Word(0x1F30000, bti);
        protectedImage.Word(0x1F30014, 0xAA0103E1);
        Check(Identify(protectedImage).At(0x1F30010) == null, "BTI wide self move does not prove narrow length");

        var aliasFixture = new FixtureImage(fixture);
        aliasFixture.AddFunction(0x1F30000, [bti, Branch(0x1F30004, 0x1F30010)]);
        aliasFixture.AddFunction(0x1F30010, [bti, Branch(0x1F30014, 0x1EF4B38)]);
        var seeds = new Helpers();
        var seed = new HelperInfo(HelperKind.ObjectNew, 1, false, true, "independent allocation anchor");
        seeds.Add(0x1EF4B38, seed);
        Arm64CompleteHelperAliases.Add(aliasFixture, _ => false, seeds);
        Check(seeds.At(0x1F30000) is { Kind: HelperKind.ObjectNew } && seeds.At(0x1F30010) is { Kind: HelperKind.ObjectNew }, "two-level BTI aliases inherit independently proved root");
        var reverse = new Helpers();
        reverse.Add(0x1F30000, seed);
        Arm64CompleteHelperAliases.Add(aliasFixture, _ => false, reverse);
        Check(reverse.At(0x1EF4B38) is { Kind: HelperKind.ObjectNew }, "proved public entry anchors complete implementation");
        foreach (var spec in new (uint First, uint Last, string Label)[]
        {
            (0xD503201F, Branch(0x1F30004, 0x1F30010), "arbitrary NOP"),
            (0xD503233F, Branch(0x1F30004, 0x1F30010), "PAC without matching return"),
            (bti, Branch(0x1F30004, 0x1F30010, true), "BL has effects"),
            (0x2A0103E1, Branch(0x1F30004, 0x1F30010), "argument write")
        })
        {
            aliasFixture.Word(0x1F30000, spec.First); aliasFixture.Word(0x1F30004, spec.Last);
            var badSeeds = new Helpers(); badSeeds.Add(0x1EF4B38, seed);
            Arm64CompleteHelperAliases.Add(aliasFixture, _ => false, badSeeds);
            Check(badSeeds.At(0x1F30000) == null, spec.Label + " is not a transparent alias");
        }
        aliasFixture.Word(0x1F30000, bti); aliasFixture.Word(0x1F30004, Branch(0x1F30004, 0x1F30010));
        var managedSeeds = new Helpers(); managedSeeds.Add(0x1EF4B38, seed);
        Arm64CompleteHelperAliases.Add(aliasFixture, at => at == 0x1EF4B38, managedSeeds);
        Check(managedSeeds.At(0x1F30000) == null, "managed implementation cannot anchor native aliases");
        var conflict = new Helpers(); conflict.Add(0x1EF4B38, seed);
        conflict.Add(0x1F30000, seed with { Kind = HelperKind.Box, IntArgs = 2 });
        bool conflictFailed = false;
        try { Arm64CompleteHelperAliases.Add(aliasFixture, _ => false, conflict); }
        catch (InvalidDataException) { conflictFailed = true; }
        Check(conflictFailed && conflict.At(0x1F30010) == null, "conflicting anchors fail before any alias mutation");
        foreach (string defect in new[] { "missing", "overlap", "interior", "extra", "cycle" })
        {
            var badImage = new FixtureImage(fixture);
            badImage.AddFunction(0x1F30000, [bti, Branch(0x1F30004, 0x1EF4B38)]);
            if (defect == "missing") badImage.FunctionTable.RemoveAll(f => f.Start == 0x1F30000);
            if (defect == "overlap") badImage.Sections.Add(new ImageSection("writable", 0x1F30001, 1, SectionFlags.Read | SectionFlags.Write));
            if (defect == "interior") badImage.Symbols[0x1F30004] = "interior";
            if (defect == "extra") badImage.Extent(0x1F30000, 12);
            if (defect == "cycle") badImage.Word(0x1F30004, Branch(0x1F30004, 0x1F30000));
            var badSeeds = new Helpers(); badSeeds.Add(0x1EF4B38, seed);
            Arm64CompleteHelperAliases.Add(badImage, _ => false, badSeeds);
            Check(badSeeds.At(0x1F30000) == null, defect + " cannot prove alias");
        }

        var program = new ProgramAnalysis(FnFixture.EmptyModel(image), helpers);
        Check(program.ShapeOf(0x1F2D83C) is { Returns: CallReturn.Integer, Count: 2 } &&
            program.ShapeOf(0x1F2D768) is { Returns: CallReturn.Integer, Count: 1 } &&
            program.ShapeOf(0x1F2D754) is { Returns: CallReturn.Void, Count: 1 }, "real ABI shapes distinguish allocator and both initialization contracts");

        void RejectArray(string label, Action<FixtureImage> change, bool rejectCore = false)
        {
            var bad = new FixtureImage(fixture); change(bad); Helpers h = Identify(bad);
            Check(h.At(rejectCore ? 0x1EF4B38UL : 0x1F2D83CUL) == null, label);
        }
        RejectArray("wrong register is not length widening", im => im.Word(0x1F2D83C, 0x2A0003E0));
        RejectArray("64-bit self move is not uint32 contract", im => im.Word(0x1F2D83C, 0xAA0103E1));
        RejectArray("BL is not a side-effect-free alias", im => im.Word(0x1F2D840, Branch(0x1F2D840, 0x1EF4B38, true)));
        RejectArray("wrong allocation family remains unclassified", im => im.Word(0x1F2D840, Branch(0x1F2D840, 0x1EF4B1C)));
        RejectArray("extra body bytes reject prefix match", im => im.Extent(0x1F2D83C, 12));
        RejectArray("missing core extent", im => im.FunctionTable.RemoveAll(f => f.Start == 0x1EF4B38), true);
        RejectArray("conflicting core FDE", im => im.FunctionTable.Add(new FunctionRange(0x1EF4B38, 0x1EF4C64, 0)), true);
        RejectArray("chained colliding FDE", im => im.FunctionTable.Add(new FunctionRange(0x1EF4B38, 0x1EF4C68, 0, true)), true);
        RejectArray("interior known entry", im => im.Symbols[0x1EF4B3C] = "interior", true);
        RejectArray("partial writable code alias", im => im.Sections.Add(new ImageSection("overlap", 0x1EF4B39, 1, SectionFlags.Read | SectionFlags.Write)), true);
        RejectArray("missing read permission", im => im.SectionFlagsAt(0x1F2D83C, SectionFlags.Execute));
        RejectArray("missing public specific anchor", im => im.Exports.Remove("il2cpp_array_new_specific"), true);
        Check(Arm64ArrayAllocationShapes.Add(image, at => at == 0x1EF4B38, new Helpers()) == 0, "managed target cannot become a runtime allocation helper");
        Check(Arm64ArrayAllocationShapes.Add(image, _ => false, new Helpers(), [0x1EF4B3CUL]) == 0, "interior caller-model entry rejects the complete-body claim");
        // Copying all frozen bytes to FDE/API addresses +1 must not turn an illegal ARM64 entry into a helper.
        var unalignedImage = new FixtureImage(fixture, 1);
        var unalignedBodies = new Arm64CompleteHelperBodies(unalignedImage, _ => false);
        Check(unalignedBodies.Body(0x1F02455).Length == 0 && unalignedBodies.Body(0x1F2D83D).Length == 0,
            "unaligned public API and codegen-wrapper FDE entries have no accepted body");
        Check(Arm64ArrayAllocationShapes.Add(unalignedImage, _ => false, new Helpers()) == 0,
            "unaligned FDE/API addresses cannot anchor allocation helpers");
        var aliasImage = new FixtureImage(fixture);
        aliasImage.AddFunction(0x1F30000, [Branch(0x1F30000, 0x1F2D83C)]);
        aliasImage.AddFunction(0x1F30004, [Branch(0x1F30004, 0x1F30008)]);
        aliasImage.AddFunction(0x1F30008, [Branch(0x1F30008, 0x1F30004)]);
        var aliases = Identify(aliasImage);
        Check(aliases.At(0x1F30000) is { ArrayLengthUInt32: true }, "pure alias inherits the length transformation");
        Check(aliases.At(0x1F30004) == null && aliases.At(0x1F30008) == null, "cyclic aliases are not classified");

        void RejectMetadata(string label, Action<FixtureImage> change)
        {
            var bad = new FixtureImage(fixture); change(bad); Helpers h = Identify(bad);
            Check(h.At(0x1F2D768) == null && h.At(0x1EE55CC) == null, label);
        }
        RejectMetadata("changed fixed metadata flag", im => im.Word(0x1EE55CC, 0x52800001));
        RejectMetadata("changed slot write-back register", im => im.Word(0x1F0D588 + 91 * 4, im.U32(0x1F0D588 + 91 * 4) ^ 1));
        RejectMetadata("changed fast-path bit test", im => im.Word(0x1F0D588 + 8 * 4, im.U32(0x1F0D588 + 8 * 4) ^ (1U << 19)));
        RejectMetadata("changed dispatch target", im => im.Byte(0x125FE87, 0x7F));
        RejectMetadata("partial writable table alias", im => im.Sections.Add(new ImageSection("overlap", 0x125FE87, 1, SectionFlags.Read | SectionFlags.Write)));
        RejectMetadata("table lacks read permission", im => im.SectionFlagsAt(0x125FE86, SectionFlags.None));
        RejectMetadata("table has executable alias", im => im.Sections.Add(new ImageSection("code-overlap", 0x125FE88, 1, SectionFlags.Read | SectionFlags.Execute)));
        RejectMetadata("metadata core incomplete extent", im => im.Extent(0x1F0D588, 424));
        RejectMetadata("initializer wrapper extra instruction", im => im.Extent(0x1F2D754, 24));
        Check(Arm64MetadataInitializerShapes.Add(image, _ => false, new Helpers()) == 0, "unidentified wrapper does not anchor metadata semantics");
        const ulong relocation = 0x1000000;
        var moved = new FixtureImage(fixture, relocation);
        Helpers relocated = Identify(moved, relocation);
        Check(relocated.At(0x1F2D83C + relocation) is { ArrayLengthUInt32: true } &&
            relocated.At(0x1F2D768 + relocation) is { Kind: HelperKind.MetadataInitInline }, "complete proofs survive address relocation");

        using var emitted = new EmittedFixtures();
        foreach (var spec in new (string Name, ulong Target, string Mode, long Constant, bool Accepted)[]
        {
            ("NarrowSmall",0x1F2D83C,"constant",2,true), ("WideSmall",0x1EF4B38,"constant",2,true),
            ("NarrowHighBits",0x1F2D83C,"constant",0x100000002,true), ("WideHighBits",0x1EF4B38,"constant",0x100000002,false),
            ("NarrowNegative",0x1F2D83C,"constant",-1,false), ("WideNegative",0x1EF4B38,"constant",-1,false),
            ("NarrowBit31",0x1F2D83C,"constant",0x80000000,false), ("WideBit31",0x1EF4B38,"constant",0x80000000,false),
            ("NarrowUnknown",0x1F2D83C,"unknown",0,false), ("WideUnknown",0x1EF4B38,"unknown",0,false),
            ("NarrowMasked",0x1F2D83C,"narrow-mask",0,true), ("WideMasked",0x1EF4B38,"wide-mask",0,true),
            ("ArrayLength",0x1F2D83C,"array-length",0,true), ("WideArrayLength",0x1EF4B38,"array-length",0,true),
            ("SignedByte",0x1F2D83C,"signed-byte",0,false), ("SignedShort",0x1EF4B38,"signed-short",0,false),
        })
        {
            var f = FnFixture.Array(image, helpers, spec.Target, spec.Mode, spec.Constant);
            HMethod h = f.Build(); HExpr[] expressions = Expressions(h).ToArray();
            Check(expressions.OfType<HNewArray>().Count() == (spec.Accepted ? 1 : 0), spec.Name + " allocation count");
            if (spec.Accepted)
            {
                Check(h.Problems.Count == 0 && !expressions.OfType<HOpaque>().Any(), spec.Name + " proved allocation remains typed");
                emitted.Add(spec.Name, f, h);
            }
            else
            {
                Check(h.Problems.Any(p => p.Contains("effective length is not proved", StringComparison.Ordinal)), spec.Name + " unproved range remains diagnostic");
                Check(expressions.OfType<HOpaque>().Count(o => o.Text == "SzArrayNew") == 1, spec.Name + " allocation effect remains once");
            }
        }
        var wrongClass = FnFixture.Array(image, helpers, 0x1F2D83C, "constant", 2, elementClass: true);
        Check(!Expressions(wrongClass.Build()).OfType<HNewArray>().Any(), "element class may not become an array class");

        foreach (bool content in new[] { false, true })
        foreach (bool used in new[] { false, true })
        {
            var f = FnFixture.Metadata(image, helpers, 0x9000, content, used);
            HMethod h = f.Build();
            Check(Expressions(h).OfType<HOpaque>().Count(o => o.Text == "native_0x9000") == 1, "unknown callee keeps one real effect for slot address/content and used/unused result");
            Check(h.UnidentifiedNativeCalls.Count == 1 && h.Problems.Any(p => p.Contains("0x9000", StringComparison.Ordinal)), "unknown metadata-taking call remains observed and diagnosed");
            Check(!h.Notes.Any(n => n.Contains("metadata initializer", StringComparison.Ordinal)), "no unproved metadata initializer note");
        }
        foreach (bool content in new[] { false, true })
        {
            var f = FnFixture.Metadata(image, helpers, 0x1F2D768, content, true);
            NormalizeResult result = new Normalizer(f.Analysis).Run(f.Function);
            bool kept = f.Function.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Call);
            Check(kept == content, "only a proven slot address may initialize; SlotValue is already its content");
            if (!content) Check(f.Function.Blocks.SelectMany(b => b.Nodes).Single(n => n.Op == Op.Return).In[0] is { Op: Op.SlotValue, Imm: FnFixture.SlotAddress },
                "inline result becomes the initialized content of the exact original slot");
            Check((result.HelpersRemoved != 0) == !content, "normalizer removed only the known correct initializer call");
        }
        var voidInit = FnFixture.Metadata(image, helpers, 0x1F2D754, false, false);
        new Normalizer(voidInit.Analysis).Run(voidInit.Function);
        Check(!voidInit.Function.Blocks.SelectMany(b => b.Nodes).Any(n => !n.Dead && n.Op == Op.Call), "known void DMB initializer stays separately removable");
        int runtime = emitted.Run();
        Console.WriteLine(JsonSerializer.Serialize(new { pass = true, checks = _checks, emitted_runtime_cases = runtime,
            scope = "exact ARM64 array-class allocation, complete metadata result contracts, bounded effective lengths, unknown metadata-call effects", real_game_model_loaded = false }));
    }

    internal static Helpers Identify(FixtureImage image, ulong delta = 0)
    {
        var helpers = new Helpers();
        helpers.Add(0x1F2D754 + delta, new HelperInfo(HelperKind.MetadataInit, 1, false, false, "already identified native metadata initializer"));
        Arm64ArrayAllocationShapes.Add(image, _ => false, helpers);
        Arm64MetadataInitializerShapes.Add(image, _ => false, helpers);
        return helpers;
    }
    internal static uint Branch(ulong from, ulong to, bool link = false) => (link ? 0x94000000U : 0x14000000U) |
        ((uint)(((long)to - (long)from) / 4) & 0x03FFFFFFU);
    internal static IEnumerable<HExpr> Expressions(HMethod h) => h.Blocks.SelectMany(b => b.Statements).SelectMany(s => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression), HReturn { Value: { } e } => Walk(e),
        HBranch b => Walk(b.Condition), HThrow { Exception: { } e } => Walk(e), _ => []
    });
    private static IEnumerable<HExpr> Walk(HExpr e)
    {
        yield return e;
        IEnumerable<HExpr> children = e switch
        {
            HOpaque o => o.Operands, HConv c => [c.Operand], HBinary b => [b.Left,b.Right], HCompare c => [c.Left,c.Right],
            HNewArray a => [a.Length], HArrayLength a => [a.Array], HField { Object: { } o } => [o], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}

internal sealed class FixtureImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal FixtureImage(JsonElement fixture, ulong delta = 0)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        var parts = new List<(ulong Address, byte[] Bytes, bool Code)>();
        foreach (JsonElement function in fixture.GetProperty("functions").EnumerateArray())
        {
            ulong at = function.GetProperty("address").GetUInt64() + delta;
            byte[] bytes = Convert.FromHexString(function.GetProperty("bytes").GetString()!);
            Program.Check(bytes.Length == function.GetProperty("length").GetInt32() &&
                Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == function.GetProperty("sha256").GetString(), "frozen complete function hash");
            parts.Add((at,bytes,true)); FunctionTable.Add(new FunctionRange(at,at+(ulong)bytes.Length,0));
        }
        foreach (JsonElement region in fixture.GetProperty("readonly_data").EnumerateArray())
        {
            byte[] bytes = Convert.FromHexString(region.GetProperty("bytes").GetString()!);
            Program.Check(Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant() == region.GetProperty("sha256").GetString(), "frozen dispatch table hash");
            parts.Add((region.GetProperty("address").GetUInt64()+delta,bytes,false));
        }
        MemoryBase = parts.Min(p => p.Address);
        Memory = new byte[checked((int)(Math.Max(parts.Max(p => p.Address+(ulong)p.Bytes.Length),0x1F31000UL+delta)-MemoryBase))];
        foreach (var p in parts)
        {
            p.Bytes.CopyTo(Memory,checked((int)(p.Address-MemoryBase)));
            Sections.Add(new ImageSection(p.Code ? ".text" : ".rodata",p.Address,(ulong)p.Bytes.Length,SectionFlags.Read|(p.Code ? SectionFlags.Execute : SectionFlags.None)));
        }
        foreach (JsonProperty export in fixture.GetProperty("exports").EnumerateObject()) Exports[export.Name]=export.Value.GetUInt64()+delta;
    }
    internal void Word(ulong at,uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(checked((int)(at-MemoryBase)),4),word);
    internal void Byte(ulong at,byte value) => Memory[checked((int)(at-MemoryBase))]=value;
    internal void Extent(ulong at,int length)
    {
        int i=FunctionTable.FindIndex(f=>f.Start==at); FunctionRange old=FunctionTable[i]; FunctionTable[i]=old with { End=at+(ulong)length };
    }
    internal void SectionFlagsAt(ulong at,SectionFlags flags)
    { int i=Sections.FindIndex(s=>s.Va==at); Sections[i]=Sections[i] with { Flags=flags }; }
    internal void AddFunction(ulong at,uint[] words)
    {
        for(int i=0;i<words.Length;i++) Word(at+(ulong)i*4,words[i]);
        Sections.Add(new ImageSection("fixture",at,(ulong)words.Length*4,SectionFlags.Read|SectionFlags.Execute));
        FunctionTable.Add(new FunctionRange(at,at+(ulong)words.Length*4,0));
    }
}

internal sealed partial class FnFixture
{
    internal const long SlotAddress=0x6000;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly Function Function=new(){ Regs=RegisterModel.Arm64, Address=0x1000, End=0x1100 };
    internal readonly MethodDef Caller;
    private readonly Block _block=new(){ Id=0, Start=0x1000, End=0x1100 };
    private readonly TypeSig _long,_array;
    private FnFixture(FixtureImage image,Helpers helpers,bool sourceArray,bool returnedArray,bool used)
    {
        Model=EmptyModel(image); Analysis=new ProgramAnalysis(Model,helpers);
        _long=Model.Sigs.Primitive(Il2CppTypeEnum.I8); _array=Model.Sigs.SzArray(Model.Sigs.Primitive(Il2CppTypeEnum.Object));
        var host=new TypeDef { Index=1, Name="Host", Namespace="Fixture", Flags=1, Assembly=new AssemblyModel{Name="ArrayAllocationFixture"} };
        host.Sig=Model.Sigs.TypeDef(host);
        Caller=new MethodDef { Index=1, Name="Probe", DeclaringType=host, Flags=MethodDef.Static|6,
            ReturnType=used ? returnedArray ? _array : _long : Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters=[new ParamDef { Position=0, Name="input", Type=sourceArray ? _array : _long }] };
        Function.Blocks.Add(_block);
    }
    internal static FnFixture Array(FixtureImage image,Helpers helpers,ulong target,string mode,long constant,bool elementClass=false)
    {
        var f=new FnFixture(image,helpers,mode=="array-length",true,true);
        f.Cache(new MetadataUsage(UsageKind.TypeInfo,0){Type=elementClass ? f.Model.Sigs.Primitive(Il2CppTypeEnum.Object) : f._array});
        Node klass=f.Add(Op.SlotValue,VT.I64); klass.Imm=SlotAddress;
        Node input=f.Function.NewNode(Op.Param,VT.I64,null); input.Imm=0; f.Function.Params[0]=input;
        Node length;
        if(mode=="constant") length=f.Constant(constant);
        else if(mode=="narrow-mask" || mode=="wide-mask") length=f.Add(Op.And,VT.I64,input,f.Constant(mode=="narrow-mask" ? unchecked((long)0xFFFFFFFF00000007UL) : 7));
        else if(mode=="array-length")
        {
            Node address=f.Add(Op.Add,VT.I64,input,f.Constant(0x18));
            length=f.Add(Op.ZExt,VT.I64,f.Add(Op.Load,VT.I32,address));
        }
        else if(mode=="signed-byte") length=f.Add(Op.SExt,VT.I64,f.Add(Op.And,VT.I8,f.Add(Op.Trunc,VT.I8,input),f.Constant(0x80,VT.I8)));
        else if(mode=="signed-short") length=f.Add(Op.SExt,VT.I64,f.Constant(0x8000,VT.I16));
        else length=input;
        Node call=f.Call(target,klass,length); Node result=f.Add(Op.Proj,VT.I64,call); result.Imm=CallResult.IntReturn;
        f.Add(Op.Return,VT.None,result); return f;
    }
    internal static FnFixture Metadata(FixtureImage image,Helpers helpers,ulong target,bool content,bool used)
    {
        var f=new FnFixture(image,helpers,false,false,used);
        f.Cache(new MetadataUsage(UsageKind.StringLiteral,0){String="metadata-value"});
        Node slot=f.Add(content ? Op.SlotValue : Op.Const,VT.I64); slot.Imm=SlotAddress;
        Node call=f.Call(target,slot); Node result=f.Add(Op.Proj,VT.I64,call); result.Imm=CallResult.IntReturn;
        f.Add(Op.Return,VT.None,used ? [result] : []); return f;
    }
    private void Cache(MetadataUsage usage)
    {
        var cache=(ConcurrentDictionary<ulong,MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache",Program.Private)!.GetValue(Model)!;
        cache[(ulong)SlotAddress]=usage;
    }
    private Node Add(Op op,VT type,params Node[] inputs)
    { Node n=Function.NewNode(op,type,_block,inputs); n.Addr=0x1000+(ulong)_block.Nodes.Count*4; _block.Nodes.Add(n); return n; }
    private Node Constant(long value,VT type=VT.I64) { Node n=Add(Op.Const,type);n.Imm=value;return n; }
    private Node Call(ulong target,params Node[] args)
    {
        Node call=Add(Op.Call,VT.None,args); call.Aux=new CallInfo { Target=target,
            Slots=Enumerable.Range(0,args.Length).Select(i=>new ArgSlot(ArgSlotKind.IntReg,i)).ToList() }; return call;
    }
    internal HMethod Build() => new HirBuilder(Analysis,new LiftedMethod { Method=Caller,Abi=Analysis.Abi.For(Caller,[],[]),Function=Function,Normalization=new NormalizeResult() }).Build();
    internal static Il2CppModel EmptyModel(NativeImage image)
    {
        var meta=typeof(MetadataFile).GetConstructor(Program.Private,null,[typeof(byte[]),typeof(int),typeof(int)],null)!;
        var binary=typeof(Il2CppBinary).GetConstructor(Program.Private,null,[typeof(NativeImage),typeof(int)],null)!;
        return new Il2CppModel(image,(MetadataFile)meta.Invoke([System.Array.Empty<byte>(),31,MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image,MetaVersion.V31_1]));
    }
}

internal sealed class EmittedFixtures : IDisposable
{
    private readonly List<(AssemblyDefinition Assembly, string Name)> _cases = [];
    private readonly ModuleDefinition _coreModule = ModuleDefinition.ReadModule(typeof(object).Assembly.Location);
    internal void Add(string name,FnFixture f,HMethod h)
    {
        string assemblyName = "ArrayAllocation_" + Guid.NewGuid().ToString("N");
        var assembly = AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(assemblyName, new Version(1, 0)), assemblyName, ModuleKind.Dll);
        _cases.Add((assembly, name));
        ModuleDefinition module = assembly.MainModule;
        var host = new TypeDefinition("Fixture", "Host", Mono.Cecil.TypeAttributes.Public | Mono.Cecil.TypeAttributes.Abstract | Mono.Cecil.TypeAttributes.Sealed, module.TypeSystem.Object);
        module.Types.Add(host);
        var method=new MethodDefinition(name,Mono.Cecil.MethodAttributes.Public|Mono.Cecil.MethodAttributes.Static,new ArrayType(module.TypeSystem.Object));
        TypeReference input=f.Caller.Parameters[0].Type is SzArraySig ? new ArrayType(module.TypeSystem.Object) : module.TypeSystem.Int64;
        method.Parameters.Add(new ParameterDefinition("input",Mono.Cecil.ParameterAttributes.None,input)); host.Methods.Add(method);
        var emitter=new AssemblyEmitter(f.Model);
        var map=(Dictionary<MethodDef,MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods",Program.Private)!.GetValue(emitter)!;
        map.Add(f.Caller,method);
        // The synthetic native model has no class library. Supply actual CLR type and
        // constructor definitions required by the production marker writer, rather than
        // disabling markers or replacing the emitter under test.
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Program.Private)!.GetValue(f.Model)!;
        var types = (Dictionary<TypeDef, TypeDefinition>)typeof(AssemblyEmitter).GetField("_types", Program.Private)!.GetValue(emitter)!;
        var coreAssembly = new AssemblyModel { Name = _coreModule.Assembly.Name.Name };
        TypeDef MapCore(string typeName)
        {
            var actual = _coreModule.Types.Single(t => t.FullName == typeName);
            var type = new TypeDef { Name = actual.Name, Namespace = actual.Namespace, Assembly = coreAssembly };
            type.Sig = f.Model.Sigs.TypeDef(type);
            names.Add(typeName, type); types.Add(type, actual);
            return type;
        }
        MapCore("System.Object");
        var exception = MapCore("System.NotSupportedException");
        var ctor = new MethodDef { Name = ".ctor", DeclaringType = exception,
            ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.Primitive(Il2CppTypeEnum.String) }] };
        exception.Methods = [ctor];
        map.Add(ctor, types[exception].Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 1 && m.Parameters[0].ParameterType.FullName == "System.String"));
        string? error=new BodyEmitter(emitter,f.Model).Emit(f.Caller,h);
        Program.Check(error==null,"production IL emitter: "+name+" "+error);
        Program.Check(method.Body.Instructions.Count(i=>i.OpCode.Code==Code.Newarr)==1,"one emitted allocation: "+name);
        Program.Check(module.Types.Count(t => t.Name == "__Rewind") == 1, "one production marker holder per emitted module");
    }
    internal int Run()
    {
        int cases=0;
        foreach(var (assembly, name) in _cases)
        {
            using var stream = new MemoryStream(); assembly.Write(stream);
            Type host = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Fixture.Host", true)!;
            MethodInfo method=host.GetMethod(name)!;
            foreach(long input in new long[]{0,2,0x100000002,-1,long.MinValue,long.MaxValue})
            {
                bool arrayInput=name.Contains("ArrayLength",StringComparison.Ordinal);
                object argument=arrayInput ? new object[3] : input;
                int expected=arrayInput ? 3 : name.Contains("Masked",StringComparison.Ordinal) ? (int)(input&7) : 2;
                object[] first=(object[])method.Invoke(null,[argument])!;
                object[] second=(object[])method.Invoke(null,[argument])!;
                Program.Check(first.Length==expected && second.Length==expected && !ReferenceEquals(first,second) && first.All(x=>x==null),"emitted allocation length, freshness, initialization: "+name);
                cases++;
            }
            if(name.Contains("ArrayLength",StringComparison.Ordinal))
            {
                try { method.Invoke(null,[null]); throw new Exception("array length null receiver was lost"); }
                catch(TargetInvocationException ex) when(ex.InnerException is NullReferenceException) { cases++; }
            }
        }
        return cases;
    }
    public void Dispose() { foreach (var item in _cases) item.Assembly.Dispose(); _coreModule.Dispose(); }
}
