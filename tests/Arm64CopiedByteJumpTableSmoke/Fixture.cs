using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.X64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class Fixture
{
    internal const ulong Start = 0x1000, End = 0x1600, Basis = 0x1100, Jump = Basis - 4,
        Guard = Jump - 28, Data = 0x3001, Default = 0x1180;
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
    private static readonly MethodInfo ReadProof = typeof(A64Cfg).Assembly.GetType(
        "Rewind.Analysis.Arm64.Arm64CopiedByteJumpTable", true)!.GetMethod("TryRead",
            BindingFlags.Static | BindingFlags.NonPublic)!;
    internal readonly Image Image = new();
    internal readonly Context Context;
    internal readonly string Mode;
    internal readonly byte Source;
    internal readonly ulong Compare;
    internal readonly bool Effect, Unsigned, Subtract;
    internal byte[] Entries;

    internal Fixture(string mode = "copy")
    {
        Mode = mode; Context = new Context(Image);
        Source = mode == "self" ? (byte)8 : mode == "table-source" ? (byte)9 :
            mode == "store" ? (byte)0 : (byte)19;
        Effect = mode is "store" or "gap"; Unsigned = mode == "unsigned"; Subtract = mode == "sub-index";
        int gap = mode == "gap" ? 5 : Effect ? 1 : 0;
        Compare = Guard - (uint)(4 * (gap + 1));
        Entries = mode == "duplicates" ? [0, 3, 3, 9] : mode == "wide-bound" ?
            Enumerable.Range(0, 256).Select(i => (byte)(i % 4 * 3)).ToArray() :
            mode == "unsigned-entry" ? [0, 3, 130, 255] : [0, 3, 6, 9];
        if (Source != 0) Image.Word(Start, Subtract ? SubW(Source, 0, 2) : MovW(Source, 0));
        Image.Word(Compare, CmpW(Source, Entries.Length - 1));
        if (gap == 5)
        {
            Image.Word(Compare + 4, Adr(Compare + 4, 24, 0x5000, true));
            Image.Word(Compare + 8, Adr(Compare + 8, 25, 0x6000, true));
            Image.Word(Compare + 12, Adr(Compare + 12, 26, 0x7000, true));
            Image.Word(Compare + 16, 0xB9000020); // original str w0,[x1], before the unsigned branch
        }
        else if (Effect) Image.Word(Compare + 4, 0xB9000020);
        Image.Word(Guard, Branch(Guard, Default, 8));
        ulong pageAt = mode == "table-source" ? Jump - 20 : Jump - 24;
        ulong copyAt = mode == "table-source" ? Jump - 24 : Jump - 20;
        Image.Word(pageAt, Adr(pageAt, 9, Data & ~4095UL, true));
        Image.Word(copyAt, MovW(8, Source));
        Image.Word(Jump - 16, 0x91000000u | ((uint)(Data & 4095) << 10) | (9u << 5) | 9u);
        Image.Word(Jump - 12, Adr(Jump - 12, 10, Basis, false));
        Image.Word(Jump - 8, 0x3868692B); // ldrb w11,[x9,x8]
        Image.Word(Jump - 4, 0x8B0B094A); // add x10,x10,x11,lsl #2
        Image.Word(Jump, 0xD61F0140); // br x10
        for (int n = 0; n < Entries.Length; n++) Image.Byte(Data + (uint)n, Entries[n]);
        foreach (byte offset in Entries.Distinct())
        {
            Image.Word(Basis + ((uint)offset << 2), 0x52800000u | ((uint)(offset + 1) * 10 << 5));
            Image.Word(Basis + ((uint)offset << 2) + 4, 0xD65F03C0);
        }
        Image.Word(Default, 0x12800000u | (6u << 5)); // movn w0,#6 => -7
        Image.Word(Default + 4, 0xD65F03C0);
    }

    internal SortedDictionary<ulong, A64Instruction> Decoded()
    {
        var result = new SortedDictionary<ulong, A64Instruction>();
        for (ulong pc = Start; pc <= Jump; pc += 4) result.Add(pc, A64Decoder.Decode(Image.U32(pc), pc));
        return result;
    }

    internal List<ulong>? Proof(IReadOnlyCollection<ulong>? roots = null, IReadOnlyCollection<ulong>? leaders = null,
        SortedDictionary<ulong, A64Instruction>? decoded = null) =>
        (List<ulong>?)ReadProof.Invoke(null, [Context, decoded ?? Decoded(), Jump, Start, End, roots, leaders]);

    internal A64Cfg Cfg(IEnumerable<ulong>? roots = null, IEnumerable<ulong>? leaders = null) =>
        A64Cfg.Build(Context, Start, roots, leaders);

    internal ModelCase Build()
    {
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, MetaVersion.V31_1]);
        var model = new Il2CppModel(Image, metadata, binary);
        TypeSig integer = model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig input = Unsigned ? model.Sigs.Primitive(Il2CppTypeEnum.U4) : integer;
        var assembly = new AssemblyModel { Name = "CopiedByteSwitchFixture", ImageName = "CopiedByteSwitchFixture.dll" };
        var systemObject = new TypeDef { Index = 0, Name = "Object", Namespace = "System", Assembly = assembly, Flags = 1 };
        systemObject.Sig = model.Sigs.TypeDef(systemObject);
        var host = new TypeDef { Index = 1, Name = "Host", Namespace = "CopiedByteSwitchFixture", Assembly = assembly,
            Flags = 1, BaseType = systemObject.Sig };
        host.Sig = model.Sigs.TypeDef(host); model.Types = [systemObject, host];
        var method = new MethodDef { Index = 0, Name = "Call", DeclaringType = host, Address = Start,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = integer,
            Parameters = [new ParamDef { Position = 0, Name = "code", Type = input },
                new ParamDef { Position = 1, Name = "effect", Type = model.Sigs.ByRef(integer) }] };
        host.Methods = [method]; model.Methods = [method]; model.MethodsByAddress[Start] = [method];
        var analysis = new ProgramAnalysis(model, new RuntimeHelpers());
        LiftedMethod lifted = new MethodPipeline(analysis).Lift(method);
        HMethod body = new HirBuilder(analysis, lifted).Build();
        return new ModelCase(model, systemObject, host, method, lifted, body);
    }

    internal int Expected(ulong original)
    {
        uint index = unchecked((uint)original);
        if (Subtract) index = unchecked(index - 2);
        return index < Entries.Length ? (Entries[index] + 1) * 10 : -7;
    }

    internal static uint MovW(byte to, byte from) => 0x2A0003E0u | ((uint)from << 16) | to;
    internal static uint SubW(byte to, byte from, int value) => 0x51000000u | ((uint)value << 10) | ((uint)from << 5) | to;
    internal static uint CmpW(byte register, int maximum) => 0x7100001Fu | ((uint)maximum << 10) | ((uint)register << 5);
    internal static uint Branch(ulong at, ulong target, byte? condition = null)
    {
        long delta = ((long)target - (long)at) >> 2;
        return condition is byte c ? 0x54000000u | (((uint)delta & 0x7FFFFu) << 5) | c :
            0x14000000u | ((uint)delta & 0x3FFFFFFu);
    }
    internal static uint Adr(ulong at, byte to, ulong target, bool page)
    {
        long delta = page ? ((long)target - (long)(at & ~4095UL)) >> 12 : (long)target - (long)at;
        uint encoded = (uint)delta & 0x1FFFFFu;
        return (page ? 0x90000000u : 0x10000000u) | ((encoded & 3) << 29) | ((encoded >> 2) << 5) | to;
    }
}

internal sealed record ModelCase(Il2CppModel Model, TypeDef Object, TypeDef Host, MethodDef Method,
    LiftedMethod Lifted, HMethod Body);

internal sealed class Context(Image image) : ICodeContext
{
    public NativeImage Image => image;
    public bool IsFunctionStart(ulong address) => image.FunctionTable.Any(r => r.Start == address);
    public ulong NextFunctionStart(ulong address) => image.FunctionTable.Where(r => r.Start > address)
        .Select(r => r.Start).DefaultIfEmpty().Min();
    public bool IsNoReturn(ulong target) => false;
}

internal sealed class Image : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal Image()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = Fixture.Start; Memory = new byte[0x2400];
        Sections.Add(new ImageSection(".text", Fixture.Start, Fixture.End + 4 - Fixture.Start, SectionFlags.Read | SectionFlags.Execute));
        Sections.Add(new ImageSection(".rodata", 0x3000, 0x200, SectionFlags.Read));
        FunctionTable.Add(new(Fixture.Start, Fixture.End, 0)); FunctionTable.Add(new(Fixture.End, Fixture.End + 4, 0));
        for (ulong pc = Fixture.Start; pc < Fixture.End; pc += 4) Word(pc, 0xD503201F);
        Word(Fixture.End, 0xD65F03C0);
    }
    internal void Word(ulong at, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(at - MemoryBase), 4), value);
    internal void Byte(ulong at, byte value) => Memory[(int)(at - MemoryBase)] = value;
    internal void Architecture(CpuArch value) => Arch = value;
    internal void Width(int value) => PointerSize = value;
}
