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

internal sealed class NativeCase
{
    internal const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    internal readonly CodeImage Image;
    internal readonly ItaniumExceptionTable Table = new();
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Object, Exception, NullException, Packet, Host;
    internal readonly MethodDef Caller, Work, NullConstructor;
    internal readonly FieldDef State;
    internal readonly TypeSig Integer;
    internal readonly ulong Root, End, Body, Pad, Cold, Result, Normal, Bad,
        BeginCatch, EndCatch, WorkTarget, NullThrow, BadThrow;
    internal readonly ulong[] Calls = new ulong[6], Pads = new ulong[4];
    internal readonly byte Register;
    internal readonly bool Split;
    internal readonly Context Code;
    internal int FullLifts;
    internal Function? Actual;
    internal string? LiftFailure;

    internal NativeCase(byte register = 23, ulong root = 0x1000, bool split = false)
    {
        Register = register; Root = root; Split = split;
        Body = root + 0x100; Cold = root + 0x600; Normal = root + 0x700;
        Pad = root + 0x800; Result = root + 0x880; Bad = root + 0x8c0; End = root + 0xb00;
        BeginCatch = root + 0x2000; EndCatch = root + 0x2010; WorkTarget = root + 0x2020;
        NullThrow = root + 0x2040; BadThrow = root + 0x2050;
        Image = new CodeImage(root);
        Model = EmptyModel(Image);
        Integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig nothing = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        var core = new AssemblyModel { Name = "System.Private.CoreLib", ImageName = "System.Private.CoreLib.dll" };
        var assembly = new AssemblyModel { Name = "ScalarStateFixture", ImageName = "ScalarStateFixture.dll" };
        TypeDef Type(int index, string space, string name, AssemblyModel owner)
        {
            var type = new TypeDef { Index = index, Namespace = space, Name = name, Assembly = owner,
                Flags = 1, Token = (uint)(0x02000001 + index) };
            type.Sig = Model.Sigs.TypeDef(type); owner.Types.Add(type); return type;
        }
        Object = Type(0, "System", "Object", core);
        Exception = Type(1, "System", "Exception", core); Exception.BaseType = Object.Sig;
        NullException = Type(2, "System", "NullReferenceException", core); NullException.BaseType = Exception.Sig;
        Packet = Type(3, "ScalarStateFixture", "Packet", assembly); Packet.BaseType = Object.Sig;
        Packet.Sizes = new RawTypeSizes(24, 8, 0, 0);
        Host = Type(4, "ScalarStateFixture", "Host", assembly); Host.BaseType = Object.Sig;
        State = new FieldDef { Index = 0, Name = "State", Token = 0x04000001, DeclaringType = Packet,
            Type = Integer, Offset = 16, Attrs = 6 }; Packet.Fields = [State];
        Caller = new MethodDef { Index = 0, Name = "Run", Token = 0x06000001, Address = Root,
            DeclaringType = Host, Flags = 6 | MethodDef.Static, ReturnType = Integer, Parameters =
            [new ParamDef { Position = 0, Name = "packet", Type = Packet.Sig },
             new ParamDef { Position = 1, Name = "failAt", Type = Integer }] };
        Work = new MethodDef { Index = 1, Name = "Work", Token = 0x06000002, Address = WorkTarget,
            DeclaringType = Host, Flags = 6 | MethodDef.Static, ReturnType = nothing, Parameters =
            [new ParamDef { Position = 0, Name = "site", Type = Integer },
             new ParamDef { Position = 1, Name = "failAt", Type = Integer },
             new ParamDef { Position = 2, Name = "packet", Type = Packet.Sig }] };
        NullConstructor = new MethodDef { Index = 2, Name = ".ctor", Token = 0x06000003,
            DeclaringType = NullException, Flags = 6, ReturnType = nothing };
        Host.Methods = [Caller, Work]; NullException.Methods = [NullConstructor];
        Model.Types = [Object, Exception, NullException, Packet, Host];
        Model.Methods = [Caller, Work, NullConstructor]; Model.Fields = [State]; Model.Assemblies = [core, assembly];
        Model.MethodsByAddress[Root] = [Caller]; Model.MethodsByAddress[WorkTarget] = [Work];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Hidden)!.GetValue(Model)!;
        foreach (TypeDef type in Model.Types) names.Add(type.FullName, type);
        var helpers = new RuntimeHelpers();
        helpers.Add(NullThrow, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "synthetic original null throw"));
        helpers.Add(BadThrow, new HelperInfo(HelperKind.Rethrow, 1, true, false, "synthetic unmatched selector"));
        Analysis = new ProgramAnalysis(Model, helpers); Code = new Context(this);

        Image.Put(Root, Move(19, 0, true));
        Image.Put(Root + 4, Move(20, 1, false));
        Image.Put(Root + 8, Load(Register, 19));
        Image.Put(Root + 12, Branch(Root + 12, Body));
        ulong at = Body;
        for (int site = 0; site < Calls.Length; site++)
        {
            if (site is 1 or 2)
            {
                Image.Put(at, site == 1 ? 0x12800000u | Register : Constant(Register, 7)); at += 4;
                Image.Put(at, Store(Register, 19)); at += 4;
            }
            Image.Put(at, Constant(0, site)); at += 4;
            Image.Put(at, Move(1, 20, false)); at += 4;
            Image.Put(at, Move(2, 19, true)); at += 4;
            Calls[site] = at; Image.Put(at, Branch(at, WorkTarget, true)); at += 4;
            if (site == 0)
            {
                Image.Put(at, 0x7100001Fu | 9u << 10 | 20u << 5); at += 4; // cmp w20,#9
                Image.Put(at, Conditional(at, Cold, 0)); at += 4;
            }
        }
        Image.Put(at, Branch(at, Normal));
        Image.Put(Normal, Move(0, Register, false)); Image.Put(Normal + 4, 0xD65F03C0u);
        Image.Put(Cold, Branch(Cold, NullThrow, true));
        Image.Put(Pad, 0x7100043Fu); // cmp w1,#1
        Image.Put(Pad + 4, Conditional(Pad + 4, Bad, 1));
        Image.Put(Pad + 8, Branch(Pad + 8, BeginCatch, true));
        Image.Put(Pad + 12, Branch(Pad + 12, EndCatch, true));
        Image.Put(Pad + 16, Branch(Pad + 16, Result));
        Image.Put(Result, Move(0, Register, false)); Image.Put(Result + 4, 0xD65F03C0u);
        Image.Put(Bad, Branch(Bad, BadThrow, true));
        for (int value = 0; value < Pads.Length; value++)
        {
            ulong prefix = Root + 0x900 + (ulong)(value * 0x20);
            Pads[value] = split ? prefix + 0x10 : prefix;
            if (split) Image.Put(prefix + 0x10, Branch(prefix + 0x10, prefix));
            Image.Put(prefix, Constant(Register, value));
            Image.Put(prefix + 4, Branch(prefix + 4, Pad));
        }
        // These complete ranges also bind the fixture context's native limits.
        Image.Put(WorkTarget, 0xD65F03C0u);
        Image.FunctionTable.Add(new FunctionRange(Root, End, 0));
        Image.FunctionTable.Add(new FunctionRange(WorkTarget, WorkTarget + 4, 0));
        var sites = Calls.Select((pc, site) => new CallSite(pc, pc + 4,
            site is >= 1 and <= 4 ? Pads[site - 1] : Pad, 1, 1))
            .Append(new CallSite(Cold, Cold + 4, Pad, 1, 1)).OrderBy(s => s.Start).ToArray();
        ulong cursor = Root;
        foreach (CallSite site in sites)
        {
            if (cursor < site.Start) Table.CallSites.Add(new(cursor, site.Start, 0, 0, 0));
            Table.CallSites.Add(site); cursor = site.End;
        }
        Table.CallSites.Add(new(cursor, End, 0, 0, 0));
    }

    internal Function? Lift()
    {
        var lifter = new A64Lifter(Code);
        typeof(A64Lifter).GetField("_beginCatch", Hidden)!.SetValue(lifter, BeginCatch);
        typeof(A64Lifter).GetField("_endCatch", Hidden)!.SetValue(lifter, EndCatch);
        FullLifts++;
        try
        {
            Actual = (Function?)typeof(A64Lifter).GetMethod("LiftCore", Hidden)!.Invoke(lifter, [Root, Table]);
            LiftFailure = (string?)typeof(A64Lifter).GetField("_ehFailure", Hidden)!.GetValue(lifter);
            return Actual;
        }
        catch (TargetInvocationException error) when (error.InnerException != null)
        { System.Runtime.ExceptionServices.ExceptionDispatchInfo.Capture(error.InnerException).Throw(); throw; }
    }

    internal (LiftedMethod Lifted, HMethod Body) Pipeline(Action<Function>? beforePasses = null)
    {
        var pipeline = new MethodPipeline(Analysis);
        typeof(MethodPipeline).GetField("_lifter", Hidden)!.SetValue(pipeline, new TableLifter(this, beforePasses));
        // This runs the production pass order, including TryPrologues. Supplying
        // an in-memory LSDA table changes only the test's machine-lifter input.
        LiftedMethod lifted = pipeline.Lift(Caller);
        var builder = new HirBuilder(Analysis, lifted);
        HMethod body = builder.Build();
        for (int round = 0; round < 4 &&
            (builder.PhiTypesRefined || builder.FrameTypesRefined || builder.DispatchRefined); round++)
        {
            builder = new HirBuilder(Analysis, lifted, builder.PhiTypes, builder.RefinedFrameTypes, builder.DispatchPhis);
            body = builder.Build();
        }
        Program.Check(!builder.PhiTypesRefined && !builder.FrameTypesRefined && !builder.DispatchRefined,
            "production HIR refinement settles within its existing bound");
        return (lifted, body);
    }

    private sealed class TableLifter(NativeCase fixture, Action<Function>? beforePasses) : IMachineLifter
    {
        public IReadOnlyDictionary<string, int> UnsupportedCounts { get; } = new Dictionary<string, int>();
        public Function Lift(ulong start)
        {
            Program.Check(start == fixture.Root, "synthetic pipeline requests only its exact original function");
            Function function = fixture.Lift() ?? throw new InvalidOperationException("native fixture refused: " + fixture.LiftFailure);
            beforePasses?.Invoke(function); return function;
        }
    }

    internal sealed class Context(NativeCase fixture) : ILiftContext
    {
        internal ulong Limit = fixture.End;
        public NativeImage Image => fixture.Image;
        public bool IsFunctionStart(ulong address) => address == fixture.Root || address >= fixture.BeginCatch;
        public ulong NextFunctionStart(ulong address) => address == fixture.Root ? Limit : address + 4;
        public bool IsNoReturn(ulong target) => target == fixture.NullThrow || target == fixture.BadThrow;
        public CallShape? ShapeOf(ulong target) => fixture.Analysis.ShapeOf(target);
    }

    internal static uint Move(byte to, byte from, bool wide) => (wide ? 0xAA0003E0u : 0x2A0003E0u) | (uint)from << 16 | to;
    internal static uint Constant(byte register, int value) => 0x52800000u | (uint)(ushort)value << 5 | register;
    internal static uint Load(byte register, byte address) => 0xB9400000u | 4u << 10 | (uint)address << 5 | register;
    internal static uint Store(byte register, byte address) => 0xB9000000u | 4u << 10 | (uint)address << 5 | register;
    internal static uint Branch(ulong pc, ulong target, bool link = false) => (link ? 0x94000000u : 0x14000000u) |
        ((uint)(((long)target - (long)pc) >> 2) & 0x03ffffffu);
    internal static uint Conditional(ulong pc, ulong target, uint condition) => 0x54000000u |
        (((uint)(((long)target - (long)pc) >> 2) & 0x7ffffu) << 5) | condition;

    private static Il2CppModel EmptyModel(NativeImage image)
    {
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Hidden, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Hidden, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([image, MetaVersion.V31_1]);
        return new Il2CppModel(image, metadata, binary);
    }
}

internal sealed class CodeImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal CodeImage(ulong root)
    {
        MemoryBase = root; Memory = new byte[0x3000];
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        Sections.Add(new(".text", root, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
    }
    internal void Put(ulong pc, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(
        Memory.AsSpan(checked((int)(pc - MemoryBase)), 4), word);
}
