using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class Fixture
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
    internal readonly Image Image = new();
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Object, Host, Pair, Carrier, Target, Probe;
    internal readonly MethodDef Caller, Produce, After, Fail;
    internal readonly Function Function;
    internal readonly Block Entry, Success, Failure;
    internal readonly Node Stack, Tracking, Condition, ProduceCall, Branch;
    internal readonly Node[] Stores, Loads, CopyStores;
    internal readonly Node Result;
    internal readonly int ResultIndex;

    internal Fixture(int resultIndex = 2, bool sameBlock = false)
    {
        ResultIndex = resultIndex;
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, MetaVersion.V31_1]);
        Model = new Il2CppModel(Image, metadata, binary);
        TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4), reference = Model.Sigs.Primitive(Il2CppTypeEnum.Object),
            text = Model.Sigs.Primitive(Il2CppTypeEnum.String), boolean = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean),
            none = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        var assembly = new AssemblyModel { Name = "StackZeroRuntime", ImageName = "StackZeroRuntime.dll" };
        TypeDef Type(int index, string name, int size = 0)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "StackZeroRuntime", Assembly = assembly,
                Flags = 1 | (size == 0 ? 0u : TypeDef.Sealed | TypeDef.SequentialLayout), IsValueType = size != 0 };
            type.Sig = Model.Sigs.TypeDef(type);
            if (size != 0) type.Sizes = new RawTypeSizes(checked((uint)(size + 16)), size, 0, 0);
            return type;
        }
        Object = Type(0, "Object"); Object.Namespace = "System";
        Host = Type(1, "Host"); Pair = Type(2, "Pair", 8); Carrier = Type(3, "Carrier", 24);
        Target = Type(4, "Target", 32); Probe = Type(5, "Probe");
        Host.BaseType = Object.Sig; Probe.BaseType = Object.Sig;
        Model.Types = [Object, Host, Pair, Carrier, Target, Probe];
        var fields = new List<FieldDef>();
        void Fields(TypeDef owner, params (string Name, TypeSig Type, int Offset)[] values)
        {
            owner.Fields = values.Select(v => new FieldDef { Index = fields.Count + Array.IndexOf(values, v), Name = v.Name,
                DeclaringType = owner, Type = v.Type, Offset = 16 + v.Offset, Attrs = 6 }).ToArray();
            fields.AddRange(owner.Fields);
        }
        Fields(Pair, ("X", integer, 0), ("Y", integer, 4));
        Fields(Carrier, ("List", reference, 0), ("Index", integer, 8), ("Version", integer, 12), ("Current", Pair.Sig, 16));
        Fields(Target, ("A", text, 0), ("B", text, 8), ("C", text, 16), ("Tracking", text, 24));
        Model.Fields = fields.ToArray();
        MethodDef Method(int index, string name, TypeDef owner, ulong address, TypeSig returned) =>
            new() { Index = index, Name = name, DeclaringType = owner, Address = address, ReturnType = returned,
                Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot };
        Caller = Method(0, "Call", Host, 0x1000, text);
        Caller.Parameters = [new ParamDef { Position = 0, Name = "tracking", Type = text },
            new ParamDef { Position = 1, Name = "fail", Type = boolean }];
        Produce = Method(1, "Produce", Probe, 0x1800, Carrier.Sig);
        After = Method(2, "After", Probe, 0x1810, none); Fail = Method(3, "Fail", Probe, 0x1820, none);
        Host.Methods = [Caller]; Probe.Methods = [Produce, After, Fail]; Model.Methods = [Caller, Produce, After, Fail];
        foreach (MethodDef method in Model.Methods) Model.MethodsByAddress[method.Address] = [method];
        Analysis = new ProgramAnalysis(Model, new RuntimeHelpers());
        Entry = new Block { Id = 0, Start = 0x1000, End = 0x1020 };
        Success = new Block { Id = 1, Start = 0x1020, End = 0x1040 };
        Failure = new Block { Id = 2, Start = 0x1040, End = 0x1050 };
        Function = new Function { Address = 0x1000, End = 0x1050, Regs = RegisterModel.Arm64,
            Blocks = sameBlock ? [Entry] : [Entry, Success, Failure] };
        Stack = Param(31); Tracking = Param(0); Condition = Param(1);
        Node resultAddress = Address(Entry, -96, 0x1000);
        ProduceCall = Put(Entry, Op.Call, VT.None, 0x1004, resultAddress, Constant(0));
        ProduceCall.Aux = new CallInfo { Target = Produce.Address,
            Slots = [new(ArgSlotKind.IntReg, 8), new(ArgSlotKind.IntReg, 0)] };
        Image.Word(0x1004, Bl(0x1004, Produce.Address));
        Stores = new Node[4]; Loads = new Node[4]; CopyStores = new Node[4];
        for (int i = 0; i < 4; i++)
            Stores[i] = Put(Entry, Op.Store, VT.None, 0x1010, Address(Entry, -96 + 8 * i, 0x1010), i < 3 ? Constant(0) : Tracking);
        Image.Word(0x1010, 0xAD0107E0u); // original STP Q0,Q1,[SP,#32]: four separately tracked words
        Block read = sameBlock ? Entry : Success;
        if (!sameBlock)
        {
            Node flag = Put(Entry, Op.Trunc, VT.I32, 0x1018, Condition);
            Node condition = Put(Entry, Op.CmpNe, VT.I1, 0x1018, flag, Constant(0, VT.I32));
            Branch = Put(Entry, Op.Branch, VT.None, 0x1018, condition);
            Entry.Succs.AddRange([Failure, Success]); Failure.Preds.Add(Entry); Success.Preds.Add(Entry);
            Image.Word(0x1018, 0x35000141u);
        }
        else Branch = ProduceCall;
        for (int i = 0; i < 4; i++)
            Loads[i] = Put(read, Op.Load, VT.I64, 0x1020, Address(read, -96 + 8 * i, 0x1020));
        Image.Word(0x1020, 0xAD4107E0u); // original LDP Q0,Q1,[SP,#32]
        for (int i = 0; i < 4; i++)
            CopyStores[i] = Put(read, Op.Store, VT.None, 0x1024, Address(read, -128 + 8 * i, 0x1024), Loads[i]);
        Image.Word(0x1024, 0xAD0007E0u);
        Result = Put(read, Op.Load, VT.I64, 0x1028, Address(read, -128 + 8 * resultIndex, 0x1028));
        Image.Word(0x1028, 0xF94003E0u | ((uint)resultIndex << 10));
        Node after = Put(read, Op.Call, VT.None, 0x102C, Constant(0));
        after.Aux = new CallInfo { Target = After.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Image.Word(0x102C, Bl(0x102C, After.Address));
        Put(read, Op.Return, VT.None, 0x1030, Result); Image.Word(0x1030, 0xD65F03C0u);
        if (sameBlock) Entry.End = 0x1040;
        else
        {
            Node fail = Put(Failure, Op.Call, VT.None, 0x1040, Constant(0));
            fail.Aux = new CallInfo { Target = Fail.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Image.Word(0x1040, Bl(0x1040, Fail.Address));
            Put(Failure, Op.Return, VT.None, 0x1044, Constant(0)); Image.Word(0x1044, 0xD65F03C0u);
        }
    }

    internal Node Param(int register)
    { Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n; }
    internal Node Constant(long value, VT type = VT.I64)
    { Node n = Function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
    internal Node Put(Block block, Op op, VT type, ulong address, params Node[] inputs)
    { Node n = Function.NewNode(op, type, block, inputs); n.Addr = address; block.Nodes.Add(n); return n; }
    internal Node Address(Block block, int offset, ulong pc) => Put(block, Op.Add, VT.I64, pc, Stack, Constant(offset));
    internal static uint Bl(ulong at, ulong target) => 0x94000000u | ((uint)((target - at) >> 2) & 0x03FFFFFFu);
    internal IDictionary Find() => (IDictionary)typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.StackZeroLoadForwarding")!
        .GetMethod("Find", BindingFlags.Static | BindingFlags.NonPublic)!.Invoke(null, [Function, Image])!;
    internal void InsertBeforeBranch(Op op, VT type, object? aux = null, params Node[] inputs)
    {
        Node n = Function.NewNode(op, type, Entry, inputs); n.Addr = 0x1014; n.Aux = aux;
        Entry.Nodes.Insert(Entry.Nodes.IndexOf(Branch), n);
    }
    internal HMethod NormalizeAndBuild()
    {
        new Normalizer(Analysis).Cleanup(Function);
        var lifted = new LiftedMethod { Method = Caller, Function = Function, Abi = Analysis.Abi.For(Caller, [], []),
            Normalization = new NormalizeResult(), Frame = [new FrameObject { Offset = -96, Size = 24 },
                new FrameObject { Offset = -72, Size = 8 }, new FrameObject { Offset = -128, Size = 32 }] };
        return new HirBuilder(Analysis, lifted, knownFrameTypes: new Dictionary<int, TypeSig>
            { [-96] = Carrier.Sig, [-72] = Model.Sigs.Primitive(Il2CppTypeEnum.String), [-128] = Target.Sig }).Build();
    }
}

internal sealed class Image : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal Image()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new(0x1000, 0x1050, 0));
        for (ulong pc = 0x1000; pc < 0x2000; pc += 4) Word(pc, 0xD503201Fu);
        foreach (ulong pc in new ulong[] { 0x1800, 0x1810, 0x1820 })
        { FunctionTable.Add(new(pc, pc + 4, 0)); Word(pc, 0xD65F03C0u); }
    }
    internal void Word(ulong pc, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(pc - MemoryBase), 4), word);
    internal void Width(int value) => PointerSize = value;
    internal void Architecture(CpuArch value) => Arch = value;
}
