using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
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
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    internal const ulong Root = 0x2000, Observe = 0x3000, BodyEffect = 0x3100, ReturnEffect = 0x3200, CatchEffect = 0x3300;
    internal readonly TestImage Image = new();
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly Function Function;
    internal readonly LiftedMethod Lifted;
    internal readonly TypeDef StateType, ValueType;
    internal readonly MethodDef Caller;
    internal readonly MethodDef[] Children;
    internal readonly FieldDef StateField, ValueField, RequestField;
    internal readonly Node Sp, Self, Cleanup, Pending, InitialZero, StateAddress, ThisAddress, ValueAddress;
    internal readonly Node[] PointerStores;
    internal readonly Block Initialize, InnerHandler, Body, CallBlock;
    internal readonly List<Node> Calls = [];

    internal Fixture()
    {
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, MetaVersion.V31_1]);
        Model = new Il2CppModel(Image, metadata, binary);
        var assembly = new AssemblyModel { Name = "CleanupContextExtentFixture", ImageName = "CleanupContextExtentFixture.dll" };
        TypeDef MakeType(int index, string name)
        {
            var t = new TypeDef { Index = index, Name = name, Namespace = "CleanupContextExtentFixture", Assembly = assembly,
                Flags = 1 | TypeDef.SequentialLayout }; t.Sig = Model.Sigs.TypeDef(t); return t;
        }
        TypeDef obj = MakeType(0, "Object"); obj.Namespace = "System";
        StateType = MakeType(1, "State"); StateType.IsValueType = true; StateType.Sizes = new RawTypeSizes(64, 48, 0, 0);
        ValueType = MakeType(2, "View"); ValueType.BaseType = obj.Sig;
        TypeDef request = MakeType(3, "Request"); request.BaseType = obj.Sig;
        Model.Types = [obj, StateType, ValueType, request];
        TypeSig i4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4), f4 = Model.Sigs.Primitive(Il2CppTypeEnum.R4),
            nothing = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        StateField = new FieldDef { Index = 0, DeclaringType = StateType, Name = "State", Type = i4, Offset = 16, Attrs = 6 };
        ValueField = new FieldDef { Index = 1, DeclaringType = StateType, Name = "View", Type = ValueType.Sig, Offset = 40, Attrs = 6 };
        RequestField = new FieldDef { Index = 2, DeclaringType = StateType, Name = "Request", Type = request.Sig, Offset = 56, Attrs = 6 };
        Model.Fields = [StateField, ValueField, RequestField]; StateType.Fields = Model.Fields;
        Caller = new MethodDef { Index = 0, DeclaringType = StateType, Name = "MoveNext", Address = 0x1000,
            Flags = 6, ReturnType = nothing, Slot = MethodDef.InvalidSlot };
        Children = Enumerable.Range(0, 3).Select(i => new MethodDef { Index = i + 1, DeclaringType = ValueType,
            Name = new[] { "SetOrder", "SetProgress", "Close" }[i], Address = 0x2200UL + (ulong)i * 0x100,
            Flags = 6, ReturnType = nothing, Slot = MethodDef.InvalidSlot,
            Parameters = i == 2 ? [] : [new ParamDef { Index = i, Position = 0, Name = "value", Type = i == 0 ? i4 : f4 }] }).ToArray();
        StateType.Methods = [Caller]; ValueType.Methods = Children; Model.Methods = [Caller, .. Children];
        foreach (MethodDef method in Model.Methods) Model.MethodsByAddress[method.Address] = [method];
        var helpers = new RuntimeHelpers();
        helpers.Add(0x2500, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "null throw"));
        helpers.Add(0x2600, new HelperInfo(HelperKind.Throw, 2, true, false, "pending throw"));
        Image.Bytes(Root, Convert.FromHexString("fe4fbfa9080440f9f30300aa080140b98803f836680a40f9080140f9081540f9880300b4690e40f9200140f9200300b4081940b909b040b91f01096b2102005408008012010080121f2c03391f24033908ac00b9a1db1794680e40f9000140f9800100b400a840bd00d8215e86d91794680e40f9000140f9c00000b427da1794600240f9800000b5fe4fc1a8c0035fd6b2550b94af550b94"));
        ulong[] targets = [0x2200, 0x2300, 0x2400, 0x2500, 0x2600]; int[] offsets = [0x54, 0x6C, 0x7C, 0x90, 0x94];
        for (int i = 0; i < targets.Length; i++) Image.Branch(Root + (ulong)offsets[i], targets[i], link: true);
        Analysis = new ProgramAnalysis(Model, helpers);
        var entry = new Block { Id = 0, Start = 0x1000, End = 0x1040 };
        var sources = new Block { Id = 1, Start = 0x1040, End = 0x1060, Scope = 0 };
        var gate = new Block { Id = 2, Start = 0x1080, End = 0x1080, Scope = 0 };
        Initialize = new Block { Id = 3, Start = 0x1080, End = 0x109C, Scope = 2 };
        Body = new Block { Id = 4, Start = 0x10C0, End = 0x1200, Scope = 2 };
        CallBlock = new Block { Id = 5, Start = 0x1200, End = 0x1220, Scope = 0 };
        InnerHandler = new Block { Id = 6, Start = 0x1300, End = 0x1310, Scope = 3 };
        var outerHandler = new Block { Id = 7, Start = 0x1380, End = 0x13A0, Scope = 1 };
        Function = new Function { Address = 0x1000, End = 0x1400, Regs = RegisterModel.Arm64,
            Blocks = [entry, sources, gate, Initialize, Body, CallBlock, InnerHandler, outerHandler],
            TryRegions = [new TryRegionInfo { Index = 0, Outer = -1, Funclet = outerHandler.Start },
                          new TryRegionInfo { Index = 1, Outer = 0, Funclet = InnerHandler.Start }] };
        Sp = Function.NewNode(Op.Param, VT.I64, null); Sp.Imm = Function.Regs.StackPointer; Function.Params[Function.Regs.StackPointer] = Sp;
        Self = Function.NewNode(Op.Param, VT.I64, null); Function.Params[0] = Self;
        Image.Word(0x1000, 0xD10343FF); Image.Word(0x100C, 0xAA0003F3);
        Store(entry, -104, Self, 0x1010); NativeStore(0x1010, -104, 8, 0);
        Gate(entry, 0, outerHandler, sources);
        Node state = Put(sources, Op.Load, VT.I32, 0x1040, Self); Image.Word(0x1040, 0xB9400268);
        Store(sources, -108, state, 0x1044); NativeStore(0x1044, -108, 4, 8);
        Node valueAddress = Put(sources, Op.Add, VT.I64, 0, Self, Constant(24));
        Node value = Put(sources, Op.Load, VT.I64, 0x1048, valueAddress); Image.Word(0x1048, 0xF9400E68);
        Store(sources, -120, value, 0x104C); NativeStore(0x104C, -120, 8, 8);
        Jump(sources, gate); Gate(gate, 1, InnerHandler, Initialize);
        StateAddress = Address(Initialize, -108); ThisAddress = Address(Initialize, -104); ValueAddress = Address(Initialize, -120);
        InitialZero = Store(Initialize, -176, Constant(0), 0x1090);
        PointerStores = [Store(Initialize, -168, StateAddress, 0x1090), Store(Initialize, -160, ThisAddress, 0x1094),
                         Store(Initialize, -152, ValueAddress, 0x1094)];
        Image.Word(0x1080, AddSp(9, 100)); Image.Word(0x1084, AddSp(10, 104)); Image.Word(0x1088, AddSp(11, 88));
        Image.Word(0x108C, 0x7100111F); Image.Word(0x1090, 0xA90227FF); Image.Word(0x1094, 0xA9032FEA);
        Jump(Initialize, Body);
        Store(Body, -144, value, 0x10C0); Store(Body, -136, Constant(unchecked((long)0xAABBCCDDEEFF0011UL)), 0x10C4);
        Call(Body, Observe, 0x10D0, Address(Body, -144));
        Node requestAddress = Put(Body, Op.Add, VT.I64, 0, Self, Constant(40));
        Node requestValue = Put(Body, Op.Load, VT.I64, 0x10D4, requestAddress); Image.Word(0x10D4, 0xF9401668);
        Store(Body, -144, requestValue, 0x10D8); Store(Body, -136, Constant(unchecked((long)0xFFEEDDCCBBAA0099UL)), 0x10DC);
        Call(Body, Observe, 0x10E0, Address(Body, -144));
        Call(Body, BodyEffect, 0x10E8); Jump(Body, CallBlock);
        Image.Word(0x1200, AddSp(0, 32));
        Cleanup = Call(CallBlock, Root, 0x1204, Address(CallBlock, -176), Constant(77), Constant(unchecked((long)0x80000000), VT.I32));
        ((CallInfo)Cleanup.Aux!).Slots[2] = new ArgSlot(ArgSlotKind.FloatReg, 0);
        Node low = Put(CallBlock, Op.Proj, VT.I64, 0x1204, Cleanup); low.Imm = CallResult.IntReturn;
        Node high = Put(CallBlock, Op.Proj, VT.I64, 0x1204, Cleanup); high.Imm = CallResult.IntReturn2;
        Call(CallBlock, ReturnEffect, 0x1210, low, high); Put(CallBlock, Op.Return, VT.None, 0x1218);
        Node wrapper = Put(InnerHandler, Op.Idiom, VT.I64, 0x1300); wrapper.Imm = (long)IdiomKind.CaughtWrapper; wrapper.Aux = 1;
        Node exception = Put(InnerHandler, Op.Load, VT.I64, 0x1304, wrapper); Image.Word(0x1304, 0xF9400008);
        Pending = Store(InnerHandler, -176, exception, 0x1308); NativeStore(0x1308, -176, 8, 8); Jump(InnerHandler, CallBlock);
        Node outer = Put(outerHandler, Op.Idiom, VT.I64, 0x1380); outer.Imm = (long)IdiomKind.CaughtWrapper; outer.Aux = 0;
        Node caught = Put(outerHandler, Op.Load, VT.I64, 0x1384, outer); Call(outerHandler, CatchEffect, 0x1388, caught);
        Put(outerHandler, Op.Return, VT.None, 0x1390);
        Lifted = new LiftedMethod { Method = Caller, Function = Function, Abi = Analysis.Abi.For(Caller, [], []), Normalization = new NormalizeResult() };
    }

    internal Node Constant(long value, VT type = VT.I64)
    { Node n = Function.NewNode(Op.Const, type, null); n.Imm = value; return n; }
    internal Node Put(Block block, Op op, VT type, ulong pc, params Node[] inputs)
    { Node n = Function.NewNode(op, type, block, inputs); n.Addr = pc; if (block.Terminator != null) block.Nodes.Insert(block.Nodes.Count - 1, n); else block.Nodes.Add(n); return n; }
    internal Node Address(Block block, int at) => Put(block, Op.Add, VT.I64, 0, Sp, Constant(at));
    internal Node Store(Block block, int at, Node value, ulong pc) => Put(block, Op.Store, VT.None, pc, Address(block, at), value);
    internal Node Call(Block block, ulong target, ulong pc, params Node[] args)
    {
        Node n = Put(block, Op.Call, VT.None, pc, args);
        n.Aux = new CallInfo { Target = target, Slots = args.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        Image.Branch(pc, target, true); Calls.Add(n); return n;
    }
    private void Gate(Block block, int region, Block handler, Block next)
    {
        Node n = Put(block, Op.Idiom, VT.I1, 0); n.Imm = (long)IdiomKind.TryEntry; n.Aux = region;
        Put(block, Op.Branch, VT.None, 0, n); Edge(block, handler); Edge(block, next);
    }
    private void Jump(Block from, Block to) { Put(from, Op.Jump, VT.None, from.End == from.Start ? from.Start : from.End - 4); Edge(from, to); }
    internal static void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    internal static uint AddSp(int rd, int imm) => 0x910003E0u | (uint)(imm << 10) | (uint)rd;
    internal void NativeStore(ulong pc, int offset, int size, int rd) => Image.Word(pc,
        (size == 8 ? 0xF90003E0u : 0xB90003E0u) | (uint)((offset + 208) / size << 10) | (uint)rd);
    internal object? Capture()
    {
        Type t = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.CleanupContextFrameExtent", true)!;
        var map = (IDictionary)t.GetMethod("Capture", All)!.Invoke(null, [Analysis, Lifted])!;
        return map.Contains(Cleanup) ? map[Cleanup] : null;
    }
    internal static int Extent(object? proof, Node call, int input) => proof == null ? -1 :
        (int)proof.GetType().GetMethod("Of", All)!.Invoke(proof, [call, input])!;
    internal int Split(object? proof, params int[] slots) => StackSplitting.Run(Function, slots,
        (call, input) => call.Aux is CallInfo { Target: Observe } && input == 0 ? 16 : Extent(proof, call, input),
        readsOnly: (call, _) => call.Aux is CallInfo { Target: Observe });
}

internal sealed class TestImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal TestImage()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x3000];
        Sections.Add(new ImageSection(".text", 0x1000, 0x3000, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new FunctionRange(0x1000, 0x1400, 0)); FunctionTable.Add(new FunctionRange(0x2000, 0x2098, 0));
        foreach (ulong at in new ulong[] { 0x2200, 0x2300, 0x2400, 0x2500, 0x2600, 0x3000, 0x3100, 0x3200, 0x3300 })
            FunctionTable.Add(new FunctionRange(at, at + 4, 0));
        for (ulong at = 0x1000; at < 0x4000; at += 4) Word(at, 0xD503201F);
        foreach (var f in FunctionTable.Where(f => f.Start != 0x1000 && f.Start != 0x2000)) Word(f.Start, 0xD65F03C0);
    }
    internal void Word(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(at - MemoryBase), 4), word);
    internal void Bytes(ulong at, byte[] bytes) => bytes.CopyTo(Memory, (int)(at - MemoryBase));
    internal void Branch(ulong at, ulong target, bool link) => Word(at,
        (link ? 0x94000000u : 0x14000000u) | ((uint)((unchecked((long)target - (long)at)) >> 2) & 0x03FFFFFFu));
}
