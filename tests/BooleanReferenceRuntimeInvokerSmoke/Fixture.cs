using System.Buffers.Binary;
using System.Collections;
using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class Fixture
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
    internal const BindingFlags Static = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
    internal readonly Image Image = new();
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly Function Function;
    internal readonly TypeDef Object, Host, Collection, Item, Other, Markers;
    internal readonly MethodDef Remove, Wrong, Caller, Before, After;
    internal readonly FieldDef Links;
    internal readonly TypeSig Bool, Long, Int, Byte, ItemType, CollectionType;
    internal readonly MethodInst Inst;
    internal readonly Node Receiver, Argument, Sp, Record, FirstCall, FirstStore, FirstRead;
    internal readonly Node? SecondCall;
    internal readonly List<Node> Calls = [], Stores = [], Snapshots = [];
    internal readonly HashSet<GenericParam> Own = [];
    internal readonly bool Paired, Open, FieldReceiver, Nested;
    internal readonly ConcurrentDictionary<ulong, MetadataUsage?> Usages;
    internal readonly Block Entry;
    private readonly Node[] _floating = new Node[16];

    internal Fixture(string mode)
    {
        Paired = mode == "paired-field"; Open = mode == "open-field"; Nested = mode == "nested-closed"; FieldReceiver = Paired || Open || mode == "field";
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, MetaVersion.V31_1]);
        Model = new Il2CppModel(Image, metadata, binary);
        Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean); Long = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        Int = Model.Sigs.Primitive(Il2CppTypeEnum.I4); Byte = Model.Sigs.Primitive(Il2CppTypeEnum.U1);
        TypeSig voidType = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        var assembly = new AssemblyModel { Name = "BooleanInvokerFixture", ImageName = "BooleanInvokerFixture.dll" };
        TypeDef Type(int index, string name, bool generic = false)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "BooleanInvokerRuntime", Assembly = assembly, Flags = 1 };
            type.Sig = Model.Sigs.TypeDef(type);
            if (generic) type.GenericParameters = [new GenericParam { Index = index, Position = 0, Name = "T", OwnerType = type }];
            return type;
        }
        Object = Type(0, "Object"); Object.Namespace = "System";
        Host = Type(1, Open ? "Host`1" : "Host", Open); Collection = Type(2, "Collection`1", true);
        Item = Type(3, Open || Nested ? "Node`1" : "Node", Open || Nested); Other = Type(4, "Other"); Markers = Type(5, "Probe");
        Model.Types = [Object, Host, Collection, Item, Other, Markers];
        foreach (TypeDef type in Model.Types.Skip(1)) type.BaseType = Object.Sig;
        if (Open) Own.Add(Host.GenericParameters[0]);
        ItemType = Open ? Model.Sigs.GenericInst(Item, [Model.Sigs.GenericParam(Host.GenericParameters[0])]) :
            Nested ? Model.Sigs.GenericInst(Item, [Model.Sigs.Primitive(Il2CppTypeEnum.String)]) : Item.Sig;
        CollectionType = Model.Sigs.GenericInst(Collection, [ItemType]);
        TypeSig ownItem = Open || Nested ? Model.Sigs.GenericInst(Item, [Model.Sigs.GenericParam(Item.GenericParameters[0])]) : Item.Sig;
        Links = new FieldDef { Index = 0, Name = "Links", DeclaringType = Item, Offset = 16, Attrs = 6,
            Type = Model.Sigs.GenericInst(Collection, [ownItem]) };
        Item.Fields = [Links]; Model.Fields = [Links];
        Remove = new MethodDef { Index = 0, Name = "Remove", DeclaringType = Collection, Flags = 6 | MethodDef.HideBySig,
            ReturnType = Bool, Address = 0x1A00, Slot = MethodDef.InvalidSlot,
            Parameters = [new ParamDef { Position = 0, Name = "value", Type = Model.Sigs.GenericParam(Collection.GenericParameters[0]) }] };
        if (mode is "final-virtual" or "paired-field") Remove.Flags |= MethodDef.Virtual | MethodDef.Final;
        Wrong = new MethodDef { Index = 1, Name = "Wrong", DeclaringType = Collection, Flags = 6 | MethodDef.HideBySig,
            ReturnType = Bool, Address = 0x1A04, Slot = MethodDef.InvalidSlot, Parameters = Remove.Parameters };
        Caller = new MethodDef { Index = 2, Name = "Call", DeclaringType = Host, Flags = MethodDef.Static | 6,
            ReturnType = Bool, Address = 0x1000, Slot = MethodDef.InvalidSlot,
            Parameters = [new ParamDef { Position = 0, Name = "receiver", Type = FieldReceiver ? ItemType : CollectionType },
                new ParamDef { Position = 1, Name = "item", Type = ItemType }] };
        Before = new MethodDef { Index = 3, Name = "Before", DeclaringType = Markers, Flags = MethodDef.Static | 6,
            ReturnType = voidType, Address = 0x1900, Slot = MethodDef.InvalidSlot };
        After = new MethodDef { Index = 4, Name = "After", DeclaringType = Markers, Flags = MethodDef.Static | 6,
            ReturnType = voidType, Address = 0x1910, Slot = MethodDef.InvalidSlot };
        Host.Methods = [Caller]; Collection.Methods = [Remove, Wrong]; Markers.Methods = [Before, After];
        Model.Methods = [Remove, Wrong, Caller, Before, After];
        Model.MethodsByAddress[Before.Address] = [Before]; Model.MethodsByAddress[After.Address] = [After];
        Model.GenericParams = Model.Types.SelectMany(t => t.GenericParameters).ToArray();
        Usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(Model)!;
        Inst = new MethodInst { Method = Remove, ClassArguments = [ItemType] };
        Usages[0x3000] = new MetadataUsage(UsageKind.MethodRef, Remove.Index) { Method = Remove, MethodInst = Inst };
        Usages[0x3008] = new MetadataUsage(UsageKind.MethodRef, Wrong.Index)
            { Method = Wrong, MethodInst = new MethodInst { Method = Wrong, ClassArguments = [ItemType] } };
        Usages[0x3020] = new MetadataUsage(UsageKind.FieldInfo, Links.Index) { Field = Links, Type = ItemType };
        var helpers = new RuntimeHelpers();
        helpers.Add(0x1800, new HelperInfo(HelperKind.GetInstanceFieldDataPointer, 2, false, true, "exact fixture field-address helper")
        {
            MetadataFieldCallerProof = true,
            Arm64Clobbers = (A64CallClobbers)typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Runtime.Arm64MetadataFieldHelperShape")!
                .GetField("AddressClobbers", Static)!.GetValue(null)!,
        });
        Analysis = new ProgramAnalysis(Model, helpers);
        Entry = new Block { Id = 0, Start = 0x1000, End = Paired ? 0x1080UL : 0x1100UL };
        Function = new Function { Address = 0x1000, End = 0x1140, Regs = RegisterModel.Arm64, Blocks = [Entry] };
        Receiver = Param(0); Argument = Param(1); Sp = Param(Function.Regs.StackPointer); Record = Slot(0x3000);
        for (int i = 0; i < 16; i++) _floating[i] = Param(34 + i / 2 * 4 + i % 2, VT.I32);
        if (mode == "initialized")
        {
            Put(Entry, Op.Store, VT.None, 0x1008, Address(Entry, -40, 0x1004), Constant(0x1122334455667788L));
            Image.Word(0x1008, 0xF90007E9u);
        }
        Direct(Entry, Before, 0x1010);
        Node firstReceiver = FieldReceiver ? FieldRead(Entry, Receiver, 0x1030) : Receiver;
        int resultAt = mode == "low-byte" ? -40 : -36;
        (FirstCall, FirstStore, FirstRead) = Invocation(Entry, firstReceiver, Argument, 0x1060, resultAt, true, Paired);
        Node answer = Put(Entry, Op.CmpNe, VT.I1, 0x1068, Put(Entry, Op.ZExt, VT.I32, 0x1068, FirstRead), Constant(0, VT.I32));
        if (Paired)
        {
            var then = new Block { Id = 1, Start = 0x1080, End = 0x1100 };
            var done = new Block { Id = 2, Start = 0x1100, End = 0x1140 };
            Function.Blocks.Add(then); Function.Blocks.Add(done);
            Put(Entry, Op.Branch, VT.None, 0x1070, answer); Link(Entry, then, done);
            Node secondReceiver = FieldRead(then, Argument, 0x1090);
            var second = Invocation(then, secondReceiver, Receiver, 0x10C0, -40, false, false);
            SecondCall = second.Call;
            Put(then, Op.Jump, VT.None, 0x10D0); Link(then, done);
            Direct(done, After, 0x1110); Put(done, Op.Return, VT.None, 0x1120, answer);
        }
        else
        {
            Direct(Entry, After, 0x1080); Put(Entry, Op.Return, VT.None, 0x1090, answer);
        }
    }

    internal Node Constant(long value, VT type = VT.I64)
    { Node node = Function.NewNode(Op.Const, type, null); node.Imm = value; return node; }
    internal Node Param(int index, VT type = VT.I64)
    { Node node = Function.NewNode(Op.Param, type, null); node.Imm = index; Function.Params[index] = node; return node; }
    internal Node Slot(long address)
    { Node node = Function.NewNode(Op.SlotValue, VT.I64, null); node.Imm = address; return node; }
    internal Node Put(Block block, Op op, VT type, ulong pc, params Node[] inputs)
    { Node node = Function.NewNode(op, type, block, inputs); node.Addr = pc; block.Nodes.Add(node); return node; }
    internal Node Address(Block block, int offset, ulong pc) => Put(block, Op.Add, VT.I64, pc, Sp, Constant(offset));
    internal Node Insert(Node before, Op op, VT type, ulong pc, params Node[] inputs)
    {
        Block block = before.Block!; Node node = Function.NewNode(op, type, block, inputs); node.Addr = pc;
        block.Nodes.Insert(block.Nodes.IndexOf(before), node); return node;
    }
    private static void Link(Block from, params Block[] successors)
    { foreach (Block successor in successors) { from.Succs.Add(successor); successor.Preds.Add(from); } }
    private void Direct(Block block, MethodDef method, ulong pc)
    {
        Node call = Put(block, Op.Call, VT.None, pc, Constant(0));
        call.Aux = new CallInfo { Target = method.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Image.Word(pc, BranchLink(pc, method.Address));
    }
    private Node FieldRead(Block block, Node receiver, ulong pc)
    {
        Node helper = Put(block, Op.Call, VT.None, pc, receiver, Slot(0x3020));
        helper.Aux = new CallInfo { Target = 0x1800, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Image.Word(pc, BranchLink(pc, 0x1800));
        Node projection = Put(block, Op.Proj, VT.I64, pc, helper); projection.Imm = CallResult.IntReturn;
        Image.Word(pc + 4, 0xF9400002u);
        return Put(block, Op.Load, VT.I64, pc + 4, projection);
    }
    private (Node Call, Node Store, Node Read) Invocation(Block block, Node receiver, Node argument,
        ulong pc, int resultAt, bool read, bool captureOutputs)
    {
        Node table = Address(block, -48, pc - 32), result = Address(block, resultAt, pc - 28);
        Node code = Put(block, Op.Load, VT.I64, pc - 16, Record); Image.Word(pc - 16, 0xF9400020u);
        Node store = Put(block, Op.Store, VT.None, pc - 8, table, argument); Image.Word(pc - 8, 0xF90003E1u);
        Node invokerAddress = Put(block, Op.Add, VT.I64, pc - 4, Record, Constant(16));
        Node target = Put(block, Op.Load, VT.I64, pc - 4, invokerAddress); Image.Word(pc - 4, 0xF9400828u);
        var values = new List<Node> { target, code, Record, receiver, table, result, Constant(0), Constant(0), Constant(0), target };
        var slots = new List<ArgSlot> { new(ArgSlotKind.Target, 0) };
        slots.AddRange(Enumerable.Range(0, 9).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)));
        values.AddRange(_floating); slots.AddRange(Enumerable.Range(0, 16).Select(i => new ArgSlot(ArgSlotKind.FloatReg, i / 2 * 4 + i % 2)));
        var origins = new Dictionary<Node, (int Slot, Node Address)>();
        for (int i = 0; i < 4; i++)
        {
            Node address = i == 0 ? table : Address(block, -48 + i * 8, pc);
            Node load = Put(block, Op.Load, VT.I64, pc, address); values.Add(load); slots.Add(new(ArgSlotKind.Stack, i));
            origins[load] = (i, address); Snapshots.Add(load);
        }
        Node call = Put(block, Op.Call, VT.None, pc, values.ToArray()); Image.Word(pc, 0xD63F0100u);
        var info = new CallInfo { Indirect = true, Slots = slots }; call.Aux = info;
        typeof(CallInfo).GetField("SpeculativeStackInputs", Private)!.SetValue(info, origins);
        Calls.Add(call); Stores.Add(store);
        if (captureOutputs)
        {
            int[] lanes = [CallResult.FloatLane0, CallResult.FloatLane1, CallResult.Float1Lane0, CallResult.Float1Lane1,
                CallResult.Float2Lane0, CallResult.Float2Lane1, CallResult.Float3Lane0, CallResult.Float3Lane1];
            for (int i = 0; i < 8; i++)
            { Node projection = Put(block, Op.Proj, VT.I32, pc, call); projection.Imm = lanes[i]; _floating[i] = projection; }
            for (int i = 8; i < 16; i++) _floating[i] = Constant(0, VT.I32);
        }
        Node readNode = read ? Put(block, Op.Load, VT.I8, pc + 4, Address(block, resultAt, pc + 4)) : Constant(0, VT.I8);
        if (read) Image.Word(pc + 4, 0x394033E8u);
        return (call, store, readNode);
    }

    internal (HirBuilder Builder, HMethod Body) Build(IReadOnlyDictionary<int, TypeSig>? frameTypes = null)
    {
        FieldInfo ownField = typeof(HirBuilder).GetField("OwnParameters", Static)!;
        object? previous = ownField.GetValue(null); var previousLayouts = Analysis.Layouts.ReferenceParameters;
        ownField.SetValue(null, Own); Analysis.Layouts.ReferenceParameters = Own;
        try
        {
            var builder = new HirBuilder(Analysis, new LiftedMethod { Method = Caller, Function = Function,
                Abi = Analysis.Abi.For(Caller, Open ? [Model.Sigs.GenericParam(Host.GenericParameters[0])] : [], []),
                ClassArguments = Open ? [Model.Sigs.GenericParam(Host.GenericParameters[0])] : [], Normalization = new NormalizeResult() }, knownFrameTypes: frameTypes);
            return (builder, builder.Build());
        }
        finally { ownField.SetValue(null, previous); Analysis.Layouts.ReferenceParameters = previousLayouts; }
    }
    internal static object? Member(object target, string name) => target.GetType().GetField(name, Private)?.GetValue(target) ??
        target.GetType().GetProperty(name, Private)?.GetValue(target);
    internal static DictionaryEntry[] Entries(IDictionary dictionary)
    { var result = new List<DictionaryEntry>(); var iterator = dictionary.GetEnumerator(); while (iterator.MoveNext()) result.Add(iterator.Entry); return result.ToArray(); }
    internal static uint BranchLink(ulong from, ulong to) => 0x94000000u |
        (unchecked((uint)(((long)to - (long)from) >> 2)) & 0x03FFFFFFu);
}

internal sealed class Image : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal Image()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new(0x1000, 0x1140, 0)); FunctionTable.Add(new(0x1800, 0x1820, 0));
        FunctionTable.Add(new(0x1900, 0x1904, 0)); FunctionTable.Add(new(0x1910, 0x1914, 0));
        for (ulong at = 0x1000; at < 0x2000; at += 4) Word(at, 0xD503201Fu);
        Word(0x1900, 0xD65F03C0u); Word(0x1910, 0xD65F03C0u); Word(0x181C, 0xD65F03C0u);
    }
    internal void Word(ulong address, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(
        Memory.AsSpan(checked((int)(address - MemoryBase)), 4), value);
}
