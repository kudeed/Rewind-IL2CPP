using System.Collections.Concurrent;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal enum Result { Pair, Scalar, Void, Floating }

internal sealed class Fixture
{
    internal const ulong Helper = 0x1F4D06C, StageAddress = 0x7000, DispatchAddress = 0x10254;
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Object, Interface, Receiver, Payload, Pair, Host;
    internal readonly TypeSig Long;
    internal readonly MethodDef Caller, Invoke, Implementation, Stage;
    internal readonly FieldDef[] PairFields;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x10000, End = 0x10300 };
    internal readonly Block Start, Header, Latch, Fast, Slow, Join;
    internal readonly Node ReceiverNode, PayloadNode, InterfaceNode, Klass, Count, Remaining, Step, Cursor, Advance,
        Table, Key, Offset, FastEntry, Lookup, Entry, Pointer, Descriptor, Dispatch, First, Second, Argument;
    internal readonly Result Return;

    internal Fixture(Result result = Result.Pair, int slot = 0, bool indexed = false, bool reversePhi = false, NativeImage? image = null, bool wRegisterSlot = false)
    {
        Return = result;
        Model = EmptyModel(image);
        Long = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        var core = new AssemblyModel { Name = "System.Private.CoreLib" };
        var assembly = new AssemblyModel { Name = "TypedDispatchFixture" };
        Object = Type(0, "System", "Object", core, 1);
        Host = Type(1, "Fixture", "Host", assembly, 1 | TypeDef.Sealed); Host.BaseType = Object.Sig;
        Interface = Type(2, "Fixture", "ITypedReceiver", assembly, 1 | TypeDef.Interface | TypeDef.Abstract);
        Receiver = Type(3, "Fixture", "TypedReceiver", assembly, 1 | TypeDef.Sealed); Receiver.BaseType = Object.Sig;
        Payload = Type(4, "Fixture", "Payload", assembly, 1 | TypeDef.Sealed); Payload.BaseType = Object.Sig;
        Pair = Type(5, "Fixture", "Pair", assembly, 1 | TypeDef.SequentialLayout | TypeDef.Sealed);
        Pair.IsValueType = true; Pair.Sizes = new RawTypeSizes(32, 16, 0, 0);
        PairFields = [new FieldDef { Index = 0, DeclaringType = Pair, Name = "First", Type = Long, Offset = 16, Attrs = 6 },
            new FieldDef { Index = 1, DeclaringType = Pair, Name = "Second", Type = Long, Offset = 24, Attrs = 6 }];
        Pair.Fields = PairFields;
        TypeSig returned = result switch { Result.Pair => Pair.Sig, Result.Void => Model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Result.Floating => Model.Sigs.Primitive(Il2CppTypeEnum.R8), _ => Long };
        ParamDef[] args = [new() { Position = 0, Name = "number", Type = Long }, new() { Position = 1, Name = "payload", Type = Payload.Sig }];
        Invoke = new MethodDef { Index = 0, Name = "Invoke", DeclaringType = Interface, ReturnType = returned,
            Flags = 6 | MethodDef.Virtual | MethodDef.Abstract | MethodDef.NewSlot, Slot = (ushort)slot, Parameters = args };
        Implementation = new MethodDef { Index = 1, Name = "Invoke", DeclaringType = Receiver, ReturnType = returned,
            Flags = 6 | MethodDef.Virtual | MethodDef.Final | MethodDef.NewSlot, Slot = (ushort)(3 + slot), Parameters = args };
        Interface.Methods = [Invoke]; Receiver.Methods = [Implementation];
        Receiver.Interfaces = [Interface.Sig]; Receiver.InterfaceOffsets = [(Interface.Sig, 3)];
        Receiver.VTable = Enumerable.Repeat(uint.MaxValue, 4 + slot).ToArray();
        Receiver.VTable[3 + slot] = ((uint)UsageKind.MethodDef << 29) | ((uint)Implementation.Index << 1);
        Caller = new MethodDef { Index = 2, Name = "Probe", DeclaringType = Host, Flags = 6 | MethodDef.Static,
            Slot = MethodDef.InvalidSlot, ReturnType = Long, Parameters =
            [new() { Position = 0, Name = "receiver", Type = Receiver.Sig }, new() { Position = 1, Name = "number", Type = Long },
             new() { Position = 2, Name = "payload", Type = Payload.Sig }] };
        Stage = new MethodDef { Index = 3, Name = "Stage", DeclaringType = Host, Flags = 6 | MethodDef.Static,
            Slot = MethodDef.InvalidSlot, ReturnType = Long, Parameters = [new() { Position = 0, Name = "value", Type = Long }] };
        Model.Types = [Object, Host, Interface, Receiver, Payload, Pair]; Model.Methods = [Invoke, Implementation, Caller, Stage];
        Model.Fields = PairFields;
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Model)!;
        names.Add(Object.FullName, Object);
        Analysis = new ProgramAnalysis(Model, new RuntimeHelpers());
        Analysis.Helpers.Add(Helper, new HelperInfo(HelperKind.InterfaceInvokeDataEntry, 3, false, true, "fixture registered effectful entry role"));
        Stage.Address = StageAddress; Model.MethodsByAddress[StageAddress] = [Stage];
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache", Private)!.GetValue(Model)!;
        usages[0x6000] = new MetadataUsage(UsageKind.TypeInfo, 2) { Type = Interface.Sig };

        Start = Block(0); Header = Block(1); Latch = Block(2); Fast = Block(3); Slow = Block(4); Join = Block(5);
        ReceiverNode = Param(0, VT.I64); Node number = Param(1, VT.I64); PayloadNode = Param(2, VT.I64);
        Node stage = Add(Start, Op.Call, VT.None, number); stage.Aux = new CallInfo { Target = StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Argument = Projection(Start, stage, CallResult.IntReturn);
        InterfaceNode = Add(Start, Op.SlotValue, VT.I64); InterfaceNode.Imm = 0x6000;
        Klass = Add(Start, Op.Load, VT.I64, ReceiverNode);
        Count = Add(Start, Op.ZExt, VT.I32, Load(Start, Klass, 0x12E, VT.I16));
        Table = Load(Start, Klass, 0xB0, VT.I64);
        Node cursorStart = Add(Start, Op.Add, VT.I64, Table, Constant(Start, 8));
        Add(Start, Op.Branch, VT.None, Add(Start, Op.CmpNe, VT.I1, Count, Constant(Start, 0, VT.I32)));
        Link(Start, Header, Slow);
        Remaining = Phi(Header, VT.I32); Node cursorPhi = Phi(Header, indexed ? VT.I32 : VT.I64);
        if (indexed)
        {
            Node scaled = Add(Header, Op.Shl, VT.I64, Add(Header, Op.ZExt, VT.I64, cursorPhi), Constant(Header, 4));
            Cursor = Add(Header, Op.Add, VT.I64, Add(Header, Op.Add, VT.I64, Table, scaled), Constant(Header, 8));
        }
        else Cursor = cursorPhi;
        Key = Load(Header, Cursor, -8, VT.I64);
        Add(Header, Op.Branch, VT.None, Add(Header, Op.CmpEq, VT.I1, Key, InterfaceNode)); Link(Header, Fast, Latch);
        Step = Add(Latch, Op.Sub, VT.I32, Remaining, Constant(Latch, 1, VT.I32));
        Advance = Add(Latch, Op.Add, cursorPhi.Type, cursorPhi, Constant(Latch, indexed ? 1 : 16, cursorPhi.Type));
        Add(Latch, Op.Branch, VT.None, Add(Latch, Op.CmpNe, VT.I1, Step, Constant(Latch, 0, VT.I32))); Link(Latch, Header, Slow);
        Remaining.In = [Count, Step]; cursorPhi.In = [indexed ? Constant(Start, 0, VT.I32) : cursorStart, Advance];
        Offset = Add(Fast, Op.Load, VT.I32, Cursor);
        Node slotOffset = slot == 0 ? Offset : Add(Fast, Op.Add, VT.I32, Offset, Constant(Fast, slot, VT.I32));
        Node widenedSlot = wRegisterSlot ? Add(Fast, Op.Trunc, VT.I32,
            Add(Fast, Op.ZExt, VT.I64, slotOffset)) : slotOffset;
        Node extended = Add(Fast, Op.SExt, VT.I64, widenedSlot);
        FastEntry = Add(Fast, Op.Add, VT.I64,
            Add(Fast, Op.Add, VT.I64, Klass, Add(Fast, Op.Shl, VT.I64, extended, Constant(Fast, 4))), Constant(Fast, 0x138));
        Add(Fast, Op.Jump, VT.None);
        Lookup = Add(Slow, Op.Call, VT.None, ReceiverNode, InterfaceNode, Constant(Slow, slot, VT.I32));
        Lookup.Aux = new CallInfo { Target = Helper, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
        Node slowEntry = Projection(Slow, Lookup, CallResult.IntReturn); Add(Slow, Op.Jump, VT.None);
        if (reversePhi) { Link(Slow, Join); Link(Fast, Join); }
        else { Link(Fast, Join); Link(Slow, Join); }
        Entry = Phi(Join, VT.I64, reversePhi ? [slowEntry, FastEntry] : [FastEntry, slowEntry]);
        Pointer = Add(Join, Op.Load, VT.I64, Entry); Descriptor = Load(Join, Entry, 8, VT.I64);
        Node extra = Constant(Join, 991), extraFloat = Add(Join, Op.Undef, VT.F64);
        Dispatch = Add(Join, Op.Call, VT.None, Pointer, ReceiverNode, Argument, PayloadNode, Descriptor, extra, extraFloat);
        Dispatch.Addr = DispatchAddress;
        Dispatch.Aux = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0),
            new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3), new(ArgSlotKind.IntReg, 6), new(ArgSlotKind.FloatReg, 0)] };
        First = Projection(Join, Dispatch, CallResult.IntReturn); Second = Projection(Join, Dispatch, CallResult.IntReturn2);
        Node answer = result == Result.Pair
            ? Add(Join, Op.Add, VT.I64, Add(Join, Op.Mul, VT.I64, First, Constant(Join, 100000)), Second)
            : result == Result.Void ? Constant(Join, 23) : First;
        Add(Join, Op.Return, VT.None, answer);
    }

    internal void ConsumeSecond()
    {
        Node ret = Join.Nodes.Single(n => n.Op == Op.Return);
        ret.In = [Second];
    }
    internal void AddSnapshotProducer(bool materialized)
    {
        Node before = materialized ? Klass : Dispatch;
        Node call = Insert(before, Op.Call, VT.None, Function.Params[1]);
        call.Aux = new CallInfo { Target = StageAddress, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Node projection = Insert(before, Op.Proj, VT.I64, call); projection.Imm = CallResult.IntReturn;
        Dispatch.In[5] = projection;
    }
    internal Node Insert(Node before, Op op, VT type, params Node[] input)
    {
        Node node = Function.NewNode(op, type, before.Block, input); node.Addr = before.Addr - 1;
        before.Block!.Nodes.Insert(before.Block.Nodes.IndexOf(before), node); return node;
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod
    {
        Method = Caller, Function = Function, Abi = Analysis.Abi.For(Caller, [], []), Normalization = new NormalizeResult()
    }).Build();
    internal string IrSnapshot() => string.Join(";", Function.Blocks.Select(b => b.Id + ":" +
        string.Join(',', b.Preds.Select(p => p.Id)) + ">" + string.Join(',', b.Succs.Select(p => p.Id)) + ":" +
        string.Join('|', b.Phis.Concat(b.Nodes).Select(n => n.Id + "/" + n.Op + "/" + n.Type + "/" + n.Imm + "/" +
            string.Join(',', n.In.Select(x => x.Id)) + "/" + n.Dead))));
    internal Node Constant(Block b, long value, VT type = VT.I64)
    { Node? term = b.Nodes.LastOrDefault(n => n.IsTerminator); Node n = term == null ? Add(b, Op.Const, type) : Insert(term, Op.Const, type); n.Imm = value; return n; }
    internal Node Add(Block b, Op op, VT type, params Node[] input)
    { Node n = Function.NewNode(op, type, b, input); n.Addr = b.Start + (ulong)(4 * b.Nodes.Count); b.Nodes.Add(n); return n; }
    private Node Load(Block b, Node root, long offset, VT type) => Add(b, Op.Load, type, Add(b, Op.Add, VT.I64, root, Constant(b, offset)));
    private Node Projection(Block b, Node call, int lane)
    { Node n = Add(b, Op.Proj, VT.I64, call); n.Imm = lane; n.Addr = call.Addr; return n; }
    private Node Param(int register, VT type)
    { var n = new Node { Id = Function.NextId++, Op = Op.Param, Type = type, Imm = register }; Function.Params[register] = n; return n; }
    private Node Phi(Block b, VT type, params Node[] input)
    { Node n = Function.NewNode(Op.Phi, type, b, input); b.Phis.Add(n); return n; }
    private Block Block(int id)
    { var b = new Block { Id = id, Start = (ulong)(0x10000 + id * 0x80), End = (ulong)(0x10080 + id * 0x80) }; Function.Blocks.Add(b); return b; }
    private static void Link(Block from, params Block[] to)
    { foreach (Block b in to) { from.Succs.Add(b); b.Preds.Add(from); } }
    private TypeDef Type(int index, string ns, string name, AssemblyModel assembly, uint flags)
    { var t = new TypeDef { Index = index, Namespace = ns, Name = name, Assembly = assembly, Flags = flags }; t.Sig = Model.Sigs.TypeDef(t); assembly.Types.Add(t); return t; }
    private static Il2CppModel EmptyModel(NativeImage? supplied = null)
    {
        var image = supplied ?? new EmptyImage();
        var md = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
        return new Il2CppModel(image, (MetadataFile)md.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
    }
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
