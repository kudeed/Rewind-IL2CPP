using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class SharedTailFixture
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal const ulong BarrierTarget = 0x8800;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly HMethod Body;
    internal readonly Function Native = new() { Address = 0x10000, End = 0x18000, Regs = RegisterModel.Arm64 };
    internal readonly TypeSig Int, String, Bool, Void, Array, Byref;
    internal readonly GenericInstSig List;
    internal readonly TypeDef ListDefinition, Host, RuntimeHost;
    internal readonly MethodDef Caller, Count, Add, Resize, Observe, Read;
    internal readonly FieldDef Items, Version, Size;
    internal readonly HVar Receiver, Pointer, ItemPhi;
    internal readonly HVar[] Arrays, Counts, Values;
    internal readonly HBlock Entry, Select, Barrier, ResizeTail, Continuation;
    internal readonly HBlock[] Heads, Fast, Slow;
    internal readonly Block NativeBarrier;
    internal readonly Node NativeCall, NativePointer;
    internal readonly Node[] NativeElementStores, NativeSizeStores;
    internal readonly HStmt[][] Prefix;
    internal readonly bool CallsSource;
    internal readonly string Name;

    internal SharedTailFixture(string name, bool callsSource = false, int arms = 2)
    {
        Name = name; CallsSource = callsSource;
        var image = new EmptyImage();
        var metadata = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)metadata.Invoke([System.Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        Int = Model.Sigs.Primitive(Il2CppTypeEnum.I4); String = Model.Sigs.Primitive(Il2CppTypeEnum.String);
        Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean); Void = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        Array = Model.Sigs.SzArray(String); Byref = Model.Sigs.ByRef(String);
        var core = new AssemblyModel { Name = "mscorlib" };
        var fixture = new AssemblyModel { Name = "ListSharedTailFixture" };
        ListDefinition = Type(0, "System.Collections.Generic", "List`1", core);
        Host = Type(1, "Fixture", "Host", fixture); RuntimeHost = Type(2, "", nameof(SharedTailRuntimeProbe), fixture);
        var parameter = new GenericParam { Index = 0, Position = 0, Name = "T", OwnerType = ListDefinition };
        ListDefinition.GenericParameters = [parameter];
        TypeSig generic = Model.Sigs.GenericParam(parameter);
        List = Model.Sigs.GenericInst(ListDefinition, [String]);
        Items = new FieldDef { Index = 0, Name = "_items", DeclaringType = ListDefinition,
            Type = Model.Sigs.SzArray(generic), Attrs = 1, Offset = 16 };
        Size = new FieldDef { Index = 1, Name = "_size", DeclaringType = ListDefinition, Type = Int, Attrs = 1, Offset = 24 };
        Version = new FieldDef { Index = 2, Name = "_version", DeclaringType = ListDefinition, Type = Int, Attrs = 1, Offset = 28 };
        ListDefinition.Fields = [Items, Size, Version];
        Count = Method(0, ListDefinition, "get_Count", Int, 6 | MethodDef.Virtual | MethodDef.Final, []);
        Add = Method(1, ListDefinition, "Add", Void, 6 | MethodDef.Virtual | MethodDef.Final, [generic]);
        Resize = Method(2, ListDefinition, "AddWithResize", Void, 1, [generic]);
        ListDefinition.Methods = [Count, Add, Resize];
        Caller = Method(3, Host, name, Int, 6 | MethodDef.Static, [List, Int, Array, Int, Bool]);
        Observe = Method(4, RuntimeHost, nameof(SharedTailRuntimeProbe.Observe), Void, 6 | MethodDef.Static, [String]);
        Read = Method(5, RuntimeHost, nameof(SharedTailRuntimeProbe.Read), String, 6 | MethodDef.Static, [Array, Int]);
        Host.Methods = [Caller]; RuntimeHost.Methods = [Observe, Read];
        Model.Types = [ListDefinition, Host, RuntimeHost]; Model.Fields = [Items, Size, Version];
        Model.Methods = [Count, Add, Resize, Caller, Observe, Read]; Model.Assemblies = [core, fixture];
        Analysis = new ProgramAnalysis(Model, new RuntimeHelpers());
        Analysis.Helpers.Add(BarrierTarget, new HelperInfo(HelperKind.WriteBarrier, 1, false, false, "original mark-only fixture")
            { ManagedStoreBarrierOnly = true });
        Body = new HMethod { Method = Caller };
        Receiver = Body.NewLocal(List, "receiver"); Pointer = Body.NewLocal(Byref, "pointer"); ItemPhi = Body.NewLocal(String, "itemPhi");
        Arrays = Enumerable.Range(0, arms).Select(_ => Body.NewLocal(Array, "array")).ToArray();
        Counts = Enumerable.Range(0, arms).Select(_ => Body.NewLocal(Int, "count")).ToArray();
        Values = Enumerable.Range(0, arms).Select(_ => Body.NewLocal(String, "value")).ToArray();
        HBlock Block() { var b = new HBlock { Id = Body.Blocks.Count }; Body.Blocks.Add(b); return b; }
        Entry = Block(); Select = Block();
        Heads = Enumerable.Range(0, arms).Select(_ => Block()).ToArray();
        Fast = Enumerable.Range(0, arms).Select(_ => Block()).ToArray();
        Slow = Enumerable.Range(0, arms).Select(_ => Block()).ToArray();
        Barrier = Block(); ResizeTail = Block(); Continuation = Block();
        Entry.Statements = [new HAssign(L(Receiver), Arg(0)), Log("entry"), new HBranch(Arg(4), Continuation, Select)];
        Select.Statements = [new HSwitch(Arg(1), Heads[..^1], Heads[^1])];
        Prefix = new HStmt[arms][];
        for (int i = 0; i < arms; i++)
        {
            HExpr index = i == 0 ? Arg(3) : new HBinary(HBinaryOp.Add, Arg(3), C(i)) { Type = Int };
            HExpr value = callsSource ? new HCall { Method = Read, Arguments = [Arg(2), index], Type = String }
                : new HElement { Array = Arg(2), Index = index, Type = String };
            Prefix[i] = [Log("arm" + i), new HAssign(L(Values[i]), value)];
            Heads[i].Statements.AddRange(Prefix[i]);
            Heads[i].Statements.AddRange([
                new HAssign(L(Arrays[i]), Field(Items, Array)),
                new HAssign(Field(Version, Int), new HBinary(HBinaryOp.Add, Field(Version, Int), C(1)) { Type = Int }),
                new HAssign(L(Counts[i]), new HCall { Method = Count, DeclaringType = List, This = L(Receiver), Type = Int, Virtual = true }),
                new HBranch(new HCompare(HCompareOp.LeUn, new HArrayLength(L(Arrays[i])) { Type = Int }, L(Counts[i])) { Type = Bool }, Slow[i], Fast[i])
            ]);
            Fast[i].Statements = [
                new HAssign(Field(Size, Int), new HBinary(HBinaryOp.Add, L(Counts[i]), C(1)) { Type = Int }),
                new HAssign(Element(i), L(Values[i])),
                new HAssign(L(Pointer), new HAddressOf(Element(i)) { Type = Byref }),
                new HJump(Barrier)
            ];
            Slow[i].Statements = [new HAssign(L(ItemPhi), L(Values[i])), new HJump(ResizeTail)];
        }
        Barrier.Statements = [new HEval(new HOpaque("WriteBarrier", L(Pointer)) { Type = Model.Sigs.Primitive(Il2CppTypeEnum.I8) }),
            new HJump(Continuation)];
        ResizeTail.Statements = [new HEval(new HCall { Method = Resize, DeclaringType = List, This = L(Receiver),
            Arguments = [L(ItemPhi)], Type = Void }), new HJump(Continuation)];
        Continuation.Statements = [Log("after"), new HReturn(new HCall { Method = Count, DeclaringType = List,
            This = L(Receiver), Type = Int, Virtual = true })];
        Body.Problems.AddRange(["runtime helper WriteBarrier not translated", "native operation left in the code (WriteBarrier)"]);

        // Pair the retained HIR with the native stores and their original
        // address Phi. The test executes production folding and full HIR IL
        // emission; this graph is not executed as a substitute implementation.
        foreach (HBlock h in Body.Blocks)
            Native.Blocks.Add(new Block { Id = h.Id, Start = Native.Address + (ulong)(h.Id * 0x100),
                End = Native.Address + (ulong)((h.Id + 1) * 0x100) });
        Node Param(int register) { var p = new Node { Id = Native.NextId++, Op = Op.Param, Type = VT.I64, Imm = register }; Native.Params[register] = p; return p; }
        Node owner = Param(0), item = Param(1);
        Node[] pointers = new Node[arms]; NativeElementStores = new Node[arms]; NativeSizeStores = new Node[arms];
        for (int i = 0; i < arms; i++)
        {
            Block b = Native.Blocks[Fast[i].Id];
            Node fieldAddress = AddNode(b, Op.Add, VT.I64, owner, Constant(b, 24));
            Node size = Constant(b, 1, VT.I32);
            NativeSizeStores[i] = AddNode(b, Op.Store, VT.None, fieldAddress, size);
            Node array = Param(10 + i);
            pointers[i] = AddNode(b, Op.Add, VT.I64, array, Constant(b, 32));
            NativeElementStores[i] = AddNode(b, Op.Store, VT.None, pointers[i], item);
            Node jump = AddNode(b, Op.Jump, VT.None);
            Fast[i].Statements[0].Address = NativeSizeStores[i].Addr;
            Fast[i].Statements[1].Address = NativeElementStores[i].Addr;
            Fast[i].Statements[2].Address = jump.Addr; Fast[i].Statements[3].Address = jump.Addr;
        }
        NativeBarrier = Native.Blocks[Barrier.Id];
        NativePointer = Native.NewNode(Op.Phi, VT.I64, NativeBarrier, pointers); NativeBarrier.Phis.Add(NativePointer);
        NativeCall = AddNode(NativeBarrier, Op.Call, VT.None, NativePointer);
        NativeCall.Aux = new CallInfo { Target = BarrierTarget, Slots = [new(ArgSlotKind.IntReg, 0)] };
        Barrier.Statements[0].Address = NativeCall.Addr;
        AddNode(NativeBarrier, Op.Jump, VT.None);
        foreach (HBlock h in Body.Blocks)
        {
            Block b = Native.Blocks[h.Id];
            if (b.Nodes.Count == 0)
                AddNode(b, h.Statements[^1] is HReturn ? Op.Return : h.Statements[^1] is HBranch ? Op.Branch :
                    h.Statements[^1] is HSwitch ? Op.Switch : Op.Jump, VT.None);
            IEnumerable<HBlock> targets = h.Statements[^1] switch
            {
                HJump jump => [jump.Target], HBranch branch => [branch.WhenTrue, branch.WhenFalse],
                HSwitch choice => choice.Targets.Append(choice.Default), _ => []
            };
            foreach (HBlock target in targets.Distinct()) Link(b, Native.Blocks[target.Id]);
            for (int j = 0; j < h.Statements.Count; j++)
                if (h.Statements[j].Address == 0) h.Statements[j].Address = b.Start + (ulong)(j * 4);
        }
    }

    internal HLocal L(HVar variable) => new(variable) { Type = variable.Type };
    internal HArg Arg(int index) => new(index) { Type = Caller.Parameters[index].Type };
    internal HConst C(int value) => new(value, Int);
    internal HField Field(FieldDef field, TypeSig type) => new() { Field = field, Object = L(Receiver), DeclaringType = List, Type = type };
    internal HElement Element(int arm) => new() { Array = L(Arrays[arm]), Index = L(Counts[arm]), Type = String };
    internal HEval Log(string value) => new(new HCall { Method = Observe, Arguments = [new HConst(value, String)], Type = Void });
    internal Node AddNode(Block block, Op op, VT type, params Node[] inputs)
    { Node node = Native.NewNode(op, type, block, inputs); node.Addr = block.Start + (ulong)(block.Nodes.Count * 4); block.Nodes.Add(node); return node; }
    internal Node Constant(Block block, long value, VT type = VT.I64)
    { Node node = AddNode(block, Op.Const, type); node.Imm = value; return node; }
    internal static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
    internal string Snapshot() => HirPrinter.Canonical(Body) + "\n" + Native.Dump() + "\n" +
        string.Join('|', Body.Problems) + "\n" + string.Join('|', Body.Notes);
    private TypeDef Type(int index, string ns, string name, AssemblyModel assembly)
    { var type = new TypeDef { Index = index, Namespace = ns, Name = name, Assembly = assembly, Flags = 1 };
        type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type); return type; }
    private static MethodDef Method(int index, TypeDef owner, string name, TypeSig result, int flags, TypeSig[] parameters) =>
        new() { Index = index, DeclaringType = owner, Name = name, Flags = (ushort)flags, Slot = MethodDef.InvalidSlot,
            ReturnType = result, Parameters = parameters.Select((type, position) => new ParamDef { Position = position, Type = type }).ToArray() };
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
