using System.Collections.Concurrent;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class FrameReadGraph
{
    internal readonly Fixture F = new();
    internal readonly TypeDef Vector, Settings;
    internal readonly FieldDef X, Y, Zero;
    internal readonly MethodDef Initialize, Mutate;
    internal readonly Block Entry, Left, Right, Join;
    internal readonly Node AddressPhi, Read;
    internal readonly bool MixedStatic, ChangeAfterMerge;
    private readonly Node _stack;

    internal FrameReadGraph(bool mixedStatic, bool changeAfterMerge, int frameOffset = -80, bool reversePhi = false, bool globalMetadata = false)
    {
        MixedStatic = mixedStatic; ChangeAfterMerge = changeAfterMerge;
        var sigs = F.Model.Sigs;
        TypeSig single = sigs.Primitive(Il2CppTypeEnum.R4), nothing = sigs.Primitive(Il2CppTypeEnum.Void);
        TypeSig boolean = sigs.Primitive(Il2CppTypeEnum.Boolean);
        Vector = new TypeDef { Index = 6, Namespace = "FrameAddressRuntime", Name = "Vector",
            Assembly = F.Host.Assembly, IsValueType = true, Flags = 1 | TypeDef.SequentialLayout | TypeDef.Sealed,
            Sizes = new RawTypeSizes(24, 8, 0, 0) };
        Vector.Sig = sigs.TypeDef(Vector);
        X = new() { Index = 2, DeclaringType = Vector, Name = "X", Type = single, Offset = 16, Attrs = 6 };
        Y = new() { Index = 3, DeclaringType = Vector, Name = "Y", Type = single, Offset = 20, Attrs = 6 };
        Vector.Fields = [X, Y];
        Settings = new TypeDef { Index = 7, Namespace = "FrameAddressRuntime", Name = "Settings",
            Assembly = F.Host.Assembly, Flags = 1 | TypeDef.Sealed, BaseType = F.Object.Sig };
        Settings.Sig = sigs.TypeDef(Settings);
        Zero = new() { Index = 4, DeclaringType = Settings, Name = "Zero", Type = Vector.Sig,
            Offset = 0, Attrs = 6 | FieldDef.Static };
        Settings.Fields = [Zero];
        F.Model.Types = [.. F.Model.Types, Vector, Settings];
        F.Model.Fields = [.. F.Model.Fields, X, Y, Zero];
        F.Host.Assembly.Types.AddRange([Vector, Settings]);
        F.Caller.Parameters = [new() { Position = 0, Name = "chooseFirst", Type = boolean }];
        F.Caller.ReturnType = single;
        Initialize = Method(4, "Initialize", 0xD100, nothing,
            [new() { Position = 0, Name = "value", Type = sigs.ByRef(Vector.Sig) }]);
        Mutate = Method(5, "Mutate", 0xD200, nothing,
            [new() { Position = 0, Name = "value", Type = sigs.ByRef(Vector.Sig) }]);
        F.Model.Methods = [.. F.Model.Methods, Initialize, Mutate];
        F.Host.Methods = [F.Caller, F.Stage, Initialize, Mutate];
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", Fixture.Private)!.GetValue(F.Model)!;
        usages[0x6100] = new MetadataUsage(UsageKind.TypeInfo, Settings.Index) { Type = Settings.Sig };
        F.Function.Blocks.Clear(); F.Function.Params.Clear();
        Entry = Block(0); Left = Block(1); Right = Block(2); Join = Block(3);
        _stack = Param(F.Function.Regs.StackPointer); Node choose = Param(0);
        Call(Entry, Initialize, Address(Entry, frameOffset));
        Node? statics = null;
        if (mixedStatic)
        {
            Node klass = globalMetadata ? F.Function.NewNode(Op.SlotValue, VT.I64, null) :
                N(Entry, Op.SlotValue, VT.I64);
            klass.Imm = 0x6100;
            Node pointer = N(Entry, Op.Add, VT.I64, klass, F.Constant(Entry, F.Analysis.Klass.StaticFields));
            statics = N(Entry, Op.Load, VT.I64, pointer);
        }
        Node condition = N(Entry, Op.CmpNe, VT.I1, choose, F.Constant(Entry, 0));
        N(Entry, Op.Branch, VT.None, condition); Link(Entry, Left); Link(Entry, Right);
        Node first = statics ?? Address(Left, frameOffset); N(Left, Op.Jump, VT.None); Link(Left, Join);
        Node second = Address(Right, frameOffset + 4); N(Right, Op.Jump, VT.None); Link(Right, Join);
        if (reversePhi) Join.Preds.Reverse();
        AddressPhi = F.Function.NewNode(Op.Phi, VT.I64, Join,
            reversePhi ? [second, first] : [first, second]); Join.Phis.Add(AddressPhi);
        if (changeAfterMerge) Call(Join, Mutate, Address(Join, frameOffset));
        Read = N(Join, Op.Load, VT.I32, AddressPhi);
        Node floating = N(Join, Op.BitsToF, VT.F32, Read); N(Join, Op.Return, VT.None, floating);
    }

    internal HMethod Build() => new HirBuilder(F.Analysis, new LiftedMethod
    {
        Method = F.Caller, Function = F.Function, Abi = F.Analysis.Abi.For(F.Caller, [], []),
        Normalization = new NormalizeResult()
    }).Build();
    internal void MakeStaticRootNonDominating()
    {
        Node root = Entry.Nodes.Single(n => n.Op == Op.SlotValue);
        Entry.Nodes.Remove(root); Right.Nodes.Insert(0, root); root.Block = Right;
    }
    internal void EscapeAddress()
    {
        Node call = F.Insert(Join.Terminator!, Op.Call, VT.None, AddressPhi);
        call.Aux = new CallInfo { Target = 0xF00D, Slots = [new(ArgSlotKind.IntReg, 0)] };
    }
    internal void StoreThroughAddress() =>
        F.Insert(Read, Op.Store, VT.None, AddressPhi, F.Constant(Join, 0, VT.I32));
    internal void AddWideRead() => F.Insert(Read, Op.Load, VT.I64, AddressPhi);
    private MethodDef Method(int index, string name, ulong address, TypeSig result, ParamDef[] parameters)
    {
        var method = new MethodDef { Index = index, DeclaringType = F.Host, Name = name, Address = address,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = result, Parameters = parameters };
        F.Model.MethodsByAddress[address] = [method]; return method;
    }
    private Block Block(int id)
    {
        var block = new Block { Id = id, Start = (ulong)(0xA000 + id * 0x100), End = (ulong)(0xA100 + id * 0x100) };
        F.Function.Blocks.Add(block); F.Function.Address = 0xA000; F.Function.End = 0xA400; return block;
    }
    private Node Param(int register)
    {
        Node node = F.Function.NewNode(Op.Param, VT.I64, null); node.Imm = register;
        F.Function.Params[register] = node; return node;
    }
    private Node Address(Block block, int offset) => N(block, Op.Add, VT.I64, _stack, F.Constant(block, offset));
    private Node N(Block block, Op op, VT type, params Node[] inputs) => F.Add(block, op, type, inputs);
    private Node Call(Block block, MethodDef method, params Node[] inputs)
    {
        Node node = N(block, Op.Call, VT.None, inputs);
        node.Aux = new CallInfo { Target = method.Address, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        return node;
    }
    private static void Link(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
}

internal sealed class SelectedFrameGraph
{
    internal readonly Fixture F = new();
    internal readonly MethodDef Choose;
    internal readonly Node Literal, Choice, Read;
    private readonly Block _block;
    private readonly Node _frame;

    internal SelectedFrameGraph(bool globalLiteral = false)
    {
        TypeSig text = F.Model.Sigs.Primitive(Il2CppTypeEnum.String);
        TypeSig boolean = F.Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        F.Caller.Parameters = [new() { Position = 0, Name = "chooseLiteral", Type = boolean }];
        F.Caller.ReturnType = text;
        Choose = new() { Index = 4, DeclaringType = F.Host, Name = "Choose", Address = 0xD300,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = boolean,
            Parameters = [new() { Position = 0, Name = "value", Type = F.Model.Sigs.ByRef(text) },
                new() { Position = 1, Name = "chooseLiteral", Type = boolean }] };
        F.Model.Methods = [.. F.Model.Methods, Choose]; F.Host.Methods = [F.Caller, F.Stage, Choose];
        F.Model.MethodsByAddress[Choose.Address] = [Choose];
        var usages = (ConcurrentDictionary<ulong, MetadataUsage?>)typeof(Il2CppModel)
            .GetField("_usageCache", Fixture.Private)!.GetValue(F.Model)!;
        usages[0x6200] = new MetadataUsage(UsageKind.StringLiteral, 0) { String = "literal" };
        F.Function.Blocks.Clear(); F.Function.Params.Clear();
        _block = new() { Id = 0, Start = 0xB000, End = 0xB400 }; F.Function.Blocks.Add(_block);
        F.Function.Address = _block.Start; F.Function.End = _block.End;
        Node stack = Param(F.Function.Regs.StackPointer), option = Param(0);
        _frame = F.Add(_block, Op.Add, VT.I64, stack, F.Constant(_block, -80));
        F.Add(_block, Op.Store, VT.None, _frame, F.Constant(_block, 0));
        Node call = F.Add(_block, Op.Call, VT.None, _frame, option);
        call.Aux = new CallInfo { Target = Choose.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)] };
        Node result = F.Add(_block, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
        Node condition = F.Add(_block, Op.CmpNe, VT.I1, result, F.Constant(_block, 0));
        // The real IrBuilder.Const creates detached constants; keep an
        // attached form as a same-semantics normalization variant as well.
        Literal = globalLiteral ? F.Function.NewNode(Op.Const, VT.I64, null) : F.Constant(_block, 0x6200);
        Literal.Imm = 0x6200;
        Choice = F.Add(_block, Op.Select, VT.I64, condition, Literal, _frame);
        Read = F.Add(_block, Op.Load, VT.I64, Choice); F.Add(_block, Op.Return, VT.None, Read);
    }
    internal HMethod Build() => new HirBuilder(F.Analysis, new LiftedMethod
    {
        Method = F.Caller, Function = F.Function, Abi = F.Analysis.Abi.For(F.Caller, [], []),
        Normalization = new NormalizeResult()
    }).Build();
    internal void InterposeWrite() => F.Insert(Read, Op.Store, VT.None, _frame, F.Constant(_block, 0));
    internal void EscapeAddress()
    {
        Node call = F.Insert(Read, Op.Call, VT.None, Choice);
        call.Aux = new CallInfo { Target = 0xF00D, Slots = [new(ArgSlotKind.IntReg, 0)] };
    }
    private Node Param(int register)
    {
        Node node = F.Function.NewNode(Op.Param, VT.I64, null); node.Imm = register;
        F.Function.Params[register] = node; return node;
    }
}
