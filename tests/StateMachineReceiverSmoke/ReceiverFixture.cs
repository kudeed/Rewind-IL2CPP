using System.Buffers.Binary;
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

internal enum Shape
{
    Captured, CommutedAddress, CrossBlockCapture, CrossBlockStringArgument, AlreadyCorrect, CalleeReadsThis, AmbiguousTarget,
    WrongTransfer, NoGuard, InterveningEffect, AmbiguousField, Protected
}

// Synthetic types and graph, following the observed load/store/nullguard/direct-call shape.
// The original field Load must survive both a state write and an effectful prefix.
internal sealed class ReceiverFixture
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal const ulong Start = 0x1000, Target = 0x2000, CallSite = 0x1080, ThrowTarget = 0x6000;
    internal readonly Shape Kind;
    internal readonly ReceiverImage Image;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef StateMachine, Owner, ObjectType, ExceptionType, NullException, GapException;
    internal readonly FieldDef OwnerField, StateField;
    internal readonly MethodDef Caller, Callee, Before, After, NullCtor, GapCtor;
    internal readonly Function Function;
    internal readonly Block Guard, Continuation, Failure;
    internal readonly Node Self, Snapshot, Call, Branch, Stale;
    internal NormalizeResult? Normalization;

    internal ReceiverFixture(Shape kind)
    {
        Kind = kind;
        Image = new ReceiverImage(kind);
        var metaCtor = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binCtor = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
        var metadata = (MetadataFile)metaCtor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)binCtor.Invoke([Image, MetaVersion.V31_1]);
        Model = new Il2CppModel(Image, metadata, binary);
        var assembly = new AssemblyModel { Name = "ReceiverFixture" };
        var core = new AssemblyModel { Name = typeof(object).Assembly.GetName().Name! };
        ObjectType = Type(0, core, "System", "Object");
        ExceptionType = Type(1, core, "System", "Exception", ObjectType.Sig);
        NullException = Type(2, core, "System", "NullReferenceException", ExceptionType.Sig);
        GapException = Type(3, core, "System", "NotSupportedException", ExceptionType.Sig);
        StateMachine = Type(4, assembly, "Fixture", "StateMachine", ObjectType.Sig);
        Owner = Type(5, assembly, "Fixture", "Owner", ObjectType.Sig);
        StateMachine.Sizes = new RawTypeSizes(40, 24, 0, 0);
        Owner.Sizes = new RawTypeSizes(16, 0, 0, 0);
        TypeSig voidType = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        StateField = new FieldDef { Index = 0, Name = "State", DeclaringType = StateMachine,
            Type = integer, Offset = 16, Attrs = 6 };
        OwnerField = new FieldDef { Index = 1, Name = "Owner", DeclaringType = StateMachine,
            Type = Owner.Sig, Offset = 32, Attrs = 6 };
        StateMachine.Fields = [StateField, OwnerField];
        if (kind == Shape.AmbiguousField)
            StateMachine.Fields = [StateField, OwnerField, new FieldDef { Index = 2, Name = "Alias",
                DeclaringType = StateMachine, Type = Owner.Sig, Offset = 32, Attrs = 6 }];
        Caller = Method(0, StateMachine, "Run", Start, voidType);
        Callee = Method(1, Owner, "Consume", Target, voidType);
        Before = Method(2, StateMachine, "Before", 0x4000, StateMachine.Sig, true, StateMachine.Sig);
        After = Method(3, StateMachine, "After", 0x5000, voidType, true, StateMachine.Sig);
        NullCtor = Method(4, NullException, ".ctor", 0, voidType);
        GapCtor = Method(5, GapException, ".ctor", 0, voidType, false, Model.Sigs.Primitive(Il2CppTypeEnum.String));
        if (kind == Shape.CrossBlockStringArgument)
        {
            Before.ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.String);
            Callee.Parameters = [new ParamDef { Position = 0, Type = Before.ReturnType }];
        }
        StateMachine.Methods = [Caller, Before, After]; Owner.Methods = [Callee];
        NullException.Methods = [NullCtor]; GapException.Methods = [GapCtor];
        Model.Types = [ObjectType, ExceptionType, NullException, GapException, StateMachine, Owner];
        Model.Methods = [Caller, Callee, Before, After, NullCtor, GapCtor];
        Model.Fields = StateMachine.Fields; Model.Assemblies = [core, assembly];
        core.Types = [ObjectType, ExceptionType, NullException, GapException]; assembly.Types = [StateMachine, Owner];
        var names = (Dictionary<string, TypeDef>)typeof(Il2CppModel).GetField("_typesByName", Private)!.GetValue(Model)!;
        foreach (TypeDef type in Model.Types) names.Add(type.ReflectionName, type);
        foreach (MethodDef method in Model.Methods.Where(m => m.Address != 0)) Model.MethodsByAddress[method.Address] = [method];
        if (kind == Shape.AmbiguousTarget)
            Model.MethodsByAddress[Target].Add(Method(6, Owner, "OtherConsume", Target, voidType));
        var helpers = new Rewind.Analysis.Runtime.RuntimeHelpers();
        helpers.Add(ThrowTarget, new HelperInfo(HelperKind.ThrowNullReference, 0, true, false, "fixture identified null throw"));
        Analysis = new ProgramAnalysis(Model, helpers);

        Function = new Function { Address = Start, End = Start + 0x100, Regs = RegisterModel.Arm64 };
        Guard = Block(0, Start, CallSite); Continuation = Block(1, CallSite, CallSite + 0x20);
        Failure = Block(2, Start + 0xC0, Start + 0xC8);
        Self = Function.NewNode(Op.Param, VT.I64, null); Self.Imm = 0; Function.Params[0] = Self;
        Node fieldOffset = Constant(Guard, 32);
        Node address = kind == Shape.CommutedAddress ? Add(Guard, Op.Add, VT.I64, fieldOffset, Self) :
            Add(Guard, Op.Add, VT.I64, Self, fieldOffset);
        Snapshot = Add(Guard, Op.Load, VT.I64, address); Snapshot.Addr = Start + 0x10;
        Node stateAddress = Add(Guard, Op.Add, VT.I64, Self, Constant(Guard, 16));
        Add(Guard, Op.Store, VT.None, stateAddress, Constant(Guard, -1, VT.I32)).Addr = Start + 0x14;
        Node prefix = Managed(Guard, Before, Start + 0x18, Self);
        Stale = Add(Guard, Op.Proj, VT.I64, prefix); Stale.Imm = CallResult.IntReturn; Stale.Addr = prefix.Addr;
        Node condition = Add(Guard, Op.CmpEq, VT.I1, Snapshot, Constant(Guard, 0));
        Branch = Add(Guard, kind == Shape.NoGuard ? Op.Jump : Op.Branch, VT.None,
            kind == Shape.NoGuard ? [] : [condition]); Branch.Addr = Start + 0x7C;
        if (kind == Shape.NoGuard) Link(Guard, Continuation); else Link(Guard, Failure, Continuation);
        if (kind == Shape.InterveningEffect) Managed(Continuation, After, CallSite - 4, Self);
        Call = Managed(Continuation, Callee, CallSite, kind == Shape.AlreadyCorrect ? Snapshot : Stale);
        if (kind == Shape.CrossBlockStringArgument)
        {
            Call.In = [Stale, Stale];
            ((CallInfo)Call.Aux!).Slots.Add(new ArgSlot(ArgSlotKind.IntReg, 1));
        }
        Managed(Continuation, After, CallSite + 4, Self);
        Add(Continuation, Op.Return, VT.None);
        var nullCall = Add(Failure, Op.Call, VT.None); nullCall.Addr = Start + 0xC0;
        nullCall.Aux = new CallInfo { Target = ThrowTarget, NoReturn = true };
        Add(Failure, Op.Unreachable, VT.None);
        if (kind is Shape.CrossBlockCapture or Shape.CrossBlockStringArgument)
        {
            var capture = new Block { Id = 0, Start = Start, End = Start + 0x14 };
            foreach (Block block in Function.Blocks) block.Id++;
            Function.Blocks.Insert(0, capture);
            foreach (Node node in Guard.Nodes.Take(3).ToArray())
            {
                Guard.Nodes.Remove(node);
                node.Block = capture;
                capture.Nodes.Add(node);
            }
            Guard.Start = Start + 0x14;
            Add(capture, Op.Jump, VT.None).Addr = Start + 0x10;
            Link(capture, Guard);
        }
        if (kind == Shape.Protected)
        {
            Guard.Scope = 0; Continuation.Scope = 0;
            Function.TryRegions.Add(new TryRegionInfo { Index = 0 });
        }
    }

    private TypeDef Type(int index, AssemblyModel assembly, string space, string name, TypeSig? baseType = null)
    {
        var type = new TypeDef { Index = index, Assembly = assembly, Namespace = space, Name = name,
            Flags = 1, BaseType = baseType };
        type.Sig = Model.Sigs.TypeDef(type); return type;
    }
    private static MethodDef Method(int index, TypeDef owner, string name, ulong address, TypeSig result,
        bool isStatic = false, params TypeSig[] args) => new()
    {
        Index = index, DeclaringType = owner, Name = name, Address = address, ReturnType = result,
        Flags = (ushort)(6 | (isStatic ? MethodDef.Static : 0)),
        Parameters = args.Select((t, i) => new ParamDef { Position = i, Name = "arg" + i, Type = t }).ToArray()
    };
    private Block Block(int id, ulong start, ulong end)
    {
        var block = new Block { Id = id, Start = start, End = end }; Function.Blocks.Add(block); return block;
    }
    private Node Add(Block block, Op op, VT type, params Node[] inputs)
    {
        Node node = Function.NewNode(op, type, block, inputs); node.Addr = block.Start; block.Nodes.Add(node); return node;
    }
    private Node Constant(Block block, long value, VT type = VT.I64)
    { Node node = Add(block, Op.Const, type); node.Imm = value; return node; }
    private Node Managed(Block block, MethodDef method, ulong at, params Node[] inputs)
    {
        Node call = Add(block, Op.Call, VT.None, inputs); call.Addr = at;
        call.Aux = new CallInfo { Target = method.Address, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        return call;
    }
    private static void Link(Block from, params Block[] targets)
    { foreach (Block to in targets) { from.Succs.Add(to); to.Preds.Add(from); } }
    internal void Normalize() => Normalization = new Normalizer(Analysis).Run(Function);
    internal HMethod Build()
    {
        if (Normalization == null) Normalize();
        return new HirBuilder(Analysis, new LiftedMethod
        { Method = Caller, Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = Normalization! }).Build();
    }
}

internal sealed class ReceiverImage : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal ReceiverImage(Shape kind)
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8;
        MemoryBase = ReceiverFixture.Start; Memory = new byte[0x2000];
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        for (ulong at = MemoryBase; at < MemoryEnd; at += 4) Put(at, 0xD503201Fu);
        ulong target = kind == Shape.WrongTransfer ? ReceiverFixture.Target + 4 : ReceiverFixture.Target;
        Put(ReceiverFixture.CallSite, Branch(ReceiverFixture.CallSite, target));
        // Valid frame, kill/read x0, unrelated effect, restore LR, return.
        Put(ReceiverFixture.Target, 0xA9BF7BFDu);
        Put(ReceiverFixture.Target + 4, kind is Shape.CalleeReadsThis or Shape.AlreadyCorrect ? 0xAA0003E1u : 0xD2800000u);
        Put(ReceiverFixture.Target + 8, Branch(ReceiverFixture.Target + 8, 0x7000));
        Put(ReceiverFixture.Target + 12, 0xA8C17BFDu); Put(ReceiverFixture.Target + 16, 0xD65F03C0u);
        FunctionTable.Add(new FunctionRange(ReceiverFixture.Start, ReceiverFixture.Start + 0x100, 0));
        FunctionTable.Add(new FunctionRange(ReceiverFixture.Target, ReceiverFixture.Target + 20, 0));
    }
    private static uint Branch(ulong at, ulong target) => 0x94000000u | ((uint)((long)target - (long)at) >> 2 & 0x03FFFFFFu);
    internal void Put(ulong at, uint word) => BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan((int)(at - MemoryBase), 4), word);
}
