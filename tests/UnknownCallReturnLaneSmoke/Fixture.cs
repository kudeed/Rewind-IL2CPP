using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal enum Use { Both, SecondOnly, SecondTwice, FirstOnly, NoSecondProjection }

internal sealed class Fixture
{
    internal const ulong CallAddress = 0x2093E98;
    private const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Host;
    internal readonly TypeSig Long;
    internal readonly MethodDef Caller;
    internal readonly Function Function;
    internal readonly Node Call, First;
    internal readonly Node? Second;
    private readonly Block _runner;

    internal Fixture(bool indirect, Use use)
    {
        Model = EmptyModel();
        Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        Long = Model.Sigs.Primitive(Il2CppTypeEnum.I8);
        TypeSig integer = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        Host = new TypeDef { Index = 1, Name = "UnknownReturnCaller", Flags = 1,
            Assembly = new AssemblyModel { Name = "UnknownReturnFixture" } };
        Host.Sig = Model.Sigs.TypeDef(Host);
        Caller = new MethodDef { Index = 1, Name = "Probe", DeclaringType = Host, Flags = MethodDef.Static | 6,
            ReturnType = Long, Parameters = [new ParamDef { Position = 0, Name = "path", Type = integer }] };
        Function = new Function { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x1100 };
        Block entry = Block(0), other = Block(1), runner = Block(2), exception = Block(3), completed = Block(4), join = Block(5);
        _runner = runner;
        var selector = new Node { Id = Function.NextId++, Op = Op.Param, Type = VT.I32, Imm = 0 };
        Function.Params[0] = selector;
        Node zero = Constant(entry, 0, VT.I32), one = Constant(other, 1, VT.I32);
        Node run = Add(entry, Op.CmpEq, VT.I1, selector, zero);
        Add(entry, Op.Branch, VT.None, run); Link(entry, runner, other);
        Node fail = Add(other, Op.CmpEq, VT.I1, selector, one);
        Add(other, Op.Branch, VT.None, fail); Link(other, exception, completed);

        // Both producers are effects in the selected caller path, before the uncertain native call.
        Node argCall = Add(runner, Op.Call, VT.None); argCall.Aux = new CallInfo { Target = 0x7000 }; argCall.Addr = CallAddress - 12;
        Node arg = Projection(runner, argCall, CallResult.IntReturn);
        Node? target = null;
        if (indirect)
        {
            Node targetCall = Add(runner, Op.Call, VT.None); targetCall.Aux = new CallInfo { Target = 0x7100 }; targetCall.Addr = CallAddress - 8;
            target = Projection(runner, targetCall, CallResult.IntReturn);
        }
        Call = Add(runner, Op.Call, VT.None, target == null ? [arg] : [target, arg]);
        Call.Addr = CallAddress;
        Call.Aux = new CallInfo { Indirect = indirect, Target = indirect ? 0UL : 0x9000UL,
            Slots = indirect ? [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0)] : [new(ArgSlotKind.IntReg, 0)] };
        First = Projection(runner, Call, CallResult.IntReturn);
        Second = use == Use.NoSecondProjection ? null : Projection(runner, Call, CallResult.IntReturn2);
        Add(runner, Op.Jump, VT.None); Link(runner, join);
        Node exceptionFirst = Constant(exception, 11), exceptionSecond = Constant(exception, 13);
        Add(exception, Op.Jump, VT.None); Link(exception, join);
        Node completedFirst = Constant(completed, 17), completedSecond = Constant(completed, 19);
        Add(completed, Op.Jump, VT.None); Link(completed, join);

        // The three native return arms merge exactly as the actual BusJam builder wrappers do.
        // The second word is narrowed to the token width after the merge. The caller's integer
        // encoding makes a dropped/defaulted lane observable without claiming to reconstruct UniTask.
        Node? x0 = null, token = null;
        if (use is Use.Both or Use.FirstOnly or Use.NoSecondProjection)
            x0 = Phi(join, First, exceptionFirst, completedFirst);
        if (use is Use.Both or Use.SecondOnly or Use.SecondTwice)
        {
            Node x1 = Phi(join, Second!, exceptionSecond, completedSecond);
            token = Add(join, Op.ZExt, VT.I64, Add(join, Op.Trunc, VT.I16, x1));
        }
        Node returned = use switch
        {
            Use.Both => Add(join, Op.Add, VT.I64, Add(join, Op.Mul, VT.I64, x0!, Constant(join, 100000)), token!),
            Use.SecondOnly => token!,
            Use.SecondTwice => Add(join, Op.Add, VT.I64, token!, token!),
            _ => x0!
        };
        Add(join, Op.Return, VT.None, returned);
    }

    private Block Block(int id)
    {
        var block = new Block { Id = id, Start = (ulong)(0x1000 + 0x10 * id), End = (ulong)(0x1010 + 0x10 * id) };
        Function.Blocks.Add(block); return block;
    }
    private Node Add(Block block, Op op, VT type, params Node[] inputs)
    {
        Node node = Function.NewNode(op, type, block, inputs); node.Addr = block.Start;
        block.Nodes.Add(node); return node;
    }
    private Node Constant(Block block, long value, VT type = VT.I64)
    {
        Node node = Add(block, Op.Const, type); node.Imm = value; return node;
    }
    private Node Projection(Block block, Node call, int lane)
    {
        Node node = Add(block, Op.Proj, VT.I64, call); node.Imm = lane; node.Addr = call.Addr; return node;
    }
    private Node Phi(Block block, params Node[] inputs)
    {
        Node node = Function.NewNode(Op.Phi, VT.I64, block, inputs); block.Phis.Add(node); return node;
    }
    private static void Link(Block from, params Block[] targets)
    {
        foreach (Block to in targets) { from.Succs.Add(to); to.Preds.Add(from); }
    }
    private HirBuilder Builder() => new(Analysis, new LiftedMethod
        { Method = Caller, Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() });
    internal HMethod Build() => Builder().Build();

    internal (HirBuilder Builder, HBlock Block, HMethod Method) HookContext()
    {
        HirBuilder builder = Builder();
        var block = new HBlock { Id = 0 };
        typeof(HirBuilder).GetField("_cur", Private)!.SetValue(builder, block);
        typeof(HirBuilder).GetField("_block", Private)!.SetValue(builder, _runner);
        var position = (Dictionary<Node, int>)typeof(HirBuilder).GetField("_position", Private)!.GetValue(builder)!;
        for (int i = 0; i < _runner.Nodes.Count; i++) position[_runner.Nodes[i]] = i;
        var method = (HMethod)typeof(HirBuilder).GetField("_h", Private)!.GetValue(builder)!;
        method.Blocks.Add(block);
        return (builder, block, method);
    }
    internal static object? Invoke(HirBuilder builder, string name, params object[] args)
    {
        MethodInfo method = typeof(HirBuilder).GetMethods(Private).Single(x => x.Name == name && x.GetParameters().Length == args.Length);
        return method.Invoke(builder, args);
    }
    internal static long Expected(Use use, int path)
    {
        long first = path == 0 ? HirRunner.FirstValue : path == 1 ? 11 : 17;
        long second = path == 0 ? HirRunner.SecondValue : path == 1 ? 13 : 19;
        return use switch { Use.Both => first * 100000 + second, Use.SecondOnly => second,
            Use.SecondTwice => second * 2, _ => first };
    }
    private static Il2CppModel EmptyModel()
    {
        var image = new EmptyImage();
        var metaCtor = typeof(MetadataFile).GetConstructor(Private, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binaryCtor = typeof(Il2CppBinary).GetConstructor(Private, null, [typeof(NativeImage), typeof(int)], null)!;
        var metadata = (MetadataFile)metaCtor.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)binaryCtor.Invoke([image, MetaVersion.V31_1]);
        return new Il2CppModel(image, metadata, binary);
    }
    private sealed class EmptyImage : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal EmptyImage() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
