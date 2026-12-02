using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class Fixture
{
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Owner;
    internal readonly MethodDef Caller;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
    internal readonly Block Block = new() { Id = 0, Start = 0x1000, End = 0x2000 };
    internal readonly TypeSig Float, Integer, Pointer;
    internal TypeLayout Layout => Analysis.Layouts.Of(Owner.Sig);

    internal Fixture(long stride = 64, int readOffset = 28, bool unsignedIndex = false)
    {
        var image = new Image();
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var meta = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        Float = Model.Sigs.Primitive(Il2CppTypeEnum.R4);
        Integer = Model.Sigs.Primitive(unsignedIndex ? Il2CppTypeEnum.U4 : Il2CppTypeEnum.I4);
        Owner = new TypeDef { Index = 1, Name = "Packet", Namespace = "PointerFixture", IsValueType = true,
            Flags = 1 | TypeDef.ExplicitLayout, Assembly = new AssemblyModel { Name = "PointerScalarFixture" } };
        Owner.Sig = Model.Sigs.TypeDef(Owner);
        Owner.Fields = Enumerable.Range(0, 16).Select(i => new FieldDef { Index = i, Name = "F" + i,
            DeclaringType = Owner, Attrs = 6, Offset = 16 + i * 4,
            Type = i is 6 or 7 or 8 ? Float : Model.Sigs.Primitive(Il2CppTypeEnum.I4) }).ToArray();
        Pointer = Model.Sigs.Pointer(Owner.Sig);
        Caller = new MethodDef { Index = 1, Name = "Run", DeclaringType = Owner, Flags = MethodDef.Static | 6,
            ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void), Parameters = [
                new ParamDef { Position = 0, Name = "pointer", Type = Pointer },
                new ParamDef { Position = 1, Name = "index", Type = Integer },
                new ParamDef { Position = 2, Name = "value", Type = Float }] };
        Owner.Methods = [Caller];
        Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        Function.Blocks.Add(Block);
        Node pointer = Parameter(0, VT.I64), indexRegister = Parameter(1, VT.I64);
        Node index = Add(unsignedIndex ? Op.ZExt : Op.SExt, VT.I64, Add(Op.Trunc, VT.I32, indexRegister));
        Node argument = Parameter(RegisterModel.Arm64.FloatLane(0, 0), VT.I32);
        Node value = Add(Op.BitsToF, VT.F32, argument);
        Node element = Add(Op.Add, VT.I64, pointer, Add(Op.Mul, VT.I64, index, Constant(stride)));
        Node At(int offset) => Add(Op.Add, VT.I64, element, Constant(offset));
        Add(Op.Store, VT.None, At(32), value);
        Node loaded = Add(Op.Load, VT.I32, At(readOffset));
        Node floating = Add(Op.BitsToF, VT.F32, loaded);
        Node sum = Add(Op.FAdd, VT.F32, floating, value);
        Node plusZero = Add(Op.FAdd, VT.F32, sum, Constant(0, VT.F32));
        Add(Op.Store, VT.None, At(24), plusZero);
        Add(Op.Return, VT.None);
    }

    private Node Parameter(int variable, VT type)
    {
        Node node = Function.NewNode(Op.Param, type, null); node.Imm = variable; Function.Params[variable] = node; return node;
    }
    private Node Constant(long value, VT type = VT.I64) { Node n = Add(Op.Const, type); n.Imm = value; return n; }
    private Node Add(Op op, VT type, params Node[] inputs)
    {
        Node node = Function.NewNode(op, type, Block, inputs);
        node.Addr = 0x1000 + (ulong)Block.Nodes.Count * 4; Block.Nodes.Add(node); return node;
    }
    internal HMethod Build() => new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
        Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
    internal FieldSlot? Match(long offset = 28, int width = 4, long stride = 64, bool indexed = true) =>
        PointerAggregateScalars.Field(Owner.Sig, indexed, stride, offset, width, Analysis.Layouts.Of, Model.Sigs);

    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
