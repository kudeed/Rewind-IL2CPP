using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal enum IndexShape { Signed32, Unsigned32, Signed64, Unsigned64, SignedProduct32, UnsignedProduct32 }

internal sealed class Fixture
{
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Packet, Carrier, Runner;
    internal readonly MethodDef Caller, PointerGetter, IndexGetter, Mutate;
    internal readonly TypeSig Integer, Pointer;
    internal readonly FieldDef PointerField, IndexField, NextPointer, PointerReads, IndexReads, Mutations;
    internal readonly Function Function = new() { Regs = RegisterModel.Arm64, Address = 0x1000, End = 0x2000 };
    internal readonly Block Entry = new() { Id = 0, Start = 0x1000, End = 0x1400 };
    internal readonly IndexShape Shape;
    internal readonly bool Snapshot, Fresh, Split;
    private Block _block;

    internal Fixture(IndexShape shape = IndexShape.Signed32, bool snapshot = false, bool fresh = false,
        long stride = 64, bool split = false)
    {
        Shape = shape; Snapshot = snapshot; Fresh = fresh; Split = split;
        var image = new Image();
        const BindingFlags flags = BindingFlags.Instance | BindingFlags.NonPublic;
        var meta = typeof(MetadataFile).GetConstructor(flags, null, [typeof(byte[]), typeof(int), typeof(int)], null)!;
        var binary = typeof(Il2CppBinary).GetConstructor(flags, null, [typeof(NativeImage), typeof(int)], null)!;
        Model = new Il2CppModel(image, (MetadataFile)meta.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]),
            (Il2CppBinary)binary.Invoke([image, MetaVersion.V31_1]));
        var assembly = new AssemblyModel { Name = "PointerSnapshotFixture" };
        TypeSig i4 = Model.Sigs.Primitive(Il2CppTypeEnum.I4);
        TypeSig none = Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        Integer = Model.Sigs.Primitive(shape switch {
            IndexShape.Unsigned32 or IndexShape.UnsignedProduct32 => Il2CppTypeEnum.U4,
            IndexShape.Signed64 => Il2CppTypeEnum.I8, IndexShape.Unsigned64 => Il2CppTypeEnum.U8,
            _ => Il2CppTypeEnum.I4 });
        Packet = Type(1, "Packet", true, assembly);
        Packet.Flags |= TypeDef.ExplicitLayout;
        Packet.Fields = Enumerable.Range(0, 16).Select(i => new FieldDef { Index = i, Name = "F" + i,
            DeclaringType = Packet, Attrs = 6, Offset = 16 + i * 4, Type = i4 }).ToArray();
        Pointer = Model.Sigs.Pointer(Packet.Sig);
        Carrier = Type(2, "Carrier", false, assembly);
        Runner = Type(3, "Runner", false, assembly);
        PointerField = Field(16, Carrier, "<Pointer>k__BackingField", Pointer, 16, 1);
        IndexField = Field(17, Carrier, "<Index>k__BackingField", i4, 24, 1);
        NextPointer = Field(18, Carrier, "NextPointer", Pointer, 32);
        PointerReads = Field(19, Carrier, "PointerReads", i4, 40);
        IndexReads = Field(20, Carrier, "IndexReads", i4, 44);
        Mutations = Field(21, Carrier, "Mutations", i4, 48);
        Carrier.Fields = [PointerField, IndexField, NextPointer, PointerReads, IndexReads, Mutations];
        Carrier.Sizes = new RawTypeSizes(56, 40, 0, 0);
        PointerGetter = Method(1, Carrier, "get_Pointer", Pointer, false, []);
        IndexGetter = Method(2, Carrier, "get_Index", i4, false, []);
        Mutate = Method(3, Carrier, "Mutate", none, true, [Carrier.Sig]); Mutate.Address = 0x3000;
        Caller = Method(0, Runner, "Run", Pointer, true, snapshot ? [Carrier.Sig] : [Pointer, Integer]);
        Carrier.Methods = [PointerGetter, IndexGetter, Mutate]; Runner.Methods = [Caller];
        Carrier.Properties = [
            new PropertyDef { Name = "Pointer", DeclaringType = Carrier, Getter = PointerGetter },
            new PropertyDef { Name = "Index", DeclaringType = Carrier, Getter = IndexGetter }];
        Model.Types = [Packet, Carrier, Runner]; assembly.Types = Model.Types.ToList();
        Model.Methods = [Caller, PointerGetter, IndexGetter, Mutate];
        Model.Fields = Packet.Fields.Concat(Carrier.Fields).ToArray(); Model.Assemblies = [assembly];
        Model.MethodsByAddress[Mutate.Address] = [Mutate];
        Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        Function.Blocks.Add(Entry); _block = Entry;
        Node source = Parameter(0);
        Node Element(bool fromFields)
        {
            Node pointer = fromFields ? Add(Op.Load, VT.I64, Offset(source, 16)) : source;
            Node index = fromFields ? Add(Op.Load, VT.I32, Offset(source, 24)) : Parameter(1);
            if (shape is not (IndexShape.Signed64 or IndexShape.Unsigned64))
            {
                if (!fromFields) index = Add(Op.Trunc, VT.I32, index);
                if (shape is IndexShape.SignedProduct32 or IndexShape.UnsignedProduct32)
                    index = Add(Op.Mul, VT.I32, index, Constant(stride, VT.I32));
                index = Add(shape is IndexShape.Unsigned32 or IndexShape.UnsignedProduct32 ? Op.ZExt : Op.SExt,
                    VT.I64, index);
            }
            if (shape is not (IndexShape.SignedProduct32 or IndexShape.UnsignedProduct32))
                index = Add(Op.Mul, VT.I64, index, Constant(stride));
            return Add(Op.Add, VT.I64, pointer, index);
        }
        Node element = Element(snapshot);
        if (snapshot)
        {
            Add(Op.Store, VT.None, Offset(element, 32), Constant(100, VT.I32));
            if (split)
            {
                var next = new Block { Id = 1, Start = 0x1400, End = 0x1800 };
                Add(Op.Jump, VT.None); Entry.Succs.Add(next); next.Preds.Add(Entry);
                Function.Blocks.Add(next); _block = next;
            }
            Node call = Add(Op.Call, VT.None, source);
            call.Aux = new CallInfo { Target = Mutate.Address, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] };
            Node later = fresh ? Element(true) : element;
            Node value = Add(Op.Load, VT.I32, Offset(later, 28));
            Add(Op.Store, VT.None, Offset(later, 24), Add(Op.Add, VT.I32, value, Constant(7, VT.I32)));
        }
        Add(Op.Return, VT.None, element);
    }

    private TypeDef Type(int index, string name, bool value, AssemblyModel assembly)
    {
        var t = new TypeDef { Index = index, Name = name, Namespace = "PointerSnapshotFixture",
            IsValueType = value, Flags = 1, Assembly = assembly };
        t.Sig = Model.Sigs.TypeDef(t); return t;
    }
    private static FieldDef Field(int index, TypeDef owner, string name, TypeSig type, int offset, ushort attrs = 6) =>
        new() { Index = index, DeclaringType = owner, Name = name, Type = type, Offset = offset, Attrs = attrs };
    private static MethodDef Method(int index, TypeDef owner, string name, TypeSig result, bool isStatic, TypeSig[] args) =>
        new() { Index = index, Name = name, DeclaringType = owner, ReturnType = result,
            Flags = (ushort)(6 | (isStatic ? MethodDef.Static : 0)),
            Parameters = args.Select((t, i) => new ParamDef { Position = i, Name = "arg" + i, Type = t }).ToArray() };
    private Node Parameter(int register)
    {
        if (Function.Params.TryGetValue(register, out Node? old)) return old;
        Node n = Function.NewNode(Op.Param, VT.I64, null); n.Imm = register; Function.Params[register] = n; return n;
    }
    private Node Constant(long value, VT type = VT.I64) { Node n = Add(Op.Const, type); n.Imm = value; return n; }
    private Node Offset(Node pointer, long offset) => Add(Op.Add, VT.I64, pointer, Constant(offset));
    private Node Add(Op op, VT type, params Node[] inputs)
    {
        Node n = Function.NewNode(op, type, _block, inputs);
        n.Addr = _block.Start + (ulong)_block.Nodes.Count * 4; _block.Nodes.Add(n); return n;
    }
    internal HMethod Build()
    {
        HMethod body = new HirBuilder(Analysis, new LiftedMethod { Method = Caller,
            Abi = Analysis.Abi.For(Caller, [], []), Function = Function, Normalization = new NormalizeResult() }).Build();
        AccessorFolding.Run(body, Analysis);
        return body;
    }
    private sealed class Image : NativeImage
    {
        public override ImageFormat Format => ImageFormat.Elf;
        internal Image() { Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; }
    }
}
