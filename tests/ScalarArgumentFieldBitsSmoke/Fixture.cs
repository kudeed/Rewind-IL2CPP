using System.Buffers.Binary;
using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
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
    internal const BindingFlags Private = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance;
    internal const BindingFlags Static = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static;
    internal readonly Image Image = new();
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly TypeDef Object, Host, Message, Probe;
    internal readonly MethodDef Caller, Before;
    internal readonly FieldDef Code, Flag;
    internal readonly TypeSig Int, UInt, Long, ULong, Bool;
    internal readonly Function Function;
    internal readonly LiftedMethod Lifted;
    internal readonly Node Source, Operation;
    internal readonly HArg Argument;
    internal readonly bool Low, Unsigned, Effect;
    internal readonly string Mode;

    internal Fixture(string mode = "flag")
    {
        Mode = mode; Low = mode is "low-int" or "low-uint" or "low-mask";
        Unsigned = mode == "low-uint"; Effect = mode == "flag-effect";
        var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(Private, null,
            [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([Array.Empty<byte>(), 31, MetaVersion.V31_1]);
        var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(Private, null,
            [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, MetaVersion.V31_1]);
        Model = new Il2CppModel(Image, metadata, binary);
        Int = Model.Sigs.Primitive(Il2CppTypeEnum.I4); UInt = Model.Sigs.Primitive(Il2CppTypeEnum.U4);
        Long = Model.Sigs.Primitive(Il2CppTypeEnum.I8); ULong = Model.Sigs.Primitive(Il2CppTypeEnum.U8);
        Bool = Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);
        var assembly = new AssemblyModel { Name = "ScalarArgumentFieldRuntime", ImageName = "ScalarArgumentFieldRuntime.dll" };
        TypeDef Type(int index, string name, uint flags = 1)
        {
            var type = new TypeDef { Index = index, Name = name, Namespace = "ScalarArgumentFieldRuntime", Assembly = assembly, Flags = flags };
            type.Sig = Model.Sigs.TypeDef(type); return type;
        }
        Object = Type(0, "Object"); Object.Namespace = "System";
        Host = Type(1, "Host"); Message = Type(2, "Message", 1 | TypeDef.Sealed | TypeDef.SequentialLayout);
        Probe = Type(3, "Probe"); Model.Types = [Object, Host, Message, Probe];
        Host.BaseType = Object.Sig; Probe.BaseType = Object.Sig;
        Message.IsValueType = true; Message.Sizes = new RawTypeSizes(24, 8, 0, 0);
        Code = new FieldDef { Index = 0, Name = "Code", DeclaringType = Message, Type = Int, Offset = 16, Attrs = 6 };
        Flag = new FieldDef { Index = 1, Name = "Flag", DeclaringType = Message, Type = Bool, Offset = 20, Attrs = 6 };
        Message.Fields = [Code, Flag]; Model.Fields = [Code, Flag];
        Caller = new MethodDef { Index = 0, Name = "Call", DeclaringType = Host, Address = 0x1000,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot,
            ReturnType = mode == "low-int" ? Int : mode == "low-uint" ? UInt : ULong,
            Parameters = [new ParamDef { Position = 0, Name = "message", Type = Message.Sig }] };
        Before = new MethodDef { Index = 1, Name = "Before", DeclaringType = Probe, Address = 0x1800,
            Flags = 6 | MethodDef.Static, Slot = MethodDef.InvalidSlot, ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void) };
        Host.Methods = [Caller]; Probe.Methods = [Before]; Model.Methods = [Caller, Before];
        Model.MethodsByAddress[Before.Address] = [Before];
        Analysis = new ProgramAnalysis(Model, new RuntimeHelpers());
        var block = new Block { Id = 0, Start = 0x1000, End = 0x1040 };
        Function = new Function { Address = 0x1000, End = 0x1040, Regs = RegisterModel.Arm64, Blocks = [block] };
        Source = Function.NewNode(Op.Param, VT.I64, null); Source.Imm = 0; Function.Params[0] = Source;
        Argument = new HArg(0) { Type = Message.Sig };
        if (Effect)
        {
            Image.Word(0x1000, 0xAA0003F3u); // save x0 in x19 across Before
            Node metadataInput = Constant(0);
            Node before = Put(Op.Call, VT.None, 0x1008, metadataInput);
            before.Aux = new CallInfo { Target = Before.Address, Slots = [new(ArgSlotKind.IntReg, 0)] };
            Image.Word(0x1008, 0x94000000u | ((uint)((Before.Address - 0x1008) >> 2) & 0x03FFFFFFu));
        }
        if (mode is "low-int" or "low-uint")
        {
            Operation = Put(Op.Trunc, VT.I32, 0x1010, Source); Image.Word(0x1010, 0x2A0003E0u);
        }
        else
        {
            Operation = Put(Op.And, VT.I64, 0x1010, Source, Constant(mode == "low-mask" ? 0xFFFFFFFFL : 0x100000000L));
            Image.Word(0x1010, mode == "low-mask" ? 0x92407C00u : Effect ? 0x92600260u : 0x92600000u);
        }
        Put(Op.Return, VT.None, 0x1014, Operation); Image.Word(0x1014, 0xD65F03C0u);
        Lifted = new LiftedMethod { Method = Caller, Function = Function,
            Abi = Analysis.Abi.For(Caller, [], []), Normalization = new NormalizeResult() };
    }

    internal TypeDef PreparePrefix()
    {
        var prefix = new TypeDef { Index = Model.Types.Length, Name = "Prefix", Namespace = "ScalarArgumentFieldRuntime",
            Assembly = Host.Assembly, Flags = 1 | TypeDef.Sealed | TypeDef.SequentialLayout, IsValueType = true,
            Sizes = new RawTypeSizes(24, 8, 0, 0) };
        prefix.Sig = Model.Sigs.TypeDef(prefix);
        prefix.Fields = [new FieldDef { Index = Model.Fields.Length, Name = "A", DeclaringType = prefix, Type = Int, Offset = 16, Attrs = 6 },
            new FieldDef { Index = Model.Fields.Length + 1, Name = "B", DeclaringType = prefix, Type = Int, Offset = 20, Attrs = 6 }];
        Model.Types = [.. Model.Types, prefix]; Model.Fields = [.. Model.Fields, .. prefix.Fields];
        return prefix;
    }
    internal void AddPrefixArgument(TypeDef prefix)
    {
        Caller.Flags &= unchecked((ushort)~MethodDef.Static);
        Caller.Parameters = [new ParamDef { Position = 0, Name = "prefix", Type = prefix.Sig },
            new ParamDef { Position = 1, Name = "message", Type = Message.Sig }];
        Argument.Index = 1;
        Lifted.Abi = new Aapcs64Abi(Model, new LayoutCalculator(Model)).For(Caller, [], []);
        int position = Lifted.Abi.Params.Single(p => p.Role == ParamRole.Argument && p.ArgumentIndex == 1).Position;
        Source.Imm = Function.Regs.IntArgs[position]; Function.Params.Clear(); Function.Params[(int)Source.Imm] = Source;
    }
    internal void ExpandPrefix(TypeDef prefix)
    {
        prefix.Sizes = new RawTypeSizes(32, 16, 0, 0);
        prefix.Fields[0].Type = Long; prefix.Fields[1].Type = Long; prefix.Fields[1].Offset = 24;
    }

    internal Node Constant(long value)
    { Node node = Function.NewNode(Op.Const, VT.I64, null); node.Imm = value; return node; }
    internal Node Put(Op op, VT type, ulong pc, params Node[] inputs)
    { Block block = Function.Blocks[0]; Node node = Function.NewNode(op, type, block, inputs); node.Addr = pc; block.Nodes.Add(node); return node; }
    internal (HirBuilder Builder, HMethod Body) Build()
    { var builder = new HirBuilder(Analysis, Lifted); return (builder, builder.Build()); }
    internal Type ProofType => typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.ScalarArgumentFieldBits")!;
    internal object? Capture() => ProofType.GetMethod("Capture", Static)!.Invoke(null,
        [Model, Lifted, Argument, new Func<TypeSig, TypeLayout>(Analysis.Layouts.Of)]);
    internal bool Current(object proof) => (bool)ProofType.GetMethod("Current", Private)!.Invoke(proof, null)!;
    internal HExpr? LowValue(object proof, TypeSig target) => (HExpr?)ProofType.GetMethod("LowNumber", Private)!.Invoke(proof, [target]);
    internal HExpr? MaskValue(object proof, ulong mask, TypeSig target) => (HExpr?)ProofType.GetMethod("Mask", Private)!.Invoke(proof, [mask, target]);
    internal static object? Member(object target, string name) => target.GetType().GetField(name, Private)?.GetValue(target) ??
        target.GetType().GetProperty(name, Private)?.GetValue(target);
    internal HArg CachedArgument(HirBuilder builder) => (HArg)Member(((IDictionary)Member(builder, "_sem")!)[Source]!, "Expr")!;
}

internal sealed class Image : NativeImage
{
    public override ImageFormat Format => ImageFormat.Elf;
    internal Image()
    {
        Arch = CpuArch.Arm64; Os = TargetOs.Android; PointerSize = 8; MemoryBase = 0x1000; Memory = new byte[0x1000];
        Sections.Add(new ImageSection(".text", MemoryBase, (ulong)Memory.Length, SectionFlags.Read | SectionFlags.Execute));
        FunctionTable.Add(new(0x1000, 0x1040, 0)); FunctionTable.Add(new(0x1800, 0x1804, 0));
        for (ulong at = 0x1000; at < 0x2000; at += 4) Word(at, 0xD503201Fu);
        Word(0x1800, 0xD65F03C0u);
    }
    internal void SetPointerSize(int value) => PointerSize = value;
    internal void Word(ulong address, uint value) => BinaryPrimitives.WriteUInt32LittleEndian(
        Memory.AsSpan(checked((int)(address - MemoryBase)), 4), value);
}
