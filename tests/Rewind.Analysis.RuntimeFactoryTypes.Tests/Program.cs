using System.Collections;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private const int PairWriterAddress = 0x1000, PairAssertAddress = 0x1800;
    private static int assertions;
    private static void Check(bool value, string reason)
    { assertions++; if (!value) throw new InvalidOperationException(reason); }
    private static object Get(object value, string name) => value.GetType().GetField(name, All)!.GetValue(value)!;
    private static object? Invoke(object value, string name, params object?[] args) => value.GetType().GetMethod(name, All)!.Invoke(value, args);
    private const int PairHeader = 0x200, PairCie = 0x300, PairWriterFde = 0x320,
        PairAssertFde = 0x340, PairNames = 0x2800, PairSections = 0x3000, PairFileSize = 0x3400;

    private static void Pair16(byte[] bytes, int at, ushort value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(at, 2), value);
    private static void Pair32(byte[] bytes, int at, uint value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), value);
    private static void Pair64(byte[] bytes, int at, ulong value) =>
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(at, 8), value);
    private static byte[] FactoryElf(uint[] body)
    {
        byte[] bytes = new byte[PairFileSize];
        bytes[0] = 0x7F; bytes[1] = (byte)'E'; bytes[2] = (byte)'L'; bytes[3] = (byte)'F';
        bytes[4] = 2; bytes[5] = 1; bytes[6] = 1;
        Pair16(bytes, 16, 3); Pair16(bytes, 18, 183); Pair32(bytes, 20, 1);
        Pair64(bytes, 32, 0x40); Pair64(bytes, 40, PairSections);
        Pair16(bytes, 52, 64); Pair16(bytes, 54, 56); Pair16(bytes, 56, 1);
        Pair16(bytes, 58, 64); Pair16(bytes, 60, 5); Pair16(bytes, 62, 4);
        Pair32(bytes, 0x40, 1); Pair32(bytes, 0x44, 5);
        Pair64(bytes, 0x48, 0); Pair64(bytes, 0x50, 0); Pair64(bytes, 0x58, 0);
        Pair64(bytes, 0x60, PairFileSize); Pair64(bytes, 0x68, PairFileSize); Pair64(bytes, 0x70, 0x1000);
        var names = new List<byte> { 0 };
        uint Name(string value)
        {
            uint at = (uint)names.Count;
            names.AddRange(System.Text.Encoding.ASCII.GetBytes(value)); names.Add(0); return at;
        }
        uint textName = Name(".text"), headerName = Name(".eh_frame_hdr"),
            frameName = Name(".eh_frame"), namesName = Name(".shstrtab");
        void Section(int index, uint name, uint kind, ulong flags, ulong address, ulong offset, ulong size)
        {
            int at = PairSections + index * 64;
            Pair32(bytes, at, name); Pair32(bytes, at + 4, kind); Pair64(bytes, at + 8, flags);
            Pair64(bytes, at + 16, address); Pair64(bytes, at + 24, offset); Pair64(bytes, at + 32, size);
            Pair64(bytes, at + 48, 8);
        }
        Section(1, textName, 1, 6, 0x1000, 0x1000, 0x1100);
        Section(2, headerName, 1, 2, PairHeader, PairHeader, 28);
        Section(3, frameName, 1, 2, PairCie, PairCie, 0x100);
        Section(4, namesName, 3, 0, 0, PairNames, (ulong)names.Count);
        names.CopyTo(bytes, PairNames);

        bytes[PairHeader] = 1; bytes[PairHeader + 1] = 0x1B;
        bytes[PairHeader + 2] = 3; bytes[PairHeader + 3] = 0x3B;
        Pair32(bytes, PairHeader + 4, PairCie - PairHeader - 4); Pair32(bytes, PairHeader + 8, 2);
        Pair32(bytes, PairHeader + 12, PairWriterAddress - PairHeader);
        Pair32(bytes, PairHeader + 16, PairWriterFde - PairHeader);
        Pair32(bytes, PairHeader + 20, PairAssertAddress - PairHeader);
        Pair32(bytes, PairHeader + 24, PairAssertFde - PairHeader);
        Pair32(bytes, PairCie, 16); Pair32(bytes, PairCie + 4, 0);
        byte[] cie = [1, (byte)'z', (byte)'R', 0, 1, 0x78, 30, 1, 0x1B, 0x0C, 31, 0];
        cie.CopyTo(bytes, PairCie + 8);
        void Fde(int at, int start, int length)
        {
            Pair32(bytes, at, 16); Pair32(bytes, at + 4, (uint)(at + 4 - PairCie));
            Pair32(bytes, at + 8, (uint)(start - at - 8)); Pair32(bytes, at + 12, (uint)length);
            bytes[at + 16] = 0;
        }
        Fde(PairWriterFde, PairWriterAddress, body.Length * 4); Fde(PairAssertFde, PairAssertAddress, 4);
        for (int i = 0; i < body.Length; i++) Pair32(bytes, PairWriterAddress + i * 4, body[i]);
        Pair32(bytes, PairAssertAddress, 0xD65F03C0);
        return bytes;
    }

    private sealed class Fixture
    {
        public readonly ElfImage Image;
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly TypeDef Object, Type, Activator, Nullable, Product;
        public readonly MethodDef Factory, Create, GetTypeMethod;
        public Fixture(uint[]? body = null)
        {
            // mov w1, #0; b Activator.CreateInstance(Type, bool)
            Image = new ElfImage(FactoryElf(body ?? [0x52800001, 0x140001FF]), "factory-proof.so");
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "CoreFixture", ImageName = "CoreFixture.dll" };
            TypeDef Define(int index, string name)
            {
                var type = new TypeDef { Index = index, Token = 0x02000001U + (uint)index,
                    Assembly = assembly, Namespace = "System", Name = name, Flags = 1 };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type);
                ((IDictionary)Get(Model, "_typesByName"))[type.FullName] = type;
                return type;
            }
            Object = Define(0, "Object"); Type = Define(1, "Type"); Activator = Define(2, "Activator");
            Nullable = Define(3, "Nullable"); Product = Define(4, "Product"); Product.BaseType = Object.Sig;
            MethodDef Method(int index, TypeDef owner, string name, ulong address, TypeSig result, bool isStatic, params TypeSig[] parameters) => new()
            {
                Index = index, Token = 0x06000001U + (uint)index, DeclaringType = owner,
                Name = name, Address = address, ReturnType = result, Flags = (ushort)(6 | (isStatic ? MethodDef.Static : 0)),
                Slot = MethodDef.InvalidSlot, Parameters = parameters.Select((type, i) => new ParamDef { Position = i, Name = "p" + i, Type = type }).ToArray()
            };
            Factory = Method(0, Product, "Factory", 0x1000, Object.Sig, true, Type.Sig);
            Create = Method(1, Activator, "CreateInstance", 0x1800, Object.Sig, true, Type.Sig, Model.Sigs.Primitive(Il2CppTypeEnum.Boolean));
            GetTypeMethod = Method(2, Object, "GetType", 0, Type.Sig, false);
            Product.Methods = [Factory]; Activator.Methods = [Create]; Object.Methods = [GetTypeMethod];
            Model.Assemblies = [assembly]; Model.Types = [Object, Type, Activator, Nullable, Product];
            Model.Methods = [Factory, Create, GetTypeMethod];
            Model.MethodsByAddress[0x1000] = [Factory]; Model.MethodsByAddress[0x1800] = [Create];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
        }
        public bool Preserves() => (bool)typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.NativeReferenceTypeFactory", true)!
            .GetMethod("Preserves", All, [typeof(ProgramAnalysis), typeof(MethodDef)])!.Invoke(null, [Analysis, Factory])!;
    }

    private static void Main()
    {
        var good = new Fixture();
        Check(good.Preserves(), "Complete LSDA-free factory tail preserves the incoming Type");
        Check(good.Preserves(), "Repeated proof returns the same result");
        foreach (string shape in new[] { "wrong-return", "wrong-type-argument", "wrong-method", "ambiguous", "fully-shared", "return-buffer", "unknown-instruction", "wrong-type-source", "unknown-tail" })
        {
            uint[]? words = shape switch
            {
                "unknown-instruction" => [0xFFFFFFFF, 0x140001FF],
                "wrong-type-source" => [0xD2800000, 0x140001FF],
                "unknown-tail" => [0x52800001, 0x14000200],
                _ => null
            };
            var f = new Fixture(words);
            if (shape == "wrong-return") f.Factory.ReturnType = f.Model.Sigs.Primitive(Il2CppTypeEnum.I8);
            if (shape == "wrong-type-argument") f.Factory.Parameters[0].Type = f.Object.Sig;
            if (shape == "wrong-method") f.Create.Name = "Other";
            if (shape == "ambiguous") f.Model.MethodsByAddress[0x1000].Add(f.Create);
            if (shape == "fully-shared") f.Analysis.Abi.For(f.Factory, [], []).UsesFullySharedRuntime = true;
            if (shape == "return-buffer") f.Analysis.Abi.For(f.Factory, [], []).UsesFullySharedReturnBuffer = true;
            Check(!f.Preserves(), "Factory proof rejects " + shape);
        }
        // Exercise the production call postcondition without pre-populating its type map.
        var function = new Function { Address = 0x1000, End = 0x1008, Regs = RegisterModel.Arm64 };
        var block = new Block { Id = 0, Start = 0x1000, End = 0x1008 }; function.Blocks.Add(block);
        var builder = new HirBuilder(good.Analysis, new LiftedMethod { Function = function, Method = good.Factory,
            Abi = good.Analysis.Abi.For(good.Factory, [], []), ClassArguments = [], MethodArguments = [], Normalization = new NormalizeResult() });
        Node subject = function.NewNode(Op.Param, VT.I64, null);
        Node getType = function.NewNode(Op.Call, VT.None, block, subject);
        getType.Aux = new CallInfo { Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] }; block.Nodes.Add(getType);
        Node projected = function.NewNode(Op.Proj, VT.I64, block, getType); projected.Imm = CallResult.IntReturn; block.Nodes.Add(projected);
        Node call = function.NewNode(Op.Call, VT.None, block, projected);
        call.Aux = new CallInfo { Target = good.Factory.Address, Slots = [new ArgSlot(ArgSlotKind.IntReg, 0)] }; block.Nodes.Add(call);
        // The builder was made before these nodes: refresh the authoritative consumer table.
        var uses = (Dictionary<Node, List<Node>>)Get(builder, "_uses"); uses[getType] = [projected];
        var positions = (Dictionary<Node, int>)Get(builder, "_position");
        for (int i = 0; i < block.Nodes.Count; i++) positions[block.Nodes[i]] = i;
        var receiver = new HArg(0) { Type = good.Product.Sig };
        var query = new HCall { Method = good.GetTypeMethod, This = receiver, Type = good.Type.Sig };
        object?[] queryArgs = [getType, query, ReturnKind.Integer, good.Type.Sig, false];
        Invoke(builder, "RefineRuntimeFactoryResult", queryArgs);
        var original = new HCall { Method = good.Factory, Arguments = [query], Type = good.Object.Sig };
        object?[] args = [call, original, ReturnKind.Integer, good.Object.Sig, false];
        HExpr result = (HExpr)Invoke(builder, "RefineRuntimeFactoryResult", args)!;
        Check(result is HTypeExpr { Op: HTypeOp.CastClass } cast && ReferenceEquals(cast.Operand, original) &&
            ReferenceEquals(cast.Target, good.Product.Sig), "Result refinement retains the exact original factory call");
        Check(ReferenceEquals(args[3], good.Product.Sig), "Refinement updates the result's managed type");
        args = [call, original, ReturnKind.Integer, good.Object.Sig, true];
        Check(ReferenceEquals(Invoke(builder, "RefineRuntimeFactoryResult", args), original), "Tail result is unchanged");
        Console.WriteLine($"RUNTIME_FACTORY_TYPES_PASS assertions={assertions}");
    }
}
