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
    private static byte[] FactoryElf(uint[] body, uint[] callee)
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
        Fde(PairWriterFde, PairWriterAddress, body.Length * 4); Fde(PairAssertFde, PairAssertAddress, callee.Length * 4);
        for (int i = 0; i < body.Length; i++) Pair32(bytes, PairWriterAddress + i * 4, body[i]);
        for (int i = 0; i < callee.Length; i++) Pair32(bytes, PairAssertAddress + i * 4, callee[i]);
        return bytes;
    }

    private static void Property(object obj, string name, object value) => obj.GetType().GetProperty(name, All)!.SetValue(obj, value);
    private sealed class Fixture
    {
        public readonly ElfImage Image;
        public readonly Il2CppModel Model;
        public readonly ProgramAnalysis Analysis;
        public readonly MethodPipeline Pipeline;
        public readonly TypeDef Face, First, Second, Aggregate;
        public readonly MethodDef Declaration, A, B;
        public readonly object Proof;
        public readonly Function Fn = new() { Address = 0x2000, End = 0x2040, Regs = RegisterModel.Arm64 };
        public readonly Node Dispatch;
        public Fixture(bool retaining = false)
        {
            byte[] bytes = FactoryElf([0xD65F03C0], retaining ? [0xF9000001, 0xD65F03C0] : [0xD65F03C0]);
            WordLayout code = WordLayout.CodeRegistration(3900), data = WordLayout.MetadataRegistration(3900);
            void Registration(int address, WordLayout layout, string name, ulong value) => Pair64(bytes, address + 8 * layout.IndexOf(name), value);
            Registration(0x2200, code, "codeGenModulesCount", 1); Registration(0x2200, code, "codeGenModules", 0x2500);
            Registration(0x2300, data, "typesCount", 6); Registration(0x2300, data, "typeDefinitionsSizesCount", 6);
            Registration(0x2300, data, "fieldOffsetsCount", 6); Pair64(bytes, 0x2500, 0x2600);
            Pair32(bytes, 0x2000, 0xF9400000); Pair32(bytes, 0x2004, 0xF9400000);
            Image = new ElfImage(bytes, "interface-targets.so");
            var metadata = (MetadataFile)typeof(MetadataFile).GetConstructor(All, null,
                [typeof(byte[]), typeof(int), typeof(int)], null)!.Invoke([new byte[32], 39, 3900]);
            var binary = (Il2CppBinary)typeof(Il2CppBinary).GetConstructor(All, null,
                [typeof(NativeImage), typeof(int)], null)!.Invoke([Image, 3900]);
            Property(binary, "CodeRegistrationVa", 0x2200UL); Property(binary, "MetadataRegistrationVa", 0x2300UL);
            Property(binary, "TableTypeCount", 6);
            var module = new RawCodeGenModule { Va = 0x2600, Name = "Fixture.dll", MethodPointers = [0, 0x1000, 0x1800] };
            binary.Modules = [module]; binary.ModulesByName[module.Name] = module;
            binary.TypeSizes = new RawTypeSizes[6]; binary.FieldOffsetPointers = new ulong[6];
            Model = new Il2CppModel(Image, metadata, binary);
            var assembly = new AssemblyModel { Name = "Fixture", ImageName = module.Name, Module = module };
            TypeDef Define(int index, string ns, string name, uint flags = 1)
            {
                var type = new TypeDef { Index = index, Assembly = assembly, Token = 0x02000001U + (uint)index,
                    Namespace = ns, Name = name, Flags = flags };
                type.Sig = Model.Sigs.TypeDef(type); assembly.Types.Add(type);
                binary.Types.Add(new RawType { Type = Il2CppTypeEnum.Class, DefinitionIndex = index });
                ((Dictionary<string, TypeDef>)Get(Model, "_typesByName"))[type.ReflectionName] = type;
                return type;
            }
            TypeDef root = Define(0, "System", "Object"), array = Define(1, "System", "Array", 0x81);
            Face = Define(2, "Fixture", "IFace", 0xA1); First = Define(3, "Fixture", "First");
            Second = Define(4, "Fixture", "Second"); Aggregate = Define(5, "Fixture", "Aggregate");
            Aggregate.IsValueType = true; Aggregate.Sizes = new RawTypeSizes(40, 24, 0, 0);
            binary.Types[5].Type = Il2CppTypeEnum.ValueType;
            array.BaseType = First.BaseType = Second.BaseType = root.Sig;
            First.Interfaces = Second.Interfaces = [Face.Sig];
            First.InterfaceOffsets = Second.InterfaceOffsets = [(Face.Sig, 0)];
            MethodDef Method(int index, TypeDef owner, ulong address, ushort flags) => new()
            {
                Index = index, Token = 0x06000001U + (uint)index, Name = "Invoke", DeclaringType = owner,
                Address = address, Flags = flags, Slot = 0, ReturnType = Model.Sigs.Primitive(Il2CppTypeEnum.Void),
                Parameters = [new ParamDef { Position = 0, Name = "value", Type = Aggregate.Sig }]
            };
            Declaration = Method(0, Face, 0, 0x446); A = Method(1, First, 0x1000, 0x46); B = Method(2, Second, 0x1800, 0x46);
            Face.Methods = [Declaration]; First.Methods = [A]; Second.Methods = [B];
            First.VTable = [((uint)UsageKind.MethodDef << 29) | 2]; Second.VTable = [((uint)UsageKind.MethodDef << 29) | 4];
            Model.Types = assembly.Types.ToArray(); Model.Assemblies = [assembly]; Model.Methods = [Declaration, A, B];
            Model.MethodsByAddress[A.Address] = [A]; Model.MethodsByAddress[B.Address] = [B];
            metadata.Images = [new ImageRow { Name = module.Name, AssemblyIndex = 0, TypeStart = 0, TypeCount = 6 }];
            metadata.Assemblies = [new AssemblyRow { Name = assembly.Name, ImageIndex = 0 }];
            metadata.Types = Model.Types.Select(t => new TypeDefRow { ByvalTypeIndex = t.Index, Token = t.Token,
                ParentIndex = t.BaseType == null ? -1 : 0, Flags = t.Flags,
                InterfacesCount = (ushort)t.Interfaces.Length, InterfacesStart = t.Index == 4 ? 1 : 0,
                InterfaceOffsetsCount = (ushort)t.InterfaceOffsets.Length, InterfaceOffsetsStart = t.Index == 4 ? 1 : 0,
                VtableCount = (ushort)t.VTable.Length, VtableStart = t.Index == 4 ? 1 : 0 }).ToArray();
            metadata.Interfaces = [2, 2]; metadata.InterfaceOffsets = [new() { InterfaceTypeIndex = 2 }, new() { InterfaceTypeIndex = 2 }];
            metadata.VTableMethods = [First.VTable[0], Second.VTable[0]];
            Analysis = new ProgramAnalysis(Model, new Rewind.Analysis.Runtime.RuntimeHelpers());
            Analysis.Defaults.Slots[0x2700] = Face;
            Analysis.Helpers.Add(0x2800, new Rewind.Analysis.Runtime.HelperInfo(
                Rewind.Analysis.Runtime.HelperKind.InterfaceInvokeDataSlow, 3, false, true, "lookup"));
            Pipeline = new MethodPipeline(Analysis);
            Proof = Activator.CreateInstance(typeof(Normalizer).Assembly.GetType("Rewind.Analysis.Recover.RegisteredInterfaceTargets", true)!, All, null, [Analysis], null)!;
            var block = new Block(); Fn.Blocks.Add(block);
            Node Node(Op op, VT type, params Node[] inputs)
            { Node n = Fn.NewNode(op, type, block, inputs); block.Nodes.Add(n); return n; }
            Node Constant(long value) { Node n = Fn.NewNode(Op.Const, VT.I64, null); n.Imm = value; return n; }
            Node receiver = Fn.NewNode(Op.Param, VT.I64, null), value = Fn.NewNode(Op.Param, VT.I64, null);
            Fn.Params[0] = receiver; Fn.Params[1] = value;
            Node face = Fn.NewNode(Op.SlotValue, VT.I64, null); face.Imm = 0x2700;
            Node slow = Node(Op.Call, VT.None, receiver, face, Constant(0));
            slow.Aux = new CallInfo { Target = 0x2800, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)] };
            Node entry = Node(Op.Proj, VT.I64, slow); entry.Imm = CallResult.IntReturn;
            Node codePointer = Node(Op.Load, VT.I64, entry); codePointer.Addr = 0x2000;
            Node descriptor = Node(Op.Load, VT.I64, Node(Op.Add, VT.I64, entry, Constant(8))); descriptor.Addr = 0x2004;
            Dispatch = Node(Op.Call, VT.None, codePointer, receiver, value, descriptor, Constant(123));
            Dispatch.Aux = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)] };
            Node(Op.Return, VT.None);
        }
        public object Contract(MethodAbi? abi = null, int slot = 0) => Activator.CreateInstance(
            typeof(Normalizer).GetNestedType("InterfaceInputContract", All)!, All, null,
            [Dispatch.In[1], Face.Sig, slot, abi ?? Analysis.Abi.For(Declaration, [], [])], null)!;
        public ulong[]? Targets(object? contract = null) => (ulong[]?)Invoke(Proof, "Of", contract ?? Contract());
        public IDictionary Parks() => (IDictionary)Invoke(Pipeline, "RawInterfaceParks", Fn)!;
        public void Word(ulong address, ulong value) => BitConverter.GetBytes(value).CopyTo(
            (byte[])typeof(NativeImage).GetField("Memory", All)!.GetValue(Image)!, (int)(address - Image.MemoryStart));
    }
    private static void Main()
    {
        var good = new Fixture();
        Check(good.Targets() is [0x1000, 0x1800], "Complete registration enumerates both concrete targets");
        Check(good.Targets() is [0x1000, 0x1800], "Repeated target enumeration preserves the full set");
        var incompatible = new MethodAbi { Known = false, ReturnType = good.Declaration.ReturnType };
        Check(good.Targets(good.Contract(incompatible)) == null, "Cached interface/slot cannot authorize an incompatible ABI");
        Check(good.Targets(good.Contract(slot: -1)) == null && good.Targets(good.Contract(slot: 1)) == null, "Slot range is exact");
        Action<Fixture>[] rejected = [
            f => Property(f.Model.Binary, "CodeRegistrationVa", 0UL),
            f => f.Word(0x2500, 0x2608),
            f => f.Word(0x2200 + (ulong)WordLayout.CodeRegistration(3900).IndexOf("codeGenModulesCount") * 8, 2),
            f => f.Model.Binary.TypeSizes = [],
            f => f.Model.Metadata.Images[0].TypeCount = 5,
            f => f.Model.Metadata.Assemblies[0].ImageIndex = 1,
            f => f.Model.Metadata.Types[4].ParentIndex = 100,
            f => f.Model.Metadata.Interfaces[1] = 0,
            f => f.Model.Metadata.InterfaceOffsets[1].Offset = 1,
            f => f.Model.Metadata.VTableMethods[1] = 0,
            f => f.Second.IsValueType = true,
            f => f.Second.Flags |= 0x1000,
            f => f.Model.Metadata.Types[4].Bitfield |= 32,
            f => f.Second.GenericParameters = [new GenericParam()],
            f => f.Second.InterfaceOffsets = [],
            f => f.B.AdjustorThunk = 0x1810,
            f => f.B.Flags |= MethodDef.Static,
            f => f.B.ImplFlags = 0x1000,
            f => f.B.Address = 0,
            f => f.Model.Binary.Modules[0].MethodPointers[2] = 0x1810,
            f => f.Analysis.Abi.For(f.B, [], []).UsesFullySharedRuntime = true,
            f => f.Analysis.Abi.For(f.B, [], []).UsesFullySharedReturnBuffer = true
        ];
        foreach (Action<Fixture> mutate in rejected)
        { var f = new Fixture(); mutate(f); Check(f.Targets() == null, "Incomplete registration or unsupported implementation must reject: " + mutate.Method.Name); }
        foreach (bool retains in new[] { false, true })
        {
            var f = new Fixture(retains); IDictionary parks = f.Parks();
            Check(parks.Contains(f.Dispatch), "Raw dispatch snapshot covers both registered implementations");
            Check((int)Invoke(f.Pipeline, "InterfaceParkingExtent", parks, f.Dispatch, 2)! == 24, "Indirect aggregate uses exact closed storage extent");
            Check((int)Invoke(f.Pipeline, "InterfaceParkingExtent", parks, f.Dispatch, 4)! == Rewind.Analysis.Passes.StackPromotion.NotTaken,
                "ABI-absent capture does not expose stack storage");
            Check((bool)Invoke(f.Pipeline, "InterfaceParkingDoesNotRetain", parks, f.Dispatch, 2)! == !retains,
                "Non-retention requires native-body proof for every implementation");
            Check(!(bool)Invoke(f.Pipeline, "InterfaceParkingDoesNotRetain", parks, f.Dispatch, 1)!, "Receiver is not an indirect by-value aggregate");
            f.Dispatch.In[2] = f.Dispatch.In[1];
            Check(!(bool)Invoke(f.Pipeline, "InterfaceParkingDoesNotRetain", parks, f.Dispatch, 2)!, "Changed input invalidates original dispatch snapshot");
        }
        Console.WriteLine($"REGISTERED_INTERFACE_TARGETS_PASS assertions={assertions}");
    }
}
