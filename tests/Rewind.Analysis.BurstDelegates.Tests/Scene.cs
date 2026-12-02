using System.Reflection;
using System.Security.Cryptography;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using RewindTestFixtures;
using static RewindTestFixtures.NativeUnwindFixture;
using static DelegateWords;

internal sealed class Scene : IDisposable
{
    private const BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Instance | BindingFlags.Static;
    private readonly string path = Path.Combine(Path.GetTempPath(), "rewind-delegate-" + Guid.NewGuid().ToString("N") + ".so");
    internal readonly ProgramAnalysis Analysis;
    internal readonly ElfImage Primary, Unity;
    internal readonly TypeDef Delegate, Multi, Basis, Object, Reflected, Result;
    internal readonly MethodDef Getter, BaseImpl, MultiImpl;
    internal static readonly (int Address, BodyWords Shape)[] PrimaryBodies = [
        (0x1800, DelegateGetMethod), (0x1820, DelegateMulticastMethod), (0x1880, DelegateBaseMethod),
        (0x1980, DelegateCachedMethodTest), (0x19C0, DelegateMethodHandle), (0x1A00, DelegateMethodHandleCore),
        (0x1C00, DelegateApiTail), (0x1C10, DelegateClassRead), (0x1C20, DelegateApiTail), (0x1C30, DelegateMethodRead)];
    internal static readonly (int Address, BodyWords Shape)[] UnityBodies = [
        (0x1A00, UnityDescribeDelegate), (0x1B40, DelegateLookupEntry), (0x1C00, UnityFindMethod),
        (0x1E10, DelegateLookupFlags), (0x1E40, DelegateLookupArguments), (0x1E80, UnityPrepareGetter),
        (0x1F00, UnityClearInvokeArguments), (0x1F40, UnityInvokeGetter), (0x2040, UnityInvokeMethod),
        (0x2140, DelegateArgumentCount)];
    internal static readonly string[] Apis = ["il2cpp_gc_wbarrier_set_field", "il2cpp_object_get_class",
        "il2cpp_method_get_from_reflection", "il2cpp_class_get_methods", "il2cpp_method_get_name",
        "il2cpp_method_get_param", "il2cpp_type_equals", "il2cpp_method_get_param_count",
        "il2cpp_method_is_inflated", "il2cpp_method_is_generic", "il2cpp_method_is_instance",
        "il2cpp_class_get_parent", "il2cpp_runtime_invoke_convert_args", "il2cpp_runtime_invoke"];
    internal static readonly (int Page, int Load, int Api)[] LookupApis = [
        (7,10,3),(62,64,3),(93,95,3),(19,23,4),(21,25,5),(22,27,6),(39,41,7),
        (86,89,7),(66,68,8),(72,74,9),(81,83,10),(106,108,11)];
    private static uint Word(byte[] b, int at) => System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(b.AsSpan(at, 4));
    private static void Link(byte[] b, int body, int index, int target)
    {
        int at = body + index * 4;
        U32(b, at, (Word(b, at) & 0xFC000000U) | (Call(at, target) & 0x03FFFFFFU));
    }
    internal static void Pointer(byte[] b, int body, int page, int load, int got)
    {
        int at = body + page * 4; U32(b, at, Page(at, got, (int)(Word(b, at) & 31)));
        at = body + load * 4; U32(b, at, (Word(b, at) & 0xFFC003FFU) | (uint)((got & 4095) / 8) << 10);
    }
    private static void Bodies(byte[] b, IEnumerable<(int Address, BodyWords Shape)> bodies)
    {
        foreach (var (address, shape) in bodies)
        {
            for (int i = 0; i < shape.Words.Length; i++) U32(b, address + i * 4, shape.Words[i]);
            foreach (int i in shape.Links) Link(b, address, i, 0x2600);
        }
    }
    private static void Ranges(byte[] b, IEnumerable<(int Address, int Size)> ranges)
    {
        var ordered = ranges.OrderBy(r => r.Address).ToArray();
        U32(b, 0x208, (uint)ordered.Length); U64(b, 0x5000 + 3 * 64 + 32, (ulong)(12 + ordered.Length * 8));
        U64(b, 0x5000 + 4 * 64 + 32, 0x800);
        for (int i = 0; i < ordered.Length; i++)
        {
            int at = 0x600 + i * 32; U32(b, 0x20C + i * 8, (uint)(ordered[i].Address - 0x200));
            U32(b, 0x210 + i * 8, (uint)(at - 0x200)); U32(b, at, 16); U32(b, at + 4, (uint)(at + 4 - 0x400));
            U32(b, at + 8, (uint)(ordered[i].Address - at - 8)); U32(b, at + 12, (uint)ordered[i].Size);
        }
    }
    private static void Relro(byte[] b, int start, int size)
    {
        U16(b, 56, 2); U32(b, 0x78, 0x6474E552); U32(b, 0x7C, 4);
        U64(b, 0x80, (ulong)start); U64(b, 0x88, (ulong)start); U64(b, 0x98, (ulong)size); U64(b, 0xA0, (ulong)size);
    }
    internal Scene(Action<byte[]>? primaryMutation = null, Action<byte[]>? unityMutation = null)
    {
        Primary = NativeManagedObjectFixture.Primary(b =>
        {
            Bodies(b, PrimaryBodies);
            Ranges(b, NativeManagedObjectFixture.Starts.Select((a,i) => (a, NativeManagedObjectFixture.Words[i].Length * 4))
                .Concat(PrimaryBodies.Select(p => (p.Address, p.Shape.Words.Length * 4))));
            Link(b,0x1820,15,0x1880); Link(b,0x1880,8,0x2700); Link(b,0x1880,15,0x1980);
            Link(b,0x1880,27,0x19C0); Link(b,0x1880,54,0x2710); Link(b,0x1880,61,0x2720);
            Link(b,0x19C0,2,0x1A00); Link(b,0x1A00,75,0x2C00);
            Link(b,0x1C00,0,0x1C10); Link(b,0x1C20,0,0x1C30);
            Pointer(b,0x1880,6,7,0x3500); Pointer(b,0x1880,30,31,0x3508);
            U64(b,0x3500,0x3400); U64(b,0x3508,0x3400); U64(b,0x3400,((uint)UsageKind.TypeInfo << 29) | (5U << 1) | 1);
            Relro(b,0x3400,0x300);
            // Dedicated .plt section, separate from the ordinary executable bodies.
            U16(b,60,8); U64(b,0x5000 + 64 + 32,0x1C00);
            NativeSymbolsFixture.Text(b,0x4800+90,".plt"); int sh = 0x5000 + 7 * 64;
            U32(b,sh,90); U32(b,sh+4,1); U64(b,sh+8,6); U64(b,sh+16,0x2C00); U64(b,sh+24,0x2C00); U64(b,sh+32,16);
            U32(b,0x2C00,Page(0x2C00,0x3600,16)); U32(b,0x2C04,Memory(17,16,0x600,load:true));
            U32(b,0x2C08,Add(16,16,0x600)); U32(b,0x2C0C,0xD61F0220);
            primaryMutation?.Invoke(b);
        });
        Primary.Exports["il2cpp_object_get_class"] = 0x1C00; Primary.Exports["il2cpp_method_get_from_reflection"] = 0x1C20;
        Primary.Exports["il2cpp_method_get_object"] = 0x2800;
        Primary.ImportStubs[0x2C00] = "il2cpp_method_get_object"; Primary.SlotSymbols[0x3600] = "il2cpp_method_get_object";
        Analysis = NativeManagedObjectFixture.Analysis(Primary); var model = Analysis.Model;
        var core = new AssemblyModel { Name = "mscorlib" };
        TypeDef Type(int index, string ns, string name)
        {
            var type = new TypeDef { Index=index, Assembly=core, Namespace=ns, Name=name };
            type.Sig = model.Sigs.TypeDef(type); core.Types.Add(type);
            model.Binary.Types.Add(new RawType { Type=Il2CppTypeEnum.Class, DefinitionIndex=index }); return type;
        }
        Object=Type(0,"System","Object"); Basis=Type(1,"System","Delegate"); Multi=Type(2,"System","MulticastDelegate");
        Delegate=Type(3,"Fixture","Callback"); Result=Type(4,"System.Reflection","MethodInfo"); Reflected=Type(5,"System.Reflection","RuntimeMethodInfo");
        Basis.BaseType=Object.Sig; Multi.BaseType=Basis.Sig; Delegate.BaseType=Multi.Sig; Delegate.Flags=TypeDef.Sealed; Delegate.IsDelegate=true;
        model.Types=core.Types.ToArray(); model.Assemblies=[core];
        int slot = (440 - Analysis.Klass.VTable) / 16;
        if (slot < 0 || Analysis.Klass.VTable + slot * 16 != 440) throw new InvalidOperationException("Fixture layout cannot represent native delegate vtable offset");
        MethodDef Method(int index,TypeDef owner,string name,int address,bool virt) => new() { Index=index,DeclaringType=owner,Name=name,
            Address=(ulong)address,Flags=virt ? MethodDef.Virtual : (ushort)0,Slot=(ushort)slot,ReturnType=Result.Sig };
        Getter=Method(0,Basis,"get_Method",0x1800,false); BaseImpl=Method(1,Basis,"GetMethodImpl",0x1880,true); MultiImpl=Method(2,Multi,"GetMethodImpl",0x1820,true);
        Basis.Methods=[Getter,BaseImpl]; Multi.Methods=[MultiImpl]; model.Methods=[Getter,BaseImpl,MultiImpl];
        Delegate.VTable=new uint[slot+1]; Delegate.VTable[slot]=((uint)UsageKind.MethodDef << 29) | 4;
        Analysis.Helpers.Add(0x2700,new(HelperKind.MetadataInit,1,false,false,"metadata"));
        Analysis.Helpers.Add(0x2710,new(HelperKind.WriteBarrier,2,false,false,"barrier"));
        Analysis.Helpers.Add(0x2720,new(HelperKind.ThrowInvalidCast,2,true,false,"invalid-cast"));
        byte[] unityBytes=NativeSymbolsFixture.Bytes(b =>
        {
            Bodies(b,UnityBodies);
            Ranges(b,new (int,int)[] {(0x1000,384),(0x1200,112),(0x1400,280),(0x1600,116),(0x1700,16),(0x2180,16),(0x21A0,16)}
                .Concat(UnityBodies.Select(p=>(p.Address,p.Shape.Words.Length*4))));
            Relro(b,0x3300,0x600);
            for(int i=0;i<Apis.Length;i++)
            {
                int name=0x3400+i*64,slotAddress=0x4100+i*8;
                NativeSymbolsFixture.Text(b,name,Apis[i]); NativeSymbolsFixture.Candidate(b,0x2200+i*32,slotAddress,name);
                U64(b,0x3800+i*8,(ulong)slotAddress);
            }
            NativeSymbolsFixture.Text(b,0x3280,"get_Method");
            U32(b,0x1A00+14*4,Page(0x1A00+14*4,0x3280,1)); U32(b,0x1A00+15*4,Add(1,1,0x280));
            Link(b,0x1A00,13,0x2180); Link(b,0x1A00,17,0x1B40); Link(b,0x1A00,22,0x1E80); Link(b,0x1A00,27,0x1F40); Link(b,0x1A00,56,0x21A0);
            Link(b,0x1B40,2,0x1C00); Link(b,0x1C00,35,0x2520); Link(b,0x1C00,79,0x1E10); Link(b,0x1C00,97,0x1E40); Link(b,0x1C00,116,0x1C00);
            foreach(var item in LookupApis) Pointer(b,0x1C00,item.Page,item.Load,0x3800+item.Api*8);
            Link(b,0x1E80,6,0x1F00); Pointer(b,0x1E80,8,10,0x3800);
            Pointer(b,0x1F40,4,7,0x3800); Link(b,0x1F40,28,0x2040);
            Link(b,0x2040,11,0x2140); Pointer(b,0x2040,28,31,0x3800); Pointer(b,0x2040,43,46,0x3800);
            Pointer(b,0x2040,12,15,0x3800+7*8); Pointer(b,0x2040,19,22,0x3800+12*8); Pointer(b,0x2040,35,38,0x3800+13*8);
            foreach(var (at,index) in new[] {(0x2180,1),(0x21A0,2)})
            {
                int slotAddress=0x4100+index*8;
                U32(b,at,Page(at,slotAddress,8)); U32(b,at+4,Add(8,8,slotAddress&4095));
                U32(b,at+8,Memory(1,8,0,load:true)); U32(b,at+12,0xD61F0020);
            }
            unityMutation?.Invoke(b);
        });
        File.WriteAllBytes(path,unityBytes); Analysis.BindUnityImage(path,Convert.ToHexString(SHA256.HashData(unityBytes)));
        object dependency=typeof(ProgramAnalysis).GetMethod("FrozenUnityInput",All)!.Invoke(Analysis,null)!;
        Unity=(ElfImage)dependency.GetType().GetProperty("Image",All)!.GetValue(dependency)!;
        NativeSymbolsFixture.Imports(Unity); Unity.ImportStubs[0x2520]="strcmp";
    }
    internal bool Proves()
    {
        A64Instruction[] description=Enumerable.Range(0,UnityDescribeDelegate.Words.Length)
            .Select(i=>A64Decoder.Decode(Unity.U32(0x1A00+(ulong)i*4),0x1A00+(ulong)i*4)).ToArray();
        return (bool)typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!
            .GetMethod("UnityDelegateDescription",All)!.Invoke(null,[Analysis,Unity,description,Delegate])!;
    }
    public void Dispose() { if(File.Exists(path)) File.Delete(path); }
}
