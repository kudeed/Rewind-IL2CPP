using System.Reflection;
using System.Text.Json;
using Rewind.Binary;
using RewindTestFixtures;
using static RewindTestFixtures.NativeUnwindFixture;

internal sealed class Scene
{
    internal const int Table = 0x20000, FdeStart = 0x31200;
    internal sealed record Body(string Name, int Address, Template Template, bool Plain = false);
    private static IEnumerable<Body> Corpus(Type type, bool plain) => type.GetFields(BindingFlags.Static|BindingFlags.NonPublic)
        .OrderBy(f=>f.Name,StringComparer.Ordinal).Select(f=>new Body(f.Name,0,
            plain?new Template((PatternWords)f.GetValue(null)!,[]):(Template)f.GetValue(null)!,plain));
    internal static readonly Body[] Bodies = Corpus(typeof(AllocatorWords),false)
        .Concat(Corpus(typeof(LinearWords),true)).Concat(Corpus(typeof(RegionWords),false)).Concat(Corpus(typeof(HeapWords),false)).Concat(Corpus(typeof(DebugWords),true)).Concat(Corpus(typeof(ManagerCopyWords),false)).Concat(Corpus(typeof(DualWords),true)).Concat(Corpus(typeof(BaseWords),true)).Concat(Corpus(typeof(JobWords),true))
        .Select((body,index)=>body with { Address=index<80?0x1000+index*0x600:0x40000+(index-80)*0x600 }).ToArray();
    internal static readonly Dictionary<string,Body> ByName=Bodies.ToDictionary(b=>b.Name);
    internal readonly byte[] Bytes;
    internal readonly ElfImage Image;
    internal static readonly string[] Imports=["malloc","memcpy","free","getpagesize","mmap","munmap","__errno","madvise","mprotect","printf","pthread_getspecific","pthread_setspecific","__stack_chk_fail","syscall","memset","pthread_self","realloc","memmove","sched_yield","strlen","vsnprintf"];
    internal static readonly (string From,int Index,string To)[] Links=[
        ("UnityGuardAllocate",16,"malloc"),("UnityGuardAllocate",39,"UnityAllocatorAddCounter"),("UnityGuardAllocate",44,"UnityAllocatorAddCounter"),("UnityGuardAllocate",47,"UnityGuardReserve"),
        ("UnityGuardReallocate",19,"memcpy"),("UnityGuardFree",9,"UnityAllocatorAddCounter"),("UnityGuardFree",15,"UnityAllocatorAddCounter"),("UnityGuardFree",25,"free"),("UnityGuardFree",34,"UnityGuardRelease"),
        ("UnityGuardReserve",18,"UnityPageReserveEntry"),("UnityGuardReserve",29,"UnityPageProtectEntry"),("UnityGuardReserve",37,"UnityPageRelease"),
        ("UnityGuardRelease",18,"UnityPageProtectEntry"),("UnityGuardRelease",24,"UnityPageRelease"),
        ("UnityPageReserveEntry",2,"UnityPageReserveCore"),("UnityPageProtectEntry",2,"UnityPageProtectCore"),
        ("UnityPageReserveCore",13,"getpagesize"),("UnityPageReserveCore",152,"mmap"),("UnityPageReserveCore",162,"munmap"),("UnityPageReserveCore",206,"munmap"),
        ("UnityPageReserveCore",164,"__errno"),("UnityPageReserveCore",174,"__errno"),("UnityPageReserveCore",208,"__errno"),
        ("UnityPageProtectCore",12,"getpagesize"),("UnityPageProtectCore",60,"madvise"),("UnityPageProtectCore",102,"madvise"),
        ("UnityPageProtectCore",62,"__errno"),("UnityPageProtectCore",104,"__errno"),("UnityPageProtectCore",144,"__errno"),("UnityPageProtectCore",142,"mprotect"),
        ("UnityPageRelease",10,"getpagesize"),("UnityPageRelease",50,"munmap"),("UnityPageRelease",52,"__errno"),
        ("UnityTlsfAlignedAllocate",35,"UnityTlsfFindFree"),("UnityTlsfAlignedAllocate",63,"UnityTlsfSplitBlock"),("UnityTlsfAlignedAllocate",74,"UnityTlsfInsertFree"),("UnityTlsfAlignedAllocate",82,"UnityTlsfPrepareUsed"),
        ("UnityTlsfAlignedReallocate",9,"UnityTlsfFree"),("UnityTlsfAlignedReallocate",47,"UnityTlsfMergeNext"),("UnityTlsfAlignedReallocate",69,"UnityTlsfAlignedAllocate"),("UnityTlsfAlignedReallocate",89,"UnityTlsfTrimUsed"),
        ("UnityTlsfFree",20,"UnityTlsfRemoveFree"),("UnityTlsfFree",32,"UnityTlsfMergeNext"),("UnityTlsfFree",37,"UnityTlsfInsertFree"),
        ("UnityTlsfFindFree",48,"UnityTlsfUnlinkFree"),("UnityTlsfPrepareUsed",12,"UnityTlsfSplitBlock"),("UnityTlsfPrepareUsed",22,"UnityTlsfInsertFree"),
        ("UnityTlsfRemoveFree",18,"UnityTlsfUnlinkFree"),("UnityTlsfRemovePool",18,"UnityTlsfUnlinkFree"),("UnityTlsfMergeNext",10,"UnityTlsfRemoveFree"),
        ("UnityTlsfTrimUsed",11,"UnityTlsfSplitBlock"),("UnityTlsfTrimUsed",18,"UnityTlsfMergeNext"),("UnityTlsfTrimUsed",23,"UnityTlsfInsertFree"),
        ("UnityTlsfAddPool",7,"printf"),("UnityTlsfAddPool",20,"printf"),("UnityTlsfAddPool",31,"UnityTlsfInsertFree"),("UnityTlsfCreate",6,"printf")];
    internal static readonly (int Offset,string Name)[] Slots=[(16,"UnityGuardAllocate"),(24,"UnityGuardReallocate"),(32,"UnityGuardFree"),
        (40,"UnityOwnershipTryFreeBody"),(48,"UnityGuardContains"),(56,"UnityGuardSize"),(64,"UnityOwnershipSearchableBody")];
    internal static int Address(string name)=>ByName.TryGetValue(name,out var body)?body.Address:0x1F000+Array.IndexOf(Imports,name)*16;
    internal static uint Word(byte[] b,int at)=>System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(b.AsSpan(at,4));
    internal static void Link(byte[] b,int at,int target)=>U32(b,at,(Word(b,at)&0xFC000000U)|(Call(at,target)&0x03FFFFFFU));
    internal static int LiteralAddress(Body body,int index)
    {
        int ordinal=Bodies.Take(Array.IndexOf(Bodies,body)).Sum(b=>b.Template.Literals.Length)+index;
        return (body.Template.Literals[index] is { Writable: true, Pointer: false }?0x28000:0x21000)+ordinal*16;
    }
    internal Scene(Action<byte[]>? mutate=null)
    {
        byte[] b=new Fixture().Bytes; Array.Resize(ref b,0x80000);
        Array.Copy(b,0x5000,b,0x3F000,6*64); Array.Copy(b,0x4800,b,0x3E000,100); Array.Clear(b,0x1000,0x1F000);
        U64(b,40,0x3F000); U64(b,0x60,(ulong)b.Length); U64(b,0x68,(ulong)b.Length);
        U16(b,56,2);U32(b,0x78,0x6474E552);U32(b,0x7C,4);U64(b,0x80,0x20000);U64(b,0x88,0x20000);U64(b,0x98,0x8000);U64(b,0xA0,0x8000);
        U64(b,0x3F000+64+32,0x1F000);
        U64(b,0x3F000+2*64+16,0x20000);U64(b,0x3F000+2*64+24,0x20000);U64(b,0x3F000+2*64+32,0x8000);
        U64(b,0x3F000+3*64+32,(ulong)(12+Bodies.Length*8));U64(b,0x3F000+4*64+32,0xC00);
        U64(b,0x3F000+5*64+24,0x3E000);U64(b,0x3F000+5*64+16,0x3E000);
        U16(b,60,8);int sh=0x3F000+6*64;U32(b,sh+4,1);U64(b,sh+8,3);U64(b,sh+16,0x28000);U64(b,sh+24,0x28000);U64(b,sh+32,0x8000);
        // Keep the growing sorted unwind index separate from the CIE/FDE storage.
        const int header=0x30000, cie=0x31000;
        Array.Copy(b,0x400,b,cie,20);
        U64(b,0x3F000+4*64+16,cie);U64(b,0x3F000+4*64+24,cie);U64(b,0x3F000+4*64+32,0x4000);
        sh=0x3F000+7*64;U32(b,sh,100);U32(b,sh+4,1);U64(b,sh+8,6);
        U64(b,sh+16,0x40000);U64(b,sh+24,0x40000);U64(b,sh+32,0x30000);
        System.Text.Encoding.ASCII.GetBytes(".text.extra\0").CopyTo(b,0x3E000+100);
        U64(b,0x3F000+5*64+32,112);
        Array.Copy(b,0x200,b,header,12);
        U64(b,0x3F000+3*64+16,header);U64(b,0x3F000+3*64+24,header);
        U32(b,header+4,unchecked((uint)(cie-header-4)));U32(b,header+8,(uint)Bodies.Length);
        if(FdeStart+Bodies.Length*32>0x35000 || Bodies[^1].Address+0x600>0x70000 || Bodies.Any(body=>body.Template.Shape.Words.Length*4>0x600))
            throw new InvalidOperationException("Native corpus exceeds isolated code/unwind fixture ranges.");
        for(int i=0;i<Bodies.Length;i++)
        {
            Body body=Bodies[i];int fde=FdeStart+i*32;
            U32(b,header+12+i*8,unchecked((uint)(body.Address-header)));U32(b,header+16+i*8,unchecked((uint)(fde-header)));U32(b,fde,16);U32(b,fde+4,(uint)(fde+4-cie));
            U32(b,fde+8,(uint)(body.Address-fde-8));U32(b,fde+12,(uint)body.Template.Shape.Words.Length*4);
            for(int j=0;j<body.Template.Shape.Words.Length;j++)U32(b,body.Address+j*4,body.Template.Shape.Words[j]);
            foreach(int link in body.Template.Shape.Links)Link(b,body.Address+link*4,0x1F300);
            for(int j=0;j<body.Template.Literals.Length;j++)
            {
                Literal literal=body.Template.Literals[j];int at=LiteralAddress(body,j),page=body.Address+literal.Page*4,use=body.Address+literal.Use*4;
                U32(b,page,Page(page,at,(int)(Word(b,page)&31)));
                int scale=Math.Max(1,literal.Width);
                U32(b,use,(Word(b,use)&0xFFC003FFU)|(uint)((at&4095)/scale)<<10);
                U64(b,at,literal.Pointer?RegionFixture.Counter:literal.Value);if(literal.Width==16)U64(b,at+8,literal.High);
            }
        }
        foreach(var link in Links)Link(b,Address(link.From)+link.Index*4,Address(link.To));
        foreach(var slot in Slots)U64(b,Table+slot.Offset,(ulong)Address(slot.Name));
        LinearFixture.Configure(b);
        RegionFixture.Configure(b);
        HeapFixture.Configure(b);
        DebugFixture.Configure(b);
        ManagerCopyFixture.Configure(b);
        DualFixture.Configure(b);
        BaseFixture.Configure(b);
        JobFixture.Configure(b);
        mutate?.Invoke(b);Bytes=b;Image=new ElfImage(b,"allocator-protocols.so");
        for(int i=0;i<Imports.Length;i++)Image.ImportStubs[(ulong)(0x1F000+i*16)]=Imports[i];
    }
    internal void Export(string path)
    {
        var bodies=Bodies.Select(b=>new{
            b.Name,b.Address,Words=Enumerable.Range(0,b.Template.Shape.Words.Length).Select(i=>Image.U32((ulong)(b.Address+i*4))).ToArray()});
        var data=Bodies.SelectMany(body=>body.Template.Literals.Select((literal,index)=>new{
            Address=LiteralAddress(body,index),Bytes=Convert.ToHexString(Bytes.AsSpan(LiteralAddress(body,index),Math.Max(1,literal.Width)))}));
        File.WriteAllText(path,JsonSerializer.Serialize(new{Bodies=bodies,Data=data.Concat(new[]{new{Address=0x27000,Bytes=Convert.ToHexString(Bytes.AsSpan(0x27000,24))},new{Address=DualFixture.Queue,Bytes=Convert.ToHexString(Bytes.AsSpan(DualFixture.Queue,16))}}),Printf=Address("printf"),Memcpy=Address("memcpy"),StackFail=Address("__stack_chk_fail"),
            Malloc=Address("malloc"),Memset=Address("memset"),Free=Address("free"),ThreadSelf=Address("pthread_self"),Realloc=Address("realloc"),Memmove=Address("memmove"),
            Strlen=Address("strlen"),BaseSingleton=BaseFixture.Singleton,BaseTable=BaseFixture.Table,BaseGetter=BaseFixture.Getter,BaseRegistration=BaseFixture.Registration,
            HeapManager=LiteralAddress(ByName["UnityHeapInitialize"],0)}));
    }
}
