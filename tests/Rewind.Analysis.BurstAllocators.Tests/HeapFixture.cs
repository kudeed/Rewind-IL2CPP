using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class HeapFixture
{
    private const int Table=0x20E00;
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static|BindingFlags.Instance;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static object? Invoke(string name,params object?[] args)=>Proof.GetMethods(All)
        .Single(m=>m.Name==name && m.GetParameters().Length==args.Length).Invoke(null,args);
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    private static readonly (int Offset,string Name)[] Slots=[(16,"UnityHeapAllocate"),(24,"UnityHeapReallocate"),(32,"UnityHeapFree"),
        (40,"UnityOwnershipTryFreeBody"),(48,"UnityHeapContains"),(56,"UnityHeapSize"),(64,"UnityOwnershipSearchableBody")];
    private static (string From,int Index,string To)[] Edges()
    {
        var result=new List<(string,int,string)>();
        void Add(string from,string to,params int[] indices){foreach(int index in indices)result.Add((from,index,to));}
        Add("UnityHeapAllocate","UnityHeapAcquirePool",168);
        Add("UnityHeapAcquirePool","UnityHeapInitializeRegion",50);
        Add("UnityHeapFree","UnityHeapReleaseEmptyPools",236);
        Add("UnityHeapReleaseEmptyPools","UnityHeapDecommitPool",15,47);
        Add("UnityHeapAllocate","UnityTlsfAlignedAllocate",134,177);
        Add("UnityHeapAllocate","UnityTlsfBlockSize",137);
        Add("UnityHeapReallocate","UnityTlsfBlockSize",205,218);
        Add("UnityHeapFree","UnityTlsfBlockSize",188);Add("UnityHeapSize","UnityTlsfBlockSize",28);
        Add("UnityHeapReallocate","UnityTlsfAlignedReallocate",215);
        Add("UnityHeapReallocate","memcpy",171);
        Add("UnityHeapFree","UnityTlsfFree",201);Add("UnityHeapAllocate","UnityTlsfAddPool",173);
        Add("UnityHeapDecommitPool","UnityTlsfRemovePool",34);
        Add("UnityHeapAllocate","UnityAllocatorAddCounter",161,215);
        Add("UnityHeapFree","UnityAllocatorAddCounter",22,157,198);
        Add("UnityHeapAllocate","__stack_chk_fail",306);Add("UnityHeapReallocate","__stack_chk_fail",271);
        Add("UnityHeapThreadId","pthread_self",0);
        Add("UnityHeapAllocate","UnityHeapThreadId",80,107);
        Add("UnityHeapReallocate","UnityHeapThreadId",92,126);
        Add("UnityHeapFree","UnityHeapThreadId",55,90,117,163);
        Add("UnityHeapAllocate","UnityHeapCas32",91,116);
        Add("UnityHeapReallocate","UnityHeapCas32",103,135);
        Add("UnityHeapFree","UnityHeapCas32",66,101,126,172);
        Add("UnityHeapAllocate","UnityHeapAcquire32",128);
        Add("UnityHeapReallocate","UnityHeapAcquire32",147);
        Add("UnityHeapFree","UnityHeapAcquire32",138,184);
        Add("UnityHeapAllocate","UnityHeapRelease32",148,251,272);
        Add("UnityHeapReallocate","UnityHeapRelease32",184);
        Add("UnityHeapFree","UnityHeapRelease32",215);Add("UnityHeapReleaseLock","UnityHeapRelease32",7);
        Add("UnityHeapAllocate","UnityHeapWait",125);
        Add("UnityHeapReallocate","UnityHeapWait",144);
        Add("UnityHeapFree","UnityHeapWait",135,181);
        Add("UnityHeapAllocate","UnityHeapWake",154,257,279);
        Add("UnityHeapReallocate","UnityHeapWake",190);
        Add("UnityHeapFree","UnityHeapWake",226);Add("UnityHeapReleaseLock","UnityHeapWake",14);
        Add("UnityHeapAllocate","UnityHeapReleaseLock",263);
        Add("UnityHeapWait","syscall",18);Add("UnityHeapWake","syscall",10);
        Add("UnityHeapInitialize","UnityTlsfControlSize",6);Add("UnityHeapInitialize","UnityTlsfControlAlignment",8);
        Add("UnityHeapInitialize","malloc",10);Add("UnityHeapInitialize","UnityAllocatorAddAcquireRelease",16);
        Add("UnityHeapInitialize","UnityTlsfCreate",18);
        return result.ToArray();
    }
    private static readonly (string From,int Index,string To)[] Links=Edges();
    internal static void Configure(byte[] b)
    {
        foreach(var slot in Slots)U64(b,Table+slot.Offset,(ulong)Scene.Address(slot.Name));
        foreach(var link in Links)Scene.Link(b,Scene.Address(link.From)+link.Index*4,Scene.Address(link.To));
    }
    private static bool Heap(Scene scene,int size=32769,int pool=131072,int alignment=16,ulong[]? trackers=null) =>
        (bool)Invoke("UnityDynamicHeapAllocator",scene.Image,(ulong)Table,trackers??[(ulong)RegionFixture.Root,(ulong)RegionFixture.Wrapped],size,pool,alignment)!;
    private static bool Initialize(Scene scene,ulong? manager=null)
    {
        object?[] args=[scene.Image,(ulong)Scene.Address("UnityHeapInitialize"),
            manager??(ulong)Scene.LiteralAddress(Scene.ByName["UnityHeapInitialize"],0),0UL];
        bool result=(bool)Invoke("UnityDynamicHeapInitialization",args)!;
        Check((ulong)args[^1]! == (result?0x1F100UL:0UL),"Lazy initializer identity is published only after a complete initialization proof");
        return result;
    }
    internal static bool Authenticated(Scene scene)=>Heap(scene)&&Initialize(scene);
    internal static void Run()
    {
        var scene=new Scene();
        Check(Heap(scene),"Complete dynamic heap graph with root and forwarding trackers");
        Check(Initialize(scene),"Complete TLSF control construction and actual manager singleton");
        Check((bool)Invoke("UnityDynamicHeapAllocator",scene.Image,(ulong)Table,new[]{(ulong)RegionFixture.Root},32769,131072)!,
            "String-route overload retains the fixed 16-byte alignment contract");
        foreach(var body in Scene.Bodies.Where(b=>b.Name.StartsWith("UnityHeap",StringComparison.Ordinal)))
            for(int i=0;i<body.Template.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;var changed=new Scene(b=>U32(b,at,0));
                Check(!(body.Name=="UnityHeapInitialize"?Initialize(changed):Heap(changed)),$"Every heap instruction required: {body.Name}[{i}]");
            }
        foreach(var link in Links)
        {
            var changed=new Scene(b=>Scene.Link(b,Scene.Address(link.From)+link.Index*4,0x1F100));
            Check(!(link.From=="UnityHeapInitialize"?Initialize(changed):Heap(changed)),
                $"Exact dynamic heap edge {link.From}[{link.Index}] -> {link.To}");
        }
        foreach(var slot in Slots)
            Check(!Heap(new Scene(b=>U64(b,Table+slot.Offset,0x28000))),"Every dynamic heap vtable entry has an exact executable role");
        foreach(var roots in new[]{Array.Empty<ulong>(),new[]{(ulong)RegionFixture.Wrapped},new[]{(ulong)RegionFixture.Root,(ulong)RegionFixture.Root},
            new[]{(ulong)RegionFixture.Root,0x28000UL},Enumerable.Range(0,17).Select(i=>(ulong)(RegionFixture.Root+i*8)).ToArray()})
            Check(!Heap(scene,trackers:roots),"Incomplete, duplicate or invalid tracker domain rejected");
        foreach(int alignment in new[]{8,16})Check(Heap(scene,alignment:alignment),"Actual supported fixed buffer alignment");
        foreach(int alignment in new[]{0,1,4,32,-1,int.MaxValue})Check(!Heap(scene,alignment:alignment),"Unsupported heap request alignment rejected");
        foreach(int size in new[]{0,-1,65536,65537,int.MaxValue})Check(!Heap(scene,size:size),"Request cannot cross the small-pool class bound");
        foreach(int pool in new[]{0,65536,131071,131073,int.MaxValue})Check(!Heap(scene,pool:pool),"Invalid pool domain rejected");
        ulong manager=(ulong)Scene.LiteralAddress(Scene.ByName["UnityHeapInitialize"],0);
        Check(!Initialize(scene,manager+8),"Constructor must reference the exact published manager singleton");
        var shortSlot=new Scene();shortSlot.Image.Sections.Insert(0,new("short-manager",manager,4,SectionFlags.Read|SectionFlags.Write));
        Check(!Initialize(shortSlot),"Complete manager slot must fit one section");
        var codeSlot=new Scene();codeSlot.Image.Sections.Insert(0,new("manager-code",manager,8,SectionFlags.Read|SectionFlags.Write|SectionFlags.Execute));
        Check(!Initialize(codeSlot),"Manager singleton cannot be executable data");
        Check(!Initialize(new Scene(b=>U64(b,0xA0,0x10000))),"Published manager singleton cannot be frozen in RELRO");
        Console.WriteLine($"BURST_DYNAMIC_HEAP_PASS assertions={assertions} templates=17 graph_edges={Links.Length}");
    }
}
