using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class DebugFixture
{
    internal const int Table=0x20F00, Counter=0x2F100, Flag=0x2D000;
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static|BindingFlags.Instance;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static object? Invoke(string name,params object?[] args)=>Proof.GetMethod(name,All)!.Invoke(null,args);
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    internal static bool IsDebug(Scene.Body body)=>typeof(DebugWords).GetField(body.Name,All)!=null;
    private static readonly (int Offset,string Name)[] Slots=[(16,"UnityDebugAllocate"),(24,"UnityDebugReallocate"),(32,"UnityDebugFree"),
        (40,"UnityAllocatorGenericTryFree"),(48,"UnityDebugContains"),(56,"UnityDebugSize"),(64,"UnityAllocatorCanFindOwner")];
    private static (string From,int Index,string To)[] Edges()
    {
        var result=new List<(string,int,string)>();
        void Add(string from,string to,params int[] indices){foreach(int index in indices)result.Add((from,index,to));}
        Add("UnityDebugAllocate","UnityRawMallocEntry",7);Add("UnityDebugAllocate","UnityDebugHeader",13);
        Add("UnityDebugAllocate","UnityDebugTrackAdd",17);Add("UnityDebugReallocate","UnityDebugTrackRemove",29);
        Add("UnityDebugReallocate","UnityRawReallocEntry",41);Add("UnityDebugReallocate","memmove",57);
        Add("UnityDebugReallocate","UnityDebugHeader",62);Add("UnityDebugReallocate","UnityDebugTrackAdd",66);
        Add("UnityDebugFree","UnityDebugTrackRemove",14);Add("UnityDebugFree","UnityRawFreeEntry",21);
        Add("UnityDebugHeader","memset",24);Add("UnityDebugContains","UnityDebugRadixContains",9);
        foreach(string name in new[]{"UnityDebugTrackAdd","UnityDebugTrackRemove","UnityDebugContains"})
        {
            Add(name,"UnityScopedAllocatorLock",6);
            Add(name,"UnityScopedAllocatorUnlock",name=="UnityDebugContains"?12:17);
        }
        Add("UnityDebugTrackAdd","UnityDebugRadixAdd",15);Add("UnityDebugTrackRemove","UnityDebugRadixRemove",15);
        Add("UnityRawMallocEntry","UnityRawMalloc",1);Add("UnityRawReallocEntry","UnityRawRealloc",0);
        Add("UnityRawFreeEntry","UnityRawFree",0);Add("UnityDebugRadixAdd","UnityRawMalloc",38);
        Add("UnityDebugRadixAdd","memcpy",42);Add("UnityDebugRadixAdd","UnityRawRealloc",53);
        Add("UnityDebugRadixAdd","memset",58);Add("UnityDebugRadixAdd","UnityRawCalloc",72,82,95,113);
        Add("UnityDebugRadixRemove","UnityRawFree",70,84,96,105);
        Add("UnityRawMalloc","malloc",3);Add("UnityRawMalloc","UnityAllocatorAtomicStats",9);
        Add("UnityRawRealloc","realloc",4);Add("UnityRawRealloc","UnityAllocatorAtomicStats",11,14);
        Add("UnityRawFree","free",3);Add("UnityRawFree","UnityAllocatorAtomicStats",7);
        Add("UnityRawCalloc","malloc",48);Add("UnityRawCalloc","UnityAllocatorAtomicStats",54);
        Add("UnityRawCalloc","memset",58);Add("UnityRawCalloc","__stack_chk_fail",68);
        Add("UnityScopedAllocatorLock","UnityAllocatorThreadId",4,31);
        Add("UnityAllocatorThreadId","pthread_self",0);
        Add("UnityScopedAllocatorLock","UnityAllocatorAtomicCompare",15,40);
        Add("UnityScopedAllocatorLock","UnityAllocatorAtomicExchange",52);
        Add("UnityScopedAllocatorLock","UnityAllocatorFutexWait",49);
        Add("UnityScopedAllocatorUnlock","UnityAllocatorAtomicRelease",7);
        Add("UnityScopedAllocatorUnlock","UnityAllocatorFutexWake",14);
        Add("UnityAllocatorFutexWait","syscall",18);Add("UnityAllocatorFutexWake","syscall",10);
        return result.ToArray();
    }
    private static readonly (string From,int Index,string To)[] Links=Edges();
    internal static void Relocate(byte[] b,string name,int page,int use,int target,int scale)
    {
        int pc=Scene.Address(name)+page*4, at=Scene.Address(name)+use*4;
        U32(b,pc,Page(pc,target,(int)(Scene.Word(b,pc)&31)));
        U32(b,at,(Scene.Word(b,at)&0xFFC003FFU)|(uint)((target&4095)/scale)<<10);
    }
    internal static void Configure(byte[] b)
    {
        foreach(var slot in Slots)U64(b,Table+slot.Offset,(ulong)Scene.Address(slot.Name));
        foreach(var link in Links)Scene.Link(b,Scene.Address(link.From)+link.Index*4,Scene.Address(link.To));
        foreach(var body in Scene.Bodies.Where(IsDebug))
        {
            var shape=body.Template.Shape;
            for(int i=0;i<shape.Pages.Length;i++)
                Relocate(b,body.Name,shape.Pages[i],shape.Offsets[i],0x27000,1);
            if(body.Name.StartsWith("UnityAllocatorAtomic",StringComparison.Ordinal))
                Relocate(b,body.Name,1,2,Flag,1);
        }
        Relocate(b,"UnityRawMalloc",6,8,0x27000,8);
        Relocate(b,"UnityRawFree",4,6,0x27008,8);
        Relocate(b,"UnityRawCalloc",51,53,0x27010,8);
        Relocate(b,"UnityRawRealloc",8,9,Counter,1);
        U64(b,0x27000,Counter);U64(b,0x27008,Counter);U64(b,0x27010,Counter);
    }
    internal static bool Authenticated(Scene s,int size=65536,int alignment=16)=>
        (bool)Invoke("UnityDebugAllocator",s.Image,(ulong)Table,size,alignment)!;
    internal static void Run()
    {
        var scene=new Scene();
        Check(Authenticated(scene),"Complete debug allocator, radix ownership and scoped synchronization graph");
        foreach(var body in Scene.Bodies.Where(IsDebug))
            for(int i=0;i<body.Template.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                Check(!Authenticated(new Scene(b=>U32(b,at,0))),$"Every debug instruction required: {body.Name}[{i}]");
            }
        foreach(var link in Links)
            Check(!Authenticated(new Scene(b=>Scene.Link(b,Scene.Address(link.From)+link.Index*4,0x1F300))),
                $"Exact debug graph edge {link.From}[{link.Index}] -> {link.To}");
        foreach(var slot in Slots)
            foreach(ulong target in new[]{0x28000UL,(ulong)Scene.Address(slot.Name)+1,(ulong)Scene.Address("UnityLinearSize")})
                Check(!Authenticated(new Scene(b=>U64(b,Table+slot.Offset,target))),"Exact executable vtable role required");
        foreach(int size in new[]{1,8,32769,65536})
            foreach(int alignment in new[]{8,16})Check(Authenticated(scene,size,alignment),"Supported fixed debug buffer contract");
        foreach(int size in new[]{int.MinValue,-1,0,65537,int.MaxValue})Check(!Authenticated(scene,size),"Out-of-domain size rejected");
        foreach(int alignment in new[]{-1,0,1,4,32,int.MaxValue})Check(!Authenticated(scene,alignment:alignment),"Unsupported alignment rejected");
        foreach(int got in new[]{0x27000,0x27008,0x27010})
            Check(!Authenticated(new Scene(b=>U64(b,got,Counter+8))),"All accounting paths must bind the same counter");
        foreach(int target in new[]{0x27000,0x40000,0x80000,Counter+1})
        {
            var bad=new Scene(b=>
            {
                foreach(int got in new[]{0x27000,0x27008,0x27010})U64(b,got,(ulong)target);
                Relocate(b,"UnityRawRealloc",8,9,target,1);
            });
            Check(!Authenticated(bad),"Accounting requires aligned, mapped writable non-code storage outside RELRO");
        }
        var shortCounter=new Scene();shortCounter.Image.Sections.Insert(0,new("short-counter",Counter,4,SectionFlags.Read|SectionFlags.Write));
        Check(!Authenticated(shortCounter),"Complete accounting counter must fit one section");
        Check(!Authenticated(new Scene(b=>U64(b,0xA0,0x10000))),"Accounting counter cannot be frozen in RELRO");
        // Protect only the last byte of the counter: checking the first byte alone is insufficient.
        Check(!(bool)Invoke("UnityAllocatorStaticCounter",new Scene(b=>
        {
            U64(b,0x88,Counter+7);U64(b,0xA0,1);
        }).Image,(ulong)Counter)!,"RELRO cannot overlap the counter's final byte");
        foreach(var body in Scene.Bodies.Where(b=>IsDebug(b)&&b.Name.StartsWith("UnityAllocatorAtomic",StringComparison.Ordinal)))
        {
            Check(Authenticated(new Scene(b=>b[Flag]=255)),"LSE selection value remains a runtime choice");
            foreach(int target in new[]{0x1000,0x27000,0x80000})
                Check(!Authenticated(new Scene(b=>Relocate(b,body.Name,1,2,target,1))),"Atomic feature byte must be mapped writable non-executable data");
        }
        Console.WriteLine($"BURST_DEBUG_ALLOCATORS_PASS assertions={assertions} templates={Scene.Bodies.Count(IsDebug)} graph_edges={Links.Length}");
    }
}
