using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class DualFixture
{
    internal const int Table=0x26000, Bucket=0x26100, Queue=0x27200, Flag=0x2D100, Thread=0x2D108;
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static|BindingFlags.Instance;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    private static object? Invoke(string name,params object?[] args)=>Proof.GetMethod(name,All)!.Invoke(null,args);
    private static bool IsDual(Scene.Body b)=>typeof(DualWords).GetField(b.Name,All)!=null;
    private static readonly string[] Operations=["Allocate","Reallocate","Free","TryFree","Contains","Size"];
    private static (string From,int Index,string To)[] Edges()
    {
        var result=new List<(string,int,string)>();
        void Add(string from,string to,params int[] indices){foreach(int i in indices)result.Add((from,i,to));}
        Add("UnityDualAllocate","UnityBucketAllocate",15);Add("UnityDualAllocate","UnityHeapAllocate",37);
        Add("UnityDualReallocate","UnityBucketReallocate",28);Add("UnityDualReallocate","UnityHeapContains",75);
        Add("UnityDualReallocate","UnityHeapReallocate",85);Add("UnityDualReallocate","UnityHeapSize",90);
        Add("UnityDualReallocate","UnityHeapAllocate",95);Add("UnityDualReallocate","memcpy",42,100);
        Add("UnityDualSize","UnityHeapSize",15);
        Add("UnityDualReallocate","UnityBucketAtomicAdd64",48);Add("UnityDualTryFree","UnityBucketAtomicAdd64",18);
        Add("UnityDualReallocate","UnityBucketAtomicExchange64",61);Add("UnityDualTryFree","UnityBucketAtomicExchange64",31);
        Add("UnityDualAllocate","UnityAllocatorThreadChoice",21);Add("UnityDualReallocate","UnityAllocatorThreadChoice",67);
        Add("UnityDualTryFree","UnityAllocatorThreadChoice",43);
        Add("UnityAllocatorThreadChoice","UnityAllocatorThreadIdentity",3);Add("UnityAllocatorThreadIdentity","pthread_self",0);
        Add("UnityDualTryFree","UnityDualDeferFree",66);Add("UnityDualAllocate","UnityDualDrain",30);
        Add("UnityDualDeferFree","UnityScopedAllocatorLock",6);Add("UnityDualDrain","UnityScopedAllocatorLock",5);
        Add("UnityDualDeferFree","UnityScopedAllocatorUnlock",27);Add("UnityDualDrain","UnityScopedAllocatorUnlock",9);
        Add("UnityDualDeferFree","UnityRawReallocEntry",19);Add("UnityDualDrain","UnityDualDrainCore",7);
        Add("UnityBucketAllocate","UnityBucketExpand",45);Add("UnityBucketAllocate","UnityBucketPop",24);
        Add("UnityBucketExpand","UnityBucketCommit",26);Add("UnityBucketConstructor","UnityBucketCommit",95);
        Add("UnityBucketAllocate","UnityBucketYield",30);Add("UnityBucketYield","sched_yield",0);
        Add("UnityBucketReallocate","memcpy",21);
        Add("UnityBucketAllocate","UnityScopedAllocatorLock",39);Add("UnityBucketExpand","UnityScopedAllocatorLock",21);
        Add("UnityBucketAllocate","UnityScopedAllocatorUnlock",48,71);Add("UnityBucketExpand","UnityScopedAllocatorUnlock",69);
        Add("UnityBucketAllocate","UnityBucketAtomicAdd64",57);Add("UnityBucketReallocate","UnityBucketAtomicAdd64",26);
        Add("UnityBucketFree","UnityBucketAtomicAdd64",9);Add("UnityBucketTryFree","UnityBucketAtomicAdd64",18);
        Add("UnityBucketAllocate","UnityBucketAtomicAdd32",63,69);Add("UnityBucketExpand","UnityBucketAtomicAdd32",10,37);
        Add("UnityBucketCommit","UnityBucketAtomicAdd32",23);
        Add("UnityBucketExpand","UnityBucketAtomicExchange64",56);Add("UnityBucketReallocate","UnityBucketAtomicExchange64",39);
        Add("UnityBucketFree","UnityBucketAtomicExchange64",22);Add("UnityBucketTryFree","UnityBucketAtomicExchange64",31);
        Add("UnityBucketCommit","UnityBucketAtomicExchange32",19);
        Add("UnityBucketPop","UnityBucketAtomicCompare64",15,21);Add("UnityBucketPop","UnityBucketAtomicCompareRelease64",27);
        return result.ToArray();
    }
    private static readonly (string From,int Index,string To)[] Links=Edges();
    internal static void Configure(byte[] b)
    {
        foreach(int table in new[]{Table,Bucket})
        {
            string prefix=table==Table?"UnityDual":"UnityBucket";
            U64(b,table,(ulong)Scene.Address(prefix+"Size"));U64(b,table+8,(ulong)Scene.Address(prefix+"Size"));
            for(int i=0;i<Operations.Length;i++)U64(b,table+16+i*8,(ulong)Scene.Address(prefix+Operations[i]));
            U64(b,table+64,(ulong)Scene.Address("UnityAllocatorCanFindOwner"));
        }
        foreach(var body in Scene.Bodies.Where(IsDual))
            for(int i=0;i<body.Template.Shape.Pages.Length;i++)
                DebugFixture.Relocate(b,body.Name,body.Template.Shape.Pages[i],body.Template.Shape.Offsets[i],Flag,1);
        DebugFixture.Relocate(b,"UnityDualConstructor",11,12,Table,1);
        DebugFixture.Relocate(b,"UnityDualConstructor",17,18,RegionFixture.Wrapped,1);
        DebugFixture.Relocate(b,"UnityBucketConstructor",15,16,Bucket,1);
        DebugFixture.Relocate(b,"UnityBucketConstructor",31,32,Queue,16);
        DebugFixture.Relocate(b,"UnityAllocatorThreadChoice",1,2,Thread,8);
        U64(b,Queue,2);U64(b,Queue+8,0);
        foreach(var edge in Links)Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,Scene.Address(edge.To));
    }
    internal static bool Authenticated(Scene scene,int size=32769,int alignment=16,int pool=131072)=>(bool)Invoke("UnityDualAllocator",
        scene.Image,(ulong)Table,(ulong)Scene.Address("UnityDualConstructor"),0x20E00UL,(ulong)Bucket,
        (ulong)Scene.Address("UnityBucketConstructor"),(ulong)RegionFixture.Root,size,alignment,pool)!;
    internal static void Run()
    {
        var scene=new Scene();
        Check(Authenticated(scene),"Complete dual/bucket operation graph with both dynamic heap children and exact tracker backend");
        foreach(var body in Scene.Bodies.Where(IsDual))
            for(int i=0;i<body.Template.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                Check(!Authenticated(new Scene(b=>U32(b,at,0))),$"Every dual/bucket instruction required: {body.Name}[{i}]");
            }
        foreach(var edge in Links)
            Check(!Authenticated(new Scene(b=>Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,0x1F300))),
                $"Exact dual/bucket edge {edge.From}[{edge.Index}] -> {edge.To}");
        Check(!Authenticated(new Scene(b=>Scene.Link(b,Scene.Address("UnityBucketConstructor")+10*4,Scene.Address("malloc")))),
            "Dual and bucket constructors must share the caller-bound base constructor");
        foreach(int table in new[]{Table,Bucket})
            for(int offset=0;offset<=64;offset+=8)
                Check(!Authenticated(new Scene(b=>U64(b,table+offset,0x28000))),"Every vtable role remains executable and authenticated");
        foreach(var constructor in new[]{("UnityDualConstructor",11,12,Table), ("UnityBucketConstructor",15,16,Bucket)})
            Check(!Authenticated(new Scene(b=>DebugFixture.Relocate(b,constructor.Item1,constructor.Item2,constructor.Item3,constructor.Item4+8,1))),
                "Constructor must install the exact supplied vtable");
        Check(!Authenticated(new Scene(b=>DebugFixture.Relocate(b,"UnityDualConstructor",17,18,Table,1))),"Embedded tracker must implement the root forwarding contract");
        foreach(int offset in new[]{0,8})Check(!Authenticated(new Scene(b=>U64(b,Queue+offset,3))),"Exact initial queue pair (2,0) required");
        var shortQueue=new Scene();shortQueue.Image.Sections.Insert(0,new("short-queue",Queue,8,SectionFlags.Read));
        Check(!Authenticated(shortQueue),"Full queue seed must fit one section");
        var codeQueue=new Scene();codeQueue.Image.Sections.Insert(0,new("code-queue",Queue,16,SectionFlags.Read|SectionFlags.Execute));
        Check(!Authenticated(codeQueue),"Queue seed must be non-executable data");
        Check(!Authenticated(new Scene(b=>
        {
            DebugFixture.Relocate(b,"UnityBucketConstructor",31,32,0x2D200,16);U64(b,0x2D200,2);U64(b,0x2D208,0);
        })),"Mutable initial queue seed rejected");
        Check(Authenticated(new Scene(b=>U64(b,Thread,ulong.MaxValue))),"Thread identity remains a runtime observation, not an assumed constant");
        foreach(int target in new[]{0x1000,0x80000})
            Check(!Authenticated(new Scene(b=>DebugFixture.Relocate(b,"UnityAllocatorThreadChoice",1,2,target,8))),"Thread identity must be fully mapped non-executable storage");
        var shortThread=new Scene();shortThread.Image.Sections.Insert(0,new("short-thread",Thread,4,SectionFlags.Read|SectionFlags.Write));
        Check(!Authenticated(shortThread),"Complete thread identifier must fit one section");
        foreach(var body in Scene.Bodies.Where(b=>b.Name.StartsWith("UnityBucketAtomic",StringComparison.Ordinal)))
            foreach(int target in new[]{0x1000,0x27000,0x80000})
                Check(!Authenticated(new Scene(b=>DebugFixture.Relocate(b,body.Name,1,2,target,1))),"Bucket atomic feature byte must remain valid data");
        Check(Authenticated(new Scene(b=>b[Flag]=255)),"Native atomic CPU feature choice remains dynamic");
        foreach(int alignment in new[]{8,16})Check(Authenticated(scene,alignment:alignment),"Both fixed buffer alignment domains accepted");
        foreach(int alignment in new[]{0,1,4,32,-1,int.MaxValue})Check(!Authenticated(scene,alignment:alignment),"Unsupported buffer alignment rejected");
        foreach(int size in new[]{0,-1,65536,65537,int.MaxValue})Check(!Authenticated(scene,size:size),"Request must satisfy both buffer and small-pool bounds");
        foreach(int pool in new[]{0,65536,131071,131073,int.MaxValue})Check(!Authenticated(scene,pool:pool),"Invalid child pool geometry rejected");
        Console.WriteLine($"BURST_DUAL_BUCKET_PASS assertions={assertions} templates=29 graph_edges={Links.Length}");
    }
}
