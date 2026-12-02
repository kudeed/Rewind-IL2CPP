using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class RegionFixture
{
    internal const ulong Counter=0x2F000;
    internal const int Root=0x20C00, Wrapped=0x20D00;
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static|BindingFlags.Instance;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static object? Invoke(string name,params object?[] args)=>Proof.GetMethod(name,All)!.Invoke(null,args);
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    private static readonly string[] Operations=["Reserve","Release","Commit","Decommit","Lookup","Owner"];
    private static readonly (string From,int Index,string To)[] Links=[
        ("UnityTrackerReserve",10,"UnityLinearLock"),("UnityTrackerReserve",39,"UnityLinearUnlock"),
        ("UnityTrackerReserve",26,"UnityPageReserveCore"),("UnityTrackerReserve",32,"UnityAllocatorAddAcquireRelease"),("UnityTrackerReserve",37,"UnityTrackerSetRange"),
        ("UnityTrackerRelease",10,"UnityLinearLock"),("UnityTrackerRelease",35,"UnityLinearUnlock"),
        ("UnityTrackerRelease",29,"UnityPageRelease"),("UnityTrackerRelease",33,"UnityAllocatorAddAcquireRelease"),("UnityTrackerRelease",24,"UnityTrackerSetRange"),
        ("UnityTrackerDecommit",9,"UnityLinearLock"),("UnityTrackerDecommit",28,"UnityLinearUnlock"),
        ("UnityTrackerDecommit",22,"UnityPageProtectEntry"),("UnityTrackerDecommit",26,"UnityAllocatorAddAcquireRelease"),
        ("UnityTrackerSetRange",15,"UnityTrackerSetEntry"),
        ("UnityTrackerSetEntry",17,"malloc"),("UnityTrackerSetEntry",27,"memset"),("UnityTrackerSetEntry",35,"free"),
        ("UnityTrackerSetEntry",23,"UnityAllocatorAddAcquireRelease"),("UnityTrackerSetEntry",39,"UnityAllocatorAddAcquireRelease"),
        ("UnityTrackerSetEntry",31,"UnityAllocatorCas64")];
    internal static void Configure(byte[] b)
    {
        for(int i=0;i<Operations.Length;i++)
        {
            U64(b,Root+i*8,(ulong)Scene.Address(Operations[i]=="Commit"?"UnityLinearCommit":"UnityTracker"+Operations[i]));
            U64(b,Wrapped+i*8,(ulong)Scene.Address("UnityTrackerWrapped"+Operations[i]));
        }
        foreach(var link in Links)Scene.Link(b,Scene.Address(link.From)+link.Index*4,Scene.Address(link.To));
    }
    private static bool Tracker(Scene scene,ulong table=Root,ulong[]? roots=null) =>
        (bool)Invoke("UnityRegionTracker",scene.Image,table,roots??[(ulong)Root])!;
    internal static bool Authenticated(Scene scene)=>Tracker(scene)&&Tracker(scene,Wrapped);
    internal static void Run()
    {
        var scene=new Scene();
        Check(Tracker(scene),"Complete root tracker graph including registration and page state transitions");
        Check(Tracker(scene,Wrapped),"Complete forwarding tracker with independently bound root domain");
        Check(!Tracker(scene,Root,[]),"Empty root universe rejected");
        Check(!Tracker(scene,Root,[(ulong)Root,(ulong)Root]),"Duplicate root universe rejected");
        Check(!Tracker(scene,Root,Enumerable.Range(0,17).Select(i=>(ulong)(Root+i*8)).ToArray()),"Excessive root universe rejected");
        Check(!Tracker(scene,Root,[(ulong)Root,(ulong)Wrapped]),"Forwarding tracker cannot masquerade as a root");
        foreach(ulong table in new[]{0UL,(ulong)Root+1,0x28000UL,ulong.MaxValue-7})
            Check(!Tracker(scene,table),"Invalid tracker table rejected");
        foreach(var body in Scene.Bodies.Where(b=>b.Name.StartsWith("UnityTracker",StringComparison.Ordinal)||b.Name is "UnityAllocatorCas64" or "UnityAllocatorAddAcquireRelease"))
            for(int i=0;i<body.Template.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                var changed=new Scene(b=>U32(b,at,0));
                Check(!Tracker(changed,Wrapped),$"Every tracker instruction required: {body.Name}[{i}]");
            }
        foreach(var link in Links)
            Check(!Tracker(new Scene(b=>Scene.Link(b,Scene.Address(link.From)+link.Index*4,0x1F300))),
                $"Exact tracker edge {link.From}[{link.Index}] -> {link.To}");
        foreach(int table in new[]{Root,Wrapped})
            for(int offset=0;offset<48;offset+=8)
                Check(!Tracker(new Scene(b=>U64(b,table+offset,0x28000)),(ulong)table),"Every virtual entry must resolve to the exact native implementation");
        var entry=Scene.ByName["UnityTrackerSetEntry"];
        int first=Scene.LiteralAddress(entry,0),second=Scene.LiteralAddress(entry,1);
        Check(!Tracker(new Scene(b=>U64(b,second,Counter+8))),"Registration and losing-publication release use the same accounting counter");
        foreach(ulong pointer in new[]{0UL,Counter+1,0x1000UL,0x40000UL,ulong.MaxValue})
            Check(!Tracker(new Scene(b=>{U64(b,first,pointer);U64(b,second,pointer);})),"Invalid shared accounting target rejected");
        Check(!Tracker(new Scene(b=>U64(b,0xA0,0))),"Tracker tables and counter pointers require RELRO");
        var shortCounter=new Scene();shortCounter.Image.Sections.Insert(0,new("short-counter",Counter,4,SectionFlags.Read|SectionFlags.Write));
        Check(!Tracker(shortCounter),"Full atomic counter must fit its writable section");
        var immutableCounter=new Scene(b=>U64(b,0xA0,0x10000));
        Check(!Tracker(immutableCounter),"A counter protected by RELRO cannot receive native atomic writes");
        foreach(string import in new[]{"malloc","memset","free"})
        {
            var missing=new Scene();missing.Image.ImportStubs.Remove((ulong)Scene.Address(import));
            Check(!Tracker(missing),$"Registration requires actual {import} import identity");
        }
        Console.WriteLine($"BURST_REGIONS_PASS assertions={assertions} templates=15 graph_edges={Links.Length}");
    }
}
