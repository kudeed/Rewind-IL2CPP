using System.Reflection;
using Rewind.Analysis.Arm64;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class ManagerCopyFixture
{
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static|BindingFlags.Instance;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    private static bool IsManager(Scene.Body body)=>typeof(ManagerCopyWords).GetField(body.Name,All)!=null;
    private static readonly (string From,int Index,string To)[] Links=[
        ("UnityManagerCopyFallbackBody",34,"UnityManagerFindOwnerBody"),
        ("UnityManagerCopyFallbackBody",45,"memcpy"),("UnityManagerCopyFallbackBody",51,"UnityManagerReleaseBody"),
        ("UnityManagerFindOwnerBody",55,"UnityScopedAllocatorLock"),("UnityManagerFindOwnerBody",76,"UnityScopedAllocatorUnlock"),
        ("UnityManagerReleaseBody",5,"UnityManagerTryReleaseBody"),("UnityManagerReleaseBody",12,"free"),
        ("UnityManagerTryReleaseBody",29,"UnityManagerFindOwnerBody"),("UnityManagerTryReleaseBody",40,"UnityManagerInactiveReleaseBody"),
        ("UnityManagerTryReleaseBody",80,"UnityManagerReleaseBody"),
        ("UnityManagerInactiveReleaseBody",5,"UnityManagerFindOwnerBody"),("UnityManagerInactiveReleaseBody",18,"free")];
    // These endpoints are deliberately NOT implementations of allocator contracts.
    // This graph query returns their exact identities for the caller's separate proof.
    private static readonly (string From,int Index,int Endpoint)[] Boundaries=[
        ("UnityManagerCopyFallbackBody",19,0),("UnityManagerCopyFallbackBody",25,1),
        ("UnityManagerFindOwnerBody",20,2),("UnityManagerTryReleaseBody",23,3),
        ("UnityManagerTryReleaseBody",47,4),("UnityManagerTryReleaseBody",15,1),
        ("UnityManagerTryReleaseBody",52,1),("UnityManagerTryReleaseBody",65,3),("UnityManagerTryReleaseBody",74,3)];
    private static int Endpoint(int id)=>0x1F400+id*16;
    internal static void Configure(byte[] b)
    {
        foreach(var edge in Links)Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,Scene.Address(edge.To));
        foreach(var edge in Boundaries)Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,Endpoint(edge.Endpoint));
    }
    private static bool Query(Scene scene,out object? contract,ulong? entry=null)
    {
        object?[] args=[scene.Image,entry??(ulong)Scene.Address("UnityManagerCopyFallbackBody"),null];
        bool accepted=(bool)Proof.GetMethod("UnityManagerReallocateFallback",All)!.Invoke(null,args)!;
        contract=args[^1];
        Check(accepted==(contract!=null),"Publish the complete call-boundary record only after every local proof succeeds");
        return accepted;
    }
    internal static bool Authenticated(Scene scene)=>Query(scene,out _);
    private static ulong Property(object contract,string name)=>(ulong)contract.GetType().GetProperty(name,All)!.GetValue(contract)!;
    internal static void Run()
    {
        var scene=new Scene();
        Check(Query(scene,out var contract),"Complete native manager copy, ownership search and release graph");
        foreach(var expected in new (string Name,ulong Address)[]{
            ("AllocateCore",(ulong)Endpoint(0)),("GetAllocator",(ulong)Endpoint(1)),("TlsContains",(ulong)Endpoint(2)),
            ("SelectFallbackLabel",(ulong)Endpoint(3)),("TlsTryRelease",(ulong)Endpoint(4)),
            ("Release",(ulong)Scene.Address("UnityManagerReleaseBody")),("TryRelease",(ulong)Scene.Address("UnityManagerTryReleaseBody")),
            ("FindOwner",(ulong)Scene.Address("UnityManagerFindOwnerBody"))})
            Check(Property(contract!,expected.Name)==expected.Address,"Exact deferred caller obligation: "+expected.Name);
        foreach(var body in Scene.Bodies.Where(IsManager))
            for(int i=0;i<body.Template.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                Check(!Authenticated(new Scene(b=>U32(b,at,0))),$"Every manager instruction required: {body.Name}[{i}]");
            }
        foreach(var edge in Links)
            Check(!Authenticated(new Scene(b=>Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,0x1F300))),
                $"Exact manager graph edge {edge.From}[{edge.Index}] -> {edge.To}");
        foreach(var edge in Boundaries)
        {
            var changed=new Scene(b=>Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,Endpoint(5)));
            bool shared=edge.Endpoint is 1 or 3;
            Check(Query(changed,out var changedContract)!=shared,"Shared boundaries agree; independent identities remain deferred");
            if(!shared)
            {
                string name=edge.Endpoint switch{0=>"AllocateCore",2=>"TlsContains",4=>"TlsTryRelease",_=>throw new InvalidOperationException()};
                Check(Property(changedContract!,name)==(ulong)Endpoint(5),"Changed independent endpoint is explicitly published");
            }
        }
        foreach(int domain in new[]{1,3})
        {
            var changed=new Scene(b=>
            {
                foreach(var edge in Boundaries.Where(e=>e.Endpoint==domain))
                    Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,Endpoint(5));
            });
            Check(Query(changed,out var changedContract),"Consistent relocation of a complete shared boundary is supported");
            Check(Property(changedContract!,domain==1?"GetAllocator":"SelectFallbackLabel")== (ulong)Endpoint(5),
                "Caller must bind the actual relocated shared endpoint");
        }
        foreach(ulong entry in new[]{0UL,0x28000UL,(ulong)Scene.Address("UnityManagerCopyFallbackBody")+4,ulong.MaxValue})
            Check(!Query(scene,out _,entry),"Exact aligned executable unwind entry required");
        foreach(string name in new[]{"UnityScopedAllocatorLock","UnityScopedAllocatorUnlock","UnityAllocatorAtomicCompare",
            "UnityAllocatorAtomicExchange","UnityAllocatorAtomicRelease","UnityAllocatorFutexWait","UnityAllocatorFutexWake","UnityAllocatorThreadId"})
            Check(!Authenticated(new Scene(b=>U32(b,Scene.Address(name),0))),"Complete scoped synchronization dependency: "+name);
        Console.WriteLine($"BURST_MANAGER_COPY_PASS assertions={assertions} templates=5 graph_edges={Links.Length} boundary_edges={Boundaries.Length}");
    }
}
