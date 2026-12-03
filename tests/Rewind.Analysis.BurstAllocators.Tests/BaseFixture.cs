using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class BaseFixture
{
    internal const int Singleton=0x2DC60, Table=0x26880, Getter=0x1F700, Registration=0x1F710;
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static;
    private static readonly MethodInfo Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!
        .GetMethod("UnityAllocatorBaseConstructor",All)!;
    private static int assertions;
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    internal static void Configure(byte[] bytes)
    {
        // This upstream pattern permits page relocation but keeps both ADD immediates exact.
        DebugFixture.Relocate(bytes,"UnityJobBaseConstructor",3,4,Table,1);
        DebugFixture.Relocate(bytes,"UnityJobBaseConstructor",18,19,Singleton,1);
        int entry=Scene.Address("UnityJobBaseConstructor");
        Scene.Link(bytes,entry+9*4,Scene.Address("strlen"));
        Scene.Link(bytes,entry+17*4,Scene.Address("memcpy"));
        Scene.Link(bytes,entry+23*4,Registration);Scene.Link(bytes,entry+28*4,Getter);
    }
    private static bool Query(Scene scene,out ulong slot,out ulong getter,out ulong registration)
    {
        object?[] args=[scene.Image,(ulong)Scene.Address("UnityJobBaseConstructor"),0UL,0UL,0UL];
        bool result=(bool)Proof.Invoke(null,args)!;
        slot=(ulong)args[2]!;getter=(ulong)args[3]!;registration=(ulong)args[4]!;
        if(!result)Check(slot==0&&getter==0&&registration==0,"Failed constructor proof publishes no partial identities");
        return result;
    }
    internal static bool Authenticated(Scene scene)=>Query(scene,out _,out _,out _);
    internal static void Run()
    {
        var scene=new Scene();
        Check(Query(scene,out ulong slot,out ulong getter,out ulong registration)&&slot==Singleton&&getter==Getter&&registration==Registration,
            "Constructor exposes the exact singleton, lazy initializer and owner registration obligations");
        var body=Scene.ByName["UnityJobBaseConstructor"];
        for(int i=0;i<body.Template.Shape.Words.Length;i++)
        {
            int at=body.Address+i*4;
            Check(!Authenticated(new Scene(b=>U32(b,at,0))),$"Complete base constructor instruction {i}");
        }
        foreach(int index in new[]{9,17})
            Check(!Authenticated(new Scene(b=>Scene.Link(b,body.Address+index*4,0x1F300))),"Exact strlen/memcpy import required");
        foreach(int index in new[]{23,28})
        {
            foreach(int address in new[]{0x28000,0x80000})
                Check(!Authenticated(new Scene(b=>Scene.Link(b,body.Address+index*4,address))),"Returned caller obligation must be executable");
            var changed=new Scene(b=>Scene.Link(b,body.Address+index*4,Getter+32));
            Check(Query(changed,out _,out getter,out registration)&&(index==23?registration:getter)==Getter+32,
                "Different executable caller identity is returned, never silently equated with the old target");
        }
        Check(!Authenticated(new Scene(b=>DebugFixture.Relocate(b,"UnityJobBaseConstructor",18,19,Singleton+1,1))),
            "The exact aligned ADD operand cannot be changed");
        foreach(int address in new[]{0x1C60,0x27C60,0x80C60})
        {
            var invalid=new Scene(b=>DebugFixture.Relocate(b,"UnityJobBaseConstructor",18,19,address,1));
            Type type=Proof.DeclaringType!;
            Check(type.GetMethod("Body",All)!.Invoke(null,[invalid.Image,(ulong)body.Address,
                type.GetField("UnityJobBaseConstructor",All)!.GetValue(null)])!=null,
                "Invalid singleton storage still matches the complete native instruction body");
            Check(!Authenticated(invalid),"Singleton requires mapped, mutable, non-executable storage");
        }
        var shortSlot=new Scene();shortSlot.Image.Sections.Insert(0,new("short-singleton",Singleton,7,SectionFlags.Read|SectionFlags.Write));
        Check(!Authenticated(shortSlot),"Singleton width cannot cross a section boundary");
        var code=new Scene();code.Image.Sections.Insert(0,new("code-singleton",Singleton,8,SectionFlags.Read|SectionFlags.Write|SectionFlags.Execute));
        Check(!Authenticated(code),"Writable executable singleton rejected");
        // The RELRO end lies inside an otherwise writable eight-byte singleton cell.
        Check(!Authenticated(new Scene(b=>{U64(b,0x88,Singleton+4);U64(b,0xA0,4);})),"Partial RELRO overlap rejects the singleton");
        Check(Authenticated(new Scene(b=>U64(b,Singleton,ulong.MaxValue))),"Singleton value is a runtime observation, not an invented null assumption");
        Console.WriteLine($"BURST_ALLOCATOR_BASE_PASS assertions={assertions} templates=1");
    }
}
