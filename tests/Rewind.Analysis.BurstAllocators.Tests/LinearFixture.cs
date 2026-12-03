using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class LinearFixture
{
    // The native constructor's ADD and the TLS loads retain their literal offsets.
    internal const int Table=0x20A10, Backend=0x20B00, Key=0x28BC8;
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static|BindingFlags.Instance;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static object? Invoke(string name,params object?[] args)=>Proof.GetMethod(name,All)!.Invoke(null,args);
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    private static readonly (int Offset,string Name)[] Slots=[(0,"UnityLinearSize"),(8,"UnityLinearSize"),
        (16,"UnityLinearAllocate"),(24,"UnityLinearReallocate"),(32,"UnityLinearFree"),(40,"UnityLinearTryFree"),(56,"UnityLinearSize")];
    private static readonly (string From,int Index,string To)[] Links=[
        ("UnityTlsAllocate",8,"pthread_getspecific"),("UnityTlsAllocate",14,"UnityLinearAllocate"),
        ("UnityTlsReallocate",9,"pthread_getspecific"),("UnityTlsReallocate",16,"UnityLinearReallocate"),
        ("UnityCreateLinearAllocator",29,"UnityLinearConstructor"),("UnityCreateLinearAllocator",33,"pthread_setspecific"),
        ("UnityLinearReallocate",58,"memcpy"),("UnityLinearFree",45,"__stack_chk_fail"),
        ("UnityLinearCommit",9,"UnityLinearLock"),("UnityLinearCommit",23,"UnityPageProtectCore"),
        ("UnityLinearCommit",30,"UnityLinearAtomicAdd64"),("UnityLinearCommit",33,"UnityLinearUnlock"),
        ("UnityLinearLock",12,"UnityLinearAtomicCas64"),("UnityLinearLock",22,"UnityLinearAtomicCas64"),
        ("UnityLinearLock",34,"UnityLinearWait"),("UnityLinearUnlock",9,"UnityLinearAtomicCas64"),("UnityLinearUnlock",26,"UnityLinearSignal"),
        ("UnityLinearWait",7,"UnityLinearAtomicWait32"),("UnityLinearWait",20,"UnityLinearAtomicWaitCas32"),("UnityLinearWait",29,"UnityLinearFutexWait"),
        ("UnityLinearSignal",6,"UnityLinearAtomicSignal32"),("UnityLinearSignal",17,"UnityLinearAtomicSignalCas32"),
        ("UnityLinearSignal",33,"UnityLinearAtomicRelease32"),("UnityLinearSignal",39,"UnityLinearFutexSignal"),
        ("UnityLinearFutexWait",18,"syscall"),("UnityLinearFutexSignal",10,"syscall")];
    internal static void Configure(byte[] b)
    {
        foreach(var body in Scene.Bodies.Where(b=>typeof(LinearWords).GetField(b.Name,All)!=null))
            foreach(int page in body.Template.Shape.Pages)
            {
                int pc=body.Address+page*4;
                int target=body.Name=="UnityLinearConstructor"?Table:0x28000;
                U32(b,pc,Page(pc,target,(int)(Scene.Word(b,pc)&31)));
            }
        foreach(var slot in Slots)U64(b,Table+slot.Offset,(ulong)Scene.Address(slot.Name));
        U64(b,Backend+16,(ulong)Scene.Address("UnityLinearCommit"));
        foreach(var link in Links)Scene.Link(b,Scene.Address(link.From)+link.Index*4,Scene.Address(link.To));
    }
    private static bool Pair(Scene s,int size=32769,int alignment=16)
    {
        object?[] args=[s.Image,(ulong)Scene.Address("UnityTlsAllocate"),(ulong)Scene.Address("UnityTlsReallocate"),
            (ulong)Scene.Address("UnityCreateLinearAllocator"),(ulong)Backend,size,alignment,0UL];
        bool result=(bool)Invoke("UnityLinearAllocatorPair",args)!;
        Check((ulong)args[^1]! == (result?Key:0UL),"TLS key is published only after the complete protocol succeeds");
        return result;
    }
    private static void ImportThunks()
    {
        string[] names=["UnityLinearSize","UnityTlsfBlockSize","UnityGuardSize"];
        for(int count=0;count<=3;count++)
        {
            var scene=new Scene(b=>
            {
                for(int i=0;i<count;i++)
                {
                    var body=Scene.ByName[names[i]];
                    int target=i+1<count?Scene.Address(names[i+1]):Scene.Address("syscall");
                    U32(b,body.Address,0x14000000U|(Call(body.Address,target)&0x03FFFFFFU));
                    U32(b,Scene.FdeStart+Array.IndexOf(Scene.Bodies,body)*32+12,4);
                }
            });
            ulong entry=(ulong)Scene.Address(count==0?"syscall":names[0]);
            Check((bool)Invoke("UnityImportedFunction",scene.Image,entry,"syscall")! == (count<3),
                "Only the bounded chain of complete import forwarding bodies is accepted");
            Check(!(bool)Invoke("UnityImportedFunction",scene.Image,entry,"malloc")!,"Exact import name required");
        }
        var invalid=new Scene();
        invalid.Image.ImportStubs[0x28000]="syscall";
        invalid.Image.ImportStubs[0x1F001]="syscall";
        Check(!(bool)Invoke("UnityImportedFunction",invalid.Image,0x28000UL,"syscall")!,"Import metadata cannot make data executable");
        Check(!(bool)Invoke("UnityImportedFunction",invalid.Image,0x1F001UL,"syscall")!,"Import metadata cannot make an unaligned entry valid");
    }
    internal static bool Authenticated(Scene scene) => Pair(scene);
    internal static void Run()
    {
        var scene=new Scene();
        ImportThunks();
        Check(Pair(scene),"Complete TLS linear allocator and synchronized page extension");
        foreach(var body in Scene.Bodies.Where(b=>typeof(LinearWords).GetField(b.Name,All)!=null))
            for(int i=0;i<body.Template.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                Check(!Pair(new Scene(b=>U32(b,at,0))),$"Complete linear body required: {body.Name}[{i}]");
            }
        foreach(var link in Links)
            Check(!Pair(new Scene(b=>Scene.Link(b,Scene.Address(link.From)+link.Index*4,0x1F300))),
                $"Exact linear call edge {link.From}[{link.Index}] -> {link.To}");
        Check(!Pair(new Scene(b=>Scene.Link(b,Scene.Address("UnityCreateLinearAllocator")+39*4,Scene.Address("malloc")))),
            "Creator uses the same allocation entry for both objects");
        foreach(var slot in Slots.Append((16,"UnityLinearCommit")))
        {
            int table=slot.Item2=="UnityLinearCommit"?Backend:Table;
            Check(!Pair(new Scene(b=>U64(b,table+slot.Item1,0x28000))),"Non-code virtual target rejected");
            Check(!Pair(new Scene(b=>U64(b,table+slot.Item1,(ulong)Scene.Address(slot.Item2)+1))),"Unaligned virtual target rejected");
        }
        var ordinary=new Scene(b=>U64(b,0xA0,0));
        object?[] virtualArgs=[ordinary.Image,(ulong)Table,16,0UL];
        Check((bool)Invoke("UnityLinearVirtual",virtualArgs)! && (ulong)virtualArgs[^1]! == (ulong)Scene.Address("UnityLinearAllocate"),
            "Ordinary read-only vtable accepted without RELRO");
        ordinary.Image.Sections.Insert(0,new("unprotected-vtable",Table,64,SectionFlags.Read|SectionFlags.Write));
        Check(!(bool)Invoke("UnityLinearVirtual",virtualArgs)!,"Writable vtable requires complete RELRO coverage");
        foreach(ulong invalidTable in new[]{0UL,(ulong)Table+1,ulong.MaxValue-7})
            Check(!(bool)Invoke("UnityLinearVirtual",scene.Image,invalidTable,16,0UL)!,"Invalid vtable base rejected");
        var writable=new Scene();writable.Image.Sections.Insert(0,new("mutable-vtable",Table,64,SectionFlags.Read|SectionFlags.Write));
        // This remains RELRO and is therefore immutable after loader relocation.
        Check(Pair(writable),"Writable section protected by RELRO is accepted");
        var executable=new Scene();executable.Image.Sections.Insert(0,new("executable-vtable",Table,64,SectionFlags.Read|SectionFlags.Execute));
        Check(!Pair(executable),"Executable data vtable rejected");
        var split=new Scene();split.Image.Sections.Insert(0,new("short-slot",Table+16,4,SectionFlags.Read));
        Check(!Pair(split),"Vtable pointer must fit one section");
        var keyCode=new Scene();keyCode.Image.Sections.Insert(0,new("key-code",Key,8,SectionFlags.Read|SectionFlags.Write|SectionFlags.Execute));
        Check(!Pair(keyCode),"TLS key cannot reside in executable memory");
        var keyShort=new Scene();keyShort.Image.Sections.Insert(0,new("short-key",Key,4,SectionFlags.Read|SectionFlags.Write));
        Check(!Pair(keyShort),"Entire TLS sentinel width must fit the data section");
        int load=Scene.Address("UnityTlsReallocate")+2*4;
        Check(!Pair(new Scene(b=>U32(b,load,Page(load,0x29000,8)))),"Allocate and resize must read the same TLS key");
        foreach(var body in Scene.Bodies.Where(b=>b.Name.StartsWith("UnityLinearAtomic",StringComparison.Ordinal)))
        {
            int page=body.Address+4;
            Check(!Pair(new Scene(b=>U32(b,page,Page(page,0x1000,16)))),"Atomic feature byte cannot point into code");
            Check(!Pair(new Scene(b=>U32(b,page,Page(page,0x80000,16)))),"Atomic feature byte must be mapped");
        }
        foreach(int alignment in new[]{1,2,8,16,32,65536})Check(Pair(scene,65536,alignment),"Power-of-two alignment within native bound");
        foreach(int alignment in new[]{int.MinValue,-1,0,3,65537,int.MaxValue})Check(!Pair(scene,1,alignment),"Invalid alignment rejected");
        foreach(int size in new[]{int.MinValue,-1,0,65537,int.MaxValue})Check(!Pair(scene,size),"Invalid request bound rejected");
        Console.WriteLine($"BURST_LINEAR_ALLOCATORS_PASS assertions={assertions} templates={Scene.Bodies.Count(b=>typeof(LinearWords).GetField(b.Name,All)!=null)} graph_edges={Links.Length}");
    }
}
