using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class Program
{
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static|BindingFlags.Instance;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static object? Invoke(string name,params object?[] args)=>Proof.GetMethod(name,All)!.Invoke(null,args);
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    private static bool Guard(Scene s)=>(bool)Invoke("UnityGuardPageAllocator",s.Image,(ulong)Scene.Table)!;
    private static bool Tlsf(Scene s)=>(bool)Invoke("UnityTlsfBlocks",s.Image,
        (ulong)Scene.Address("UnityTlsfAlignedAllocate"),(ulong)Scene.Address("UnityTlsfAlignedReallocate"),(ulong)Scene.Address("UnityTlsfFree"),
        (ulong)Scene.Address("UnityTlsfBlockSize"),(ulong)Scene.Address("UnityTlsfAddPool"),(ulong)Scene.Address("UnityTlsfRemovePool"))!;
    private static bool Control(Scene s)=>(bool)Invoke("UnityTlsfControl",s.Image,
        (ulong)Scene.Address("UnityTlsfCreate"),(ulong)Scene.Address("UnityTlsfControlSize"),(ulong)Scene.Address("UnityTlsfControlAlignment"))!;
    private static bool Body(Scene s,Scene.Body body)=>Invoke(body.Plain?"Body":"AllocatorBody",s.Image,(ulong)body.Address,Proof.GetField(body.Name,All)!.GetValue(null))!=null;
    private static void Bounds()
    {
        foreach(int alignment in new[]{0,1,4,8,16,32,-1,int.MaxValue})
        foreach(int size in new[]{int.MinValue,-1,0,1,7,8,15,16,24,31,32,65535,65536,65537,int.MaxValue})
        {
            bool expected=alignment is 8 or 16 && size is >=1 and <=65536;
            Check((bool)Invoke("UnityAllocatorBufferRequestBound",size,alignment)! == expected,$"Buffer bound {size}/{alignment}");
            Check((bool)Invoke("UnityDebugBufferRequestBound",size,alignment)! == expected,$"Debug buffer bound {size}/{alignment}");
            if(expected)
                for(int raw=0;raw<alignment;raw++)
                {
                    int padding=alignment-1-((raw+7)&(alignment-1));
                    Check((raw+padding+8)%alignment==0 && padding+8+size<=size+alignment+7,"Debug header aligns payload and preserves resize prefix");
                }
        }
        foreach(int alignment in new[]{8,16})
        foreach(int pool in new[]{131072,262144,1048576,268435456})
        {
            Check((bool)Invoke("UnityHeapRequestBound",32769,pool,alignment)!,"Largest supported request string fits the small pool");
            Check(!(bool)Invoke("UnityHeapRequestBound",pool/2,pool,alignment)!,"Half-pool threshold excludes large region path");
            Check(!(bool)Invoke("UnityHeapRequestBound",1,pool-1,alignment)!,"Non-power-of-two pool rejected");
        }
        Check(!(bool)Invoke("UnityHeapRequestBound",0,131072,8)! && !(bool)Invoke("UnityHeapRequestBound",1,65536,8)! &&
            !(bool)Invoke("UnityHeapRequestBound",1,131072,4)!,"Invalid heap domain rejected");
    }
    private static void Main(string[] args)
    {
        var scene=new Scene();
        if(args.Length!=0)
        {
            if(args is not ["--oracle",_])throw new ArgumentException("Expected --oracle <output-path>.");
            Check(Tlsf(scene)&&Control(scene)&&LinearFixture.Authenticated(scene)&&RegionFixture.Authenticated(scene)&&HeapFixture.Authenticated(scene)&&DebugFixture.Authenticated(scene)&&ManagerCopyFixture.Authenticated(scene)&&DualFixture.Authenticated(scene)&&BaseFixture.Authenticated(scene)&&JobFixture.Authenticated(scene),"Only authenticated allocator bodies may be exported to the CPU oracle");scene.Export(args[1]);return;
        }
        foreach(var body in Scene.Bodies)Check(Body(scene,body),$"Complete relocated native body {body.Name}");
        Check(Guard(scene),"Complete guard-page allocation graph");Check(Tlsf(scene),"Complete TLSF allocation graph");Check(Control(scene),"TLSF control initialization graph");
        foreach(var body in Scene.Bodies)
            for(int word=0;word<body.Template.Shape.Words.Length;word++)
            {
                int at=body.Address+word*4;var changed=new Scene(b=>U32(b,at,0));
                Check(!Body(changed,body),$"Every instruction required: {body.Name}[{word}]");
            }
        foreach(var link in Scene.Links)
        {
            int at=Scene.Address(link.From)+link.Index*4;
            var changed=new Scene(b=>Scene.Link(b,at,0x1F300));
            bool accepted=link.From=="UnityTlsfCreate"?Control(changed):link.From.StartsWith("UnityTlsf",StringComparison.Ordinal)?Tlsf(changed):Guard(changed);
            Check(!accepted,$"Exact native call edge {link.From}[{link.Index}] -> {link.To}");
        }
        foreach(var slot in Scene.Slots)
        {
            Check(!Guard(new Scene(b=>U64(b,Scene.Table+slot.Offset,0x28000))),$"Non-code vtable target rejected at {slot.Offset}");
            Check(!Guard(new Scene(b=>U64(b,Scene.Table+slot.Offset,(ulong)Scene.Address(slot.Name)+1))),$"Unaligned vtable target rejected at {slot.Offset}");
        }
        Check(!Guard(new Scene(b=>U64(b,0xA0,0))),"Read-only-after-load vtable and literals required");
        Check(!(bool)Invoke("UnityGuardPageAllocator",scene.Image,(ulong)Scene.Table+1)!,"Unaligned vtable rejected");
        foreach(var body in Scene.Bodies)
        for(int index=0;index<body.Template.Literals.Length;index++)
        {
            Literal literal=body.Template.Literals[index];int at=Scene.LiteralAddress(body,index);
            if(literal.Width>=8 && !literal.Writable)
                Check(!Body(new Scene(b=>U64(b,at,literal.Value^1)),body),$"Exact immutable literal required for {body.Name}:{index}");
            if(literal.Writable && !literal.Pointer)
            {
                Check(Body(new Scene(b=>b[at]=255),body),"Feature flag values remain unconstrained");
                var bad=new Scene();bad.Image.Sections.Insert(0,new("flag-code",(ulong)at,1,SectionFlags.Read|SectionFlags.Write|SectionFlags.Execute));
                Check(!Body(bad,body),"Writable literal must not be executable");
            }
        }
        Bounds();
        LinearFixture.Run();
        RegionFixture.Run();
        HeapFixture.Run();
        DebugFixture.Run();
        ManagerCopyFixture.Run();
        DualFixture.Run();
        BaseFixture.Run();
        JobFixture.Run();
        Console.WriteLine($"BURST_ALLOCATORS_PASS assertions={assertions} templates={Scene.Bodies.Length} graph_edges={Scene.Links.Length}");
    }
}
