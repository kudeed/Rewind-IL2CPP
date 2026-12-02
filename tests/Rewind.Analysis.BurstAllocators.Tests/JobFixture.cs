using System.Reflection;
using System.Text;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using static RewindTestFixtures.NativeUnwindFixture;

internal static class JobFixture
{
    internal const int Table=0x26778, Flag=0x2DB70, Format=0x274D3;
    internal const int Bookkeeping=0x1F800, WarningAllocate=0x1F810, WarningReallocate=0x1F820,
        WarningRelease=0x1F830, WarningLog=0x1F840;
    internal const string Warning="Internal: deleting an allocation that is older than its permitted lifetime of %d frames (age = %d)";
    private const BindingFlags All=BindingFlags.Public|BindingFlags.NonPublic|BindingFlags.Static;
    private static readonly Type Proof=typeof(A64Lifter).Assembly.GetType("Rewind.Analysis.Runtime.BurstAotBindings",true)!;
    private static int assertions;
    private static void Check(bool value,string why){assertions++;if(!value)throw new InvalidOperationException(why);}
    private static bool IsJob(Scene.Body b)=>typeof(JobWords).GetField(b.Name,All)!=null;
    private static (string From,int Index,string To)[] Edges()
    {
        var result=new List<(string,int,string)>();
        void Add(string from,string to,params int[] indices){foreach(int i in indices)result.Add((from,i,to));}
        Add("UnityJobConstructor","UnityJobBaseConstructor",16);
        Add("UnityJobConstructor","UnityJobArenaConstructor",43);
        Add("UnityJobConstructor","__stack_chk_fail",195);
        Add("UnityJobConstructor","UnityJobWarningFormat",75,113,154);
        Add("UnityJobAllocateThunk","UnityJobAllocate",0);
        Add("UnityJobAllocate","UnityJobArenaAllocate",10);
        Add("UnityJobAllocate","UnityJobAtomicAdd64",37);
        Add("UnityJobReallocate","memcpy",40);
        Add("UnityJobFree","__stack_chk_fail",104);
        Add("UnityJobFree","UnityJobWarningFormat",30,82);
        Add("UnityJobFree","UnityJobArenaFree",69);
        Add("UnityJobArenaConstructor","UnityJobRegionConstructor",7);
        Add("UnityJobArenaConstructor","memset",11,42);
        Add("UnityJobWarningFormat","vsnprintf",38);
        Add("UnityJobWarningFormat","strlen",42);
        Add("UnityJobWarningFormat","memcpy",53);
        Add("UnityJobWarningFormat","__stack_chk_fail",73);
        Add("UnityJobWarningFormat","UnityStringGrow",49);
        Add("UnityStringGrow","memcpy",55,71);
        Add("UnityJobArenaAllocate","UnityJobAtomicAdd64",18,67,149);
        Add("UnityJobArenaAllocate","UnityLinearAtomicWaitCas32",34,117);
        Add("UnityJobArenaAllocate","UnityJobAtomicAcquire32",46,129);
        Add("UnityJobArenaAllocate","UnityJobAtomicExchange64",64);
        Add("UnityJobArenaAllocate","UnityJobAtomicCas64",84);
        Add("UnityJobArenaAllocate","UnityJobAtomicRelease32",99,157);
        Add("UnityJobArenaAllocate","UnityJobAtomicRelease64",110);
        Add("UnityJobArenaAllocate","UnityLinearFutexWait",43,126);
        Add("UnityJobArenaAllocate","UnityLinearFutexSignal",105,163);
        Add("UnityJobArenaAllocate","UnityJobArenaSelect",54);
        Add("UnityJobArenaAllocate","UnityJobArenaRelease",143);
        Add("UnityJobArenaFree","UnityJobAtomicRelease64",11);
        Add("UnityJobArenaFree","UnityLinearAtomicWaitCas32",19);
        Add("UnityJobArenaFree","UnityJobAtomicAcquire32",31);
        Add("UnityJobArenaFree","UnityJobAtomicAdd64",51);
        Add("UnityJobArenaFree","UnityJobAtomicRelease32",60);
        Add("UnityJobArenaFree","UnityLinearFutexWait",28);
        Add("UnityJobArenaFree","UnityLinearFutexSignal",66);
        Add("UnityJobArenaFree","UnityJobArenaRelease",45);
        Add("UnityJobArenaSelect","UnityJobAtomicAdd64",60);
        Add("UnityJobArenaSelect","UnityJobArenaGrow",41);
        Add("UnityJobArenaSelect","UnityJobArenaNew",51);
        Add("UnityJobArenaGrow","UnityJobRegionRound",9,28);
        Add("UnityJobArenaGrow","UnityJobRegionReserve",12);
        Add("UnityJobArenaGrow","UnityJobRegionCommit",18);
        Add("UnityJobArenaGrow","UnityJobRegionDiscard",25);
        Add("UnityJobArenaGrow","UnityJobRegionRetain",32);
        Add("UnityJobArenaNew","UnityJobRegionRound",7);
        Add("UnityJobArenaNew","UnityJobRegionReserve",10);
        Add("UnityJobArenaNew","UnityJobRegionCommit",16);
        Add("UnityJobArenaRelease","UnityJobRegionDiscard",8);
        Add("UnityJobArenaRelease","UnityJobRegionRound",11);
        Add("UnityJobArenaRelease","UnityJobRegionRetain",15);
        Add("UnityJobRegionReserve","UnityScopedAllocatorLock",12);
        Add("UnityJobRegionReserve","UnityScopedAllocatorUnlock",50);
        return result.ToArray();
    }
    private static readonly (string From,int Index,string To)[] Links=Edges();
    private static readonly (string From,int Index,int To)[] Boundaries=[
        ("UnityJobRegionReserve",25,Bookkeeping),
        ("UnityStringGrow",51,WarningAllocate),("UnityStringGrow",23,WarningReallocate),
        ("UnityJobFree",61,WarningRelease),("UnityJobFree",102,WarningRelease),
        ("UnityJobConstructor",103,WarningRelease),("UnityJobConstructor",142,WarningRelease),("UnityJobConstructor",183,WarningRelease),
        ("UnityJobFree",51,WarningLog),("UnityJobConstructor",93,WarningLog),("UnityJobConstructor",132,WarningLog),("UnityJobConstructor",173,WarningLog)];
    internal static void RelocatePage(byte[] bytes,string name,int index,int target)
    {
        int pc=Scene.Address(name)+index*4;
        U32(bytes,pc,Page(pc,target,(int)(Scene.Word(bytes,pc)&31)));
    }
    internal static void Configure(byte[] b)
    {
        foreach(var body in Scene.Bodies.Where(IsJob))
            foreach(int page in body.Template.Shape.Pages)
                RelocatePage(b,body.Name,page,body.Name.StartsWith("UnityJobAtomic",StringComparison.Ordinal)?Flag:0x27000);
        RelocatePage(b,"UnityJobConstructor",35,Table);
        U64(b,Table,(ulong)Scene.Address("UnityJobSize"));U64(b,Table+8,(ulong)Scene.Address("UnityJobSize"));
        string[] ops=["AllocateThunk","Reallocate","Free","TryFree","Contains","Size","HasOwnership"];
        for(int i=0;i<ops.Length;i++)U64(b,Table+16+i*8,(ulong)Scene.Address("UnityJob"+ops[i]));
        Encoding.ASCII.GetBytes(Warning+"\0").CopyTo(b,Format);
        foreach(var edge in Links)Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,Scene.Address(edge.To));
        foreach(var edge in Boundaries)Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,edge.To);
    }
    internal static bool Authenticated(Scene scene,int size=32769,int alignment=16,
        Func<ulong,int,int,int,bool>? bookkeeping=null,
        Func<ulong,ulong,ulong,ulong,int,int,bool>? warning=null,ulong[]? roots=null)=>(bool)Proof.GetMethod("UnityJobTempAllocator",All)!.Invoke(null,
        [scene.Image,(ulong)Table,(ulong)Scene.Address("UnityJobConstructor"),(ulong)RegionFixture.Root,roots??[(ulong)RegionFixture.Root],size,alignment,
         bookkeeping??((entry,label,bytes,align)=>entry==Bookkeeping&&label==8&&bytes==24&&align==16),
         warning??((allocate,resize,release,log,bytes,align)=>allocate==WarningAllocate&&resize==WarningReallocate&&release==WarningRelease&&log==WarningLog&&bytes==10240&&align==16)])!;
    internal static void Run()
    {
        var scene=new Scene();
        Check(Authenticated(scene),"Complete JobTemp operation graph with independently bound bookkeeping and warning domain");
        foreach(var body in Scene.Bodies.Where(IsJob))
            for(int i=0;i<body.Template.Shape.Words.Length;i++)
            {
                int at=body.Address+i*4;
                Check(!Authenticated(new Scene(b=>U32(b,at,0))),$"Every JobTemp instruction required: {body.Name}[{i}]");
            }
        foreach(var edge in Links)
            Check(!Authenticated(new Scene(b=>Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,0x1F300))),
                $"Exact JobTemp edge {edge.From}[{edge.Index}] -> {edge.To}");
        foreach(var edge in Boundaries)
            Check(!Authenticated(new Scene(b=>Scene.Link(b,Scene.Address(edge.From)+edge.Index*4,0x1F300))),
                $"Actual caller-domain identity {edge.From}[{edge.Index}]");
        for(int offset=0;offset<=64;offset+=8)
            Check(!Authenticated(new Scene(b=>U64(b,Table+offset,0x28000))),"Every JobTemp vtable role must be executable");
        foreach(int size in new[]{1,24,10240,65536})
            foreach(int align in new[]{1,8,16,65536})Check(Authenticated(scene,size,align),"Exact supported header size/alignment bounds");
        foreach(int size in new[]{0,-1,65537,int.MaxValue})Check(!Authenticated(scene,size),"Out-of-domain size rejected");
        foreach(int align in new[]{0,-1,3,65537,int.MaxValue})Check(!Authenticated(scene,alignment:align),"Unsupported alignment rejected");
        Check(!Authenticated(scene,roots:[]),"Empty backend root universe rejected");
        Check(!Authenticated(scene,bookkeeping:(_,_,_,_)=>false),"Unknown bookkeeping allocation cannot be assumed safe");
        Check(!Authenticated(scene,warning:(_,_,_,_,_,_)=>false),"Unknown warning allocator/logger domain cannot be assumed safe");
        int visits=0;
        Check(Authenticated(scene,size:1,alignment:8,bookkeeping:(entry,label,bytes,align)=>
        {
            Check(entry==Bookkeeping&&label==8&&bytes==24&&align==16,"Bookkeeping retains its separate request ABI");visits++;return true;
        },warning:(allocate,resize,release,log,bytes,align)=>
        {
            Check(allocate==WarningAllocate&&resize==WarningReallocate&&release==WarningRelease&&log==WarningLog&&bytes==10240&&align==16,
                "Warning domain retains its larger independent scratch allocation and logger identities");visits++;return true;
        })&&visits==2,"Both explicit domain obligations are discharged exactly once");
        try
        {
            Authenticated(scene,warning:(_,_,_,_,_,_)=>throw new InvalidOperationException("domain diagnostic"));
            Check(false,"Unexpected domain failures must propagate");
        }
        catch(TargetInvocationException ex)when(ex.InnerException is InvalidOperationException{Message:"domain diagnostic"})
        {Check(true,"Domain diagnostic remains explicit rather than becoming a cached negative");}
        foreach(var body in Scene.Bodies.Where(b=>b.Name.StartsWith("UnityJobAtomic",StringComparison.Ordinal)))
            foreach(int target in new[]{0x1000,0x27000,0x80000})
                Check(!Authenticated(new Scene(b=>RelocatePage(b,body.Name,1,target))),"Atomic CPU feature byte must be mapped writable non-executable data");
        Check(Authenticated(new Scene(b=>b[Flag]=255)),"Native atomic feature choice remains dynamic");
        foreach(int offset in new[]{0,Warning.IndexOf("%d",StringComparison.Ordinal),Warning.Length})
            Check(!Authenticated(new Scene(b=>b[Format+offset]=(byte)'n')),"Exact warning format and terminator required");
        var shortFormat=new Scene();shortFormat.Image.Sections.Insert(0,new("short-format",Format,(ulong)Warning.Length,SectionFlags.Read));
        Check(!Authenticated(shortFormat),"Warning terminator must fit in the same immutable section");
        Check(!Authenticated(new Scene(b=>RelocatePage(b,"UnityJobFree",26,0x28000))),"Writable warning format rejected");
        var executable=new Scene();executable.Image.Sections.Insert(0,new("code-format",Format,(ulong)Warning.Length+1,SectionFlags.Read|SectionFlags.Execute));
        Check(!Authenticated(executable),"Executable warning format rejected");
        Console.WriteLine($"BURST_JOB_TEMP_PASS assertions={assertions} templates={Scene.Bodies.Count(IsJob)} graph_edges={Links.Length} domain_edges={Boundaries.Length}");
    }
}
