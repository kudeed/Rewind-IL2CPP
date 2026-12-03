using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.X64;
using Rewind.Binary;

internal static class UnprotectedReceiverEntryCases
{
    private const uint Ret=0xD65F03C0,Kill=0xD2800000,Nop=0xD503201F;
    private const ulong Start=ReceiverElfFixture.Start,End=ReceiverElfFixture.End,Lsda=ReceiverElfFixture.Lsda,
        Cfi=ReceiverElfFixture.Fde+25;
    internal static int Run()
    {
        int failed=0,checks=0;
        void Check(bool condition,string name){checks++;if(!condition){failed++;Console.Error.WriteLine("EH_ENTRY: "+name);}}
        ElfImage Fresh(uint[]? words=null){
            var image=ReceiverElfFixture.Create(words);
            var table=image.ExceptionTableOf(Start);
            Check(table!=null && table.CallSites.Count==3 && table.CallSites.Count(c=>c.Catches)==1,"fixture has parsed typed catch");
            return image;
        }
        var positives=new (string Name,uint[]? Words,bool Void)[]{
            ("real ELF entry kills before later catch",null,false),
            ("both metadata paths kill",[0xA9BF7BFD,0xB4000068,Kill,Ret,0xAA0103E0,Ret],false),
            ("unprotected nonreceiver load before kill",[0xA9BF7BFD,0xF9400028,Kill,Ret],false),
            ("ABI void returns in unprotected prefix",[Ret],true)
        };
        foreach(var test in positives){
            var image=Fresh(test.Words);var table=image.ExceptionTableOf(Start)!;
            var sites=table.CallSites.ToArray();var bytes=ReceiverElfFixture.Snapshot(image);
            Check(Prefix(image,out ulong limit)&&limit==Start+32,test.Name+" prefix");
            Check(Arm64ReceiverProof.IsUnused(image,Start,End,allowVoidReturn:test.Void),test.Name);
            Check(bytes.SequenceEqual(ReceiverElfFixture.Snapshot(image))&&sites.SequenceEqual(table.CallSites),test.Name+" keeps bytes and EH");
        }
        var nativeRejects=new (string Name,uint[] Words)[]{
            ("reads incoming receiver",[0xF9400001,Kill,Ret]),
            ("saves incoming receiver",[0xAA0003F3,Kill,Ret]),
            ("passes receiver to unknown call",[0x94000018,Kill,Ret]),
            ("one branch reaches protected interval",[0xB4000108,Kill,Ret]),
            ("kill exactly at protected boundary",[Nop,Nop,Nop,Nop,Nop,Nop,Nop,Nop,Kill,Ret]),
            ("jump across protection to later interval",[0x14000010]),
            ("integer return preserves incoming value",[Ret]),
            ("backedge before kill",[0x14000000])
        };
        foreach(var test in nativeRejects){var image=Fresh(test.Words);Check(Prefix(image,out _),test.Name+" valid EH contract");Check(!Arm64ReceiverProof.IsUnused(image,Start,End),test.Name);}
        var mutations=new (string Name,Action<ElfImage> Change)[]{
            ("wrong personality",i=>i.SlotSymbols[ReceiverElfFixture.Got]="different_personality"),
            ("noncanonical CIE",i=>ReceiverElfFixture.Byte(i,ReceiverElfFixture.Frame+10,(byte)'Q')),
            ("wrong CIE data alignment",i=>ReceiverElfFixture.Byte(i,ReceiverElfFixture.Frame+15,0x78)),
            ("wrong FDE extent",i=>ReceiverElfFixture.Word(i,ReceiverElfFixture.Fde+12,124)),
            ("wrong LSDA pointer encoding",i=>ReceiverElfFixture.Byte(i,ReceiverElfFixture.Frame+27,0x1B)),
            ("unbounded type table offset",i=>ReceiverElfFixture.Byte(i,Lsda+2,0xFF)),
            ("non ULEB call-site encoding",i=>ReceiverElfFixture.Byte(i,Lsda+3,3)),
            ("call-site table truncates row",i=>ReceiverElfFixture.Byte(i,Lsda+4,11)),
            ("call-site table overruns bytes",i=>ReceiverElfFixture.Byte(i,Lsda+4,127)),
            ("entry starts after function",i=>ReceiverElfFixture.Byte(i,Lsda+5,4)),
            ("empty first interval",i=>ReceiverElfFixture.Byte(i,Lsda+6,0)),
            ("unaligned first interval",i=>ReceiverElfFixture.Byte(i,Lsda+6,31)),
            ("first interval has landing pad",i=>ReceiverElfFixture.Byte(i,Lsda+7,64)),
            ("first interval has action",i=>ReceiverElfFixture.Byte(i,Lsda+8,1)),
            ("later interval overlaps entry",i=>ReceiverElfFixture.Byte(i,Lsda+9,28)),
            ("later interval exceeds function",i=>ReceiverElfFixture.Byte(i,Lsda+14,100)),
            ("landing pad outside function",i=>ReceiverElfFixture.Byte(i,Lsda+11,127)),
            ("action outside table",i=>ReceiverElfFixture.Byte(i,Lsda+12,127)),
            ("overlong ULEB",i=>{ReceiverElfFixture.Byte(i,Lsda+5,0x80);ReceiverElfFixture.Byte(i,Lsda+6,0);}),
            ("cached parsed entry changed",i=>{var t=i.ExceptionTableOf(Start)!;t.CallSites[0]=t.CallSites[0] with{End=Start+28};}),
            ("cached parsed tail changed",i=>{var t=i.ExceptionTableOf(Start)!;t.CallSites[2]=t.CallSites[2] with{End=End-4};}),
            ("cached row appended",i=>i.ExceptionTableOf(Start)!.CallSites.Add(new CallSite(End,End+4,0,0))),
            ("CFI saves x0",i=>ReceiverElfFixture.Byte(i,Cfi+3,0x80)),
            ("CFI saves x1",i=>ReceiverElfFixture.Byte(i,Cfi+3,0x81)),
            ("CFI saves volatile x18",i=>ReceiverElfFixture.Byte(i,Cfi+3,0x92)),
            ("CFI restores x0",i=>ReceiverElfFixture.Byte(i,Cfi+3,0xC0)),
            ("CFI changes CFA register",i=>ReceiverElfFixture.Byte(i,Cfi+1,0x0D)),
            ("CFI expression",i=>ReceiverElfFixture.Byte(i,Cfi+1,0x0F)),
            ("CFI unaligned SP offset",i=>ReceiverElfFixture.Byte(i,Cfi+2,17)),
            ("CFI unbounded save offset",i=>{ReceiverElfFixture.Byte(i,Cfi+4,0xFF);ReceiverElfFixture.Byte(i,Cfi+5,0xFF);ReceiverElfFixture.Byte(i,Cfi+6,0x7F);}),
            ("CFI operand truncated",i=>ReceiverElfFixture.Byte(i,Cfi+14,0x9E)),
            ("CFI unsupported opcode",i=>ReceiverElfFixture.Byte(i,Cfi,0x2D)),
            ("writable LSDA",i=>{int n=i.Sections.FindIndex(s=>s.Va==Lsda);i.Sections[n]=new ImageSection(".gcc_except_table",Lsda,32,SectionFlags.Read|SectionFlags.Write);}),
            ("overlapping writable LSDA alias",i=>i.Sections.Add(new ImageSection(".alias",Lsda,4,SectionFlags.Read|SectionFlags.Write)))
        };
        foreach(var test in mutations){
            var image=Fresh();Check(Prefix(image,out _),test.Name+" starts valid");test.Change(image);
            Check(!Prefix(image,out _),test.Name+" rejects stale/malformed contract");
            Check(!Arm64ReceiverProof.IsUnused(image,Start,End),test.Name+" cannot grant receiver permission");
        }
        var unchanged=Fresh([0xD2800001,Ret]);
        Check(!Arm64ReceiverProof.IsUnused(unchanged,Start,End,register:1),"old x1 catch policy stays closed");
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(new Context(unchanged),Start,End,1,0),"new metadata x1 catch policy stays closed");
        Check(!Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(new Context(Fresh()),Start,End,0,0),"new metadata x0 catch policy stays closed");
        Check(!Arm64ReceiverProof.IsUnused(Fresh(),Start,End+4),"caller cannot supply mismatched native range");
        Console.WriteLine($"UNPROTECTED_RECEIVER_ENTRY_SMOKE positive={positives.Length} native_negative={nativeRejects.Length} stale_metadata_negative={mutations.Length} other_policy=4 checks={checks} failed={failed}");
        return failed;
    }
    private static bool Prefix(ElfImage image,out ulong limit){
        var method=typeof(Arm64ReceiverProof).Assembly.GetType("Rewind.Analysis.Arm64.Arm64UnprotectedReceiverEntry")!
            .GetMethod("TryGetLimit",BindingFlags.NonPublic|BindingFlags.Static)!;
        object?[] args=[image,Start,End,0UL];bool result=(bool)method.Invoke(null,args)!;limit=(ulong)args[3]!;return result;
    }
    private sealed class Context(NativeImage image):ICodeContext{
        public NativeImage Image=>image;
        public bool IsFunctionStart(ulong pc)=>pc==Start;
        public ulong NextFunctionStart(ulong pc)=>0;
        public bool IsNoReturn(ulong pc)=>false;
    }
}
