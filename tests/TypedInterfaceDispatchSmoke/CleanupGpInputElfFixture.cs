using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Rewind.Binary;

internal enum CleanupGpInputProfile { Navigation, Jumble, DailyMission }

// Parsed ELF64 PLT/JUMP_SLOT/dynamic symbols and raw FDE/LSDA metadata. No
// reflection fabricates the identity or function tables consumed by the proof.
internal sealed class CleanupGpInputElfFixture
{
    internal const ulong Root = 0x8000, NullThrow = 0x8100, Pending = 0x8200, Implementation = 0x8300;
    internal const ulong AllocateBody = 0x8500, ThrowBody = 0x8600;
    internal const ulong Plt = 0x12000, AllocatePlt = Plt + 32, ThrowPlt = Plt + 48;
    internal const ulong Header = 0x13000, Frame = 0x14000, Lsda = 0x15000;
    internal const ulong Symbols = 0x16000, Strings = 0x16100, Dynamic = 0x16200, Relocs = 0x16300;
    internal const ulong Got = 0x16400, OtherRelocs = 0x16500, Personality = 0x16600, TypeInfo = 0x16700;
    internal const string AllocateName = "__cxa_allocate_exception", ThrowName = "__cxa_throw";
    internal readonly ElfImage Image;
    internal readonly Dictionary<ulong, ulong> Fdes = [];
    internal readonly bool Cpp;
    internal readonly uint RootSize;

    internal CleanupGpInputElfFixture(bool cpp = true, CleanupGpInputProfile profile = CleanupGpInputProfile.Navigation)
    {
        Cpp = cpp;
        byte[] file = new byte[0x19000], code = new byte[0x11000], plt = new byte[64];
        for (int i = 0; i < code.Length; i += 4) Put32(code, i, 0xD503201F);
        void Code(ulong at, uint word) => Put32(code, checked((int)(at - 0x1000)), word);
        // Original complete production bodies; only BL destinations are relocated
        // into this parsed ELF. No mutable cache seeds substitute for FDE identity.
        string hex = profile switch
        {
            CleanupGpInputProfile.Navigation => "fe4fbfa9080440f9f30300aa080140b98803f836680a40f9080140f9081540f9880300b4690e40f9200140f9200300b4081940b909b040b91f01096b2102005408008012010080121f2c03391f24033908ac00b9a1db1794680e40f9000140f9800100b400a840bd00d8215e86d91794680e40f9000140f9c00000b427da1794600240f9800000b5fe4fc1a8c0035fd6b2550b94af550b94",
            CleanupGpInputProfile.Jumble => "fe4fbfa9080440f9f30300aa080140b9a804f836680a40f9080140f908e140398800003420008052e1031faa18141894680e40f9000140f9e00300b41f0c02f8e1031faab95a0b94680a40f9080140f9001940f9000300b4e1031f2ae2031faaf3e78a94680a40f9080140f9002140f9613715948881019008ed41f9000140f983b64394800100b4680a40f989810190080140f929e941f901010191220140f964c43e94600240f9800000b5fe4fc1a8c0035fd65a5b0b94575b0b94",
            CleanupGpInputProfile.DailyMission => "fe4fbfa9080440f9f30300aa080140b9a803f836680a40f9080140f9091540f9a90300b4200940f9600300b4011940f9e2031f2aa8331694680e40f9000140f9a00200b4680a40f9096040b9080140f9083940b91f01096b61010054e1031f2a1d441694680e40f9000140f9400100b4086441391f60013968000035e1031f2a3e441694600240f9800000b5fe4fc1a8c0035fd6f0580b94ed580b94",
            _ => throw new ArgumentOutOfRangeException(nameof(profile))
        };
        byte[] cleanup = Convert.FromHexString(hex); RootSize = checked((uint)cleanup.Length);
        cleanup.CopyTo(code, (int)(Root - 0x1000));
        int[] callIndexes = profile switch
        {
            CleanupGpInputProfile.Navigation => [21, 27, 31, 36, 37],
            CleanupGpInputProfile.Jumble => [11, 17, 24, 28, 32, 40, 45, 46],
            CleanupGpInputProfile.DailyMission => [13, 24, 32, 37, 38],
            _ => throw new ArgumentOutOfRangeException(nameof(profile))
        };
        ulong[] effects = Enumerable.Range(0, callIndexes.Length - 2).Select(i => 0x8700UL + (ulong)i * 0x100).ToArray();
        ulong[] targets = [.. effects, NullThrow, Pending];
        for (int i = 0; i < targets.Length; i++)
        {
            ulong pc = Root + (ulong)callIndexes[i] * 4;
            Code(pc, Bl(pc, targets[i]));
        }
        foreach (ulong at in effects.Prepend(Fixture.StageAddress))
            Code(at, 0xD65F03C0);
        Code(NullThrow, 0xD4200000);
        Code(Pending, 0xF81F0FFE); Code(Pending + 4, Bl(Pending + 4, Implementation));
        uint[] wrapper = [0xA9BF4FFE, 0xAA0003F3, 0x52800100,
            Bl(Implementation + 12, AllocatePlt), Adrp(Implementation + 16, TypeInfo, 1),
            0x91000021u | (uint)((TypeInfo & 0xFFF) << 10), 0xAA1F03E2, 0xF9000013,
            Bl(Implementation + 32, ThrowPlt)];
        for (int i = 0; i < wrapper.Length; i++) Code(Implementation + (ulong)i * 4, wrapper[i]);
        Code(AllocateBody, 0xAA1F03E1); Code(AllocateBody + 4, 0xD503201F);
        Code(AllocateBody + 8, 0xD503201F); Code(AllocateBody + 12, 0xD65F03C0);
        Code(ThrowBody, 0xD4200000);
        for (int i = 0; i < 2; i++)
        {
            ulong at = Plt + 32UL + (ulong)i * 16, slot = Got + (ulong)i * 8;
            int offset = 32 + i * 16;
            Put32(plt, offset, Adrp(at, slot, 16));
            Put32(plt, offset + 4, 0xF9400211u | (uint)(((slot & 0xFFF) / 8) << 10));
            Put32(plt, offset + 8, 0x91000210u | (uint)((slot & 0xFFF) << 10));
            Put32(plt, offset + 12, 0xD61F0220);
        }
        (ulong Start, uint Size)[] ranges = new (ulong Start, uint Size)[]
        {
            (Fixture.StageAddress,4),(Root,RootSize),(NullThrow,4),(Pending,8),(Implementation,36),
            (AllocateBody,16),(ThrowBody,4)
        }.Concat(effects.Select(at => (Start: at, Size: 4U))).Append((0x10000UL,0x600U)).ToArray();
        byte[] frames = new byte[24 + (cpp ? 32 : 0) + ranges.Sum(r => cpp && r.Start == AllocateBody ? 32 : 24)];
        new byte[] {0x14,0,0,0,0,0,0,0,1,0x7A,0x52,0,1,0x7C,30,1,0x1B,0x0C,31,0,0,0,0,0}.CopyTo(frames,0);
        if (cpp)
        {
            Put32(frames,24,28); new byte[] {1,0x7A,0x50,0x4C,0x52,0,1,0x7C,30,11,0x9C}.CopyTo(frames,32);
            Put64(frames,43,unchecked(Personality-(Frame+43))); new byte[] {0x1C,0x1B,0x0C,31,0}.CopyTo(frames,51);
        }
        byte[] header = new byte[12+ranges.Length*8];
        new byte[] {1,0x1B,3,0x3B}.CopyTo(header,0);
        Put32(header,4,unchecked((uint)(Frame-(Header+4)))); Put32(header,8,(uint)ranges.Length);
        int cursor = cpp ? 56 : 24;
        for (int i=0;i<ranges.Length;i++)
        {
            var range=ranges[i]; bool hasLsda=cpp && range.Start==AllocateBody;
            ulong fde=Frame+(ulong)cursor, cie=hasLsda?Frame+24:Frame; Fdes[range.Start]=fde;
            Put32(frames,cursor,hasLsda?28u:20u); Put32(frames,cursor+4,checked((uint)(fde+4-cie)));
            Put32(frames,cursor+8,unchecked((uint)(range.Start-(fde+8)))); Put32(frames,cursor+12,range.Size);
            if(hasLsda){frames[cursor+16]=8;Put64(frames,cursor+17,unchecked(Lsda-(fde+17)));}
            Put32(header,12+i*8,unchecked((uint)(range.Start-Header)));
            Put32(header,16+i*8,unchecked((uint)(fde-Header)));cursor+=hasLsda?32:24;
        }
        byte[] lsda=[0xFF,0x9C,13,1,4,0,16,0,0,0,0,0,0,0,0,0];
        string[] symbolNames=[AllocateName,ThrowName,"__gxx_personality_v0"];
        byte[] strings=Encoding.ASCII.GetBytes("\0"+string.Join('\0',symbolNames)+"\0"), symbols=new byte[96];
        int nameOffset=1;
        for(int i=0;i<3;i++)
        {
            int row=(i+1)*24;Put32(symbols,row,(uint)nameOffset);symbols[row+4]=0x12;
            if(i<2){Put16(symbols,row+6,1);Put64(symbols,row+8,i==0?AllocateBody:ThrowBody);Put64(symbols,row+16,i==0?16UL:4UL);}
            nameOffset+=symbolNames[i].Length+1;
        }
        byte[] relocs=new byte[48], other=new byte[24];
        for(int i=0;i<2;i++){Put64(relocs,i*24,Got+(ulong)i*8);Put64(relocs,i*24+8,((ulong)(i+1)<<32)|1026);}
        Put64(other,0,Personality);Put64(other,8,(3UL<<32)|1025);
        var tags=new (ulong Tag,ulong Value)[]{(6,Symbols),(5,Strings),(10,(ulong)strings.Length),(11,24),
            (23,Relocs),(2,48),(20,7),(7,OtherRelocs),(8,24),(9,24),(0,0)};
        byte[] dynamic=new byte[tags.Length*16];
        for(int i=0;i<tags.Length;i++){Put64(dynamic,i*16,tags[i].Tag);Put64(dynamic,i*16+8,tags[i].Value);}
        var sections=new (string Name,ulong Va,byte[] Data,ulong Flags,uint Kind,uint Link,ulong Entry)[]
        {
            (".text",0x1000,code,6,1,0,0),(".plt",Plt,plt,6,1,0,0),
            (".eh_frame_hdr",Header,header,2,1,0,0),(".eh_frame",Frame,frames,2,1,0,0),
            (".gcc_except_table",Lsda,lsda,2,1,0,0),(".dynsym",Symbols,symbols,2,11,7,24),
            (".dynstr",Strings,strings,2,3,0,0),(".dynamic",Dynamic,dynamic,3,6,7,16),
            (".rela.plt",Relocs,relocs,2,4,6,24),(".got.plt",Got,new byte[16],3,1,0,0),
            (".rela.dyn",OtherRelocs,other,2,4,6,24),(".data.rel.ro",Personality,new byte[8],3,1,0,0),
            (".rodata",TypeInfo,new byte[16],2,1,0,0),
        };
        var nameOffsets=new Dictionary<string,uint>();var names=new List<byte>{0};
        foreach(string name in sections.Select(s=>s.Name).Append(".shstrtab"))
        {nameOffsets[name]=(uint)names.Count;names.AddRange(Encoding.ASCII.GetBytes(name));names.Add(0);}
        file[0]=0x7F;file[1]=(byte)'E';file[2]=(byte)'L';file[3]=(byte)'F';file[4]=2;file[5]=1;file[6]=1;
        Put16(file,16,3);Put16(file,18,183);Put32(file,20,1);Put64(file,32,64);Put64(file,40,0x18000);
        Put16(file,52,64);Put16(file,54,56);Put16(file,56,checked((ushort)(sections.Length+2)));Put16(file,58,64);
        Put16(file,60,checked((ushort)(sections.Length+2)));Put16(file,62,checked((ushort)(sections.Length+1)));
        for(int i=0;i<sections.Length;i++)
        {
            var s=sections[i];s.Data.CopyTo(file,(int)s.Va);
            Segment(file,64+i*56,1,(uint)(4|((s.Flags&1)!=0?2:0)|((s.Flags&4)!=0?1:0)),s.Va,(ulong)s.Data.Length);
            Section(file,0x18000+(i+1)*64,nameOffsets[s.Name],s.Kind,s.Flags,s.Va,(ulong)s.Data.Length,s.Link,s.Entry);
        }
        Segment(file,64+sections.Length*56,0x6474E550,4,Header,(ulong)header.Length);
        Segment(file,64+(sections.Length+1)*56,2,6,Dynamic,(ulong)dynamic.Length);
        names.ToArray().CopyTo(file,0x17000);
        Section(file,0x18000+(sections.Length+1)*64,nameOffsets[".shstrtab"],3,0,0x17000,(ulong)names.Count,0,0);
        Image=(ElfImage)NativeImage.Load(file,"cleanup-gp-input-fixture.so");
    }

    internal void Byte(ulong at,byte value)=>Memory[checked((int)(at-MemoryBase))]=value;
    internal void Word(ulong at,uint value)=>Put32(Memory,checked((int)(at-MemoryBase)),value);
    internal void Quad(ulong at,ulong value)=>Put64(Memory,checked((int)(at-MemoryBase)),value);
    private byte[] Memory=>(byte[])typeof(NativeImage).GetField("Memory",BindingFlags.Instance|BindingFlags.NonPublic)!.GetValue(Image)!;
    private ulong MemoryBase=>(ulong)typeof(NativeImage).GetField("MemoryBase",BindingFlags.Instance|BindingFlags.NonPublic)!.GetValue(Image)!;
    internal static uint Bl(ulong from,ulong to)=>0x94000000u|(unchecked((uint)(((long)to-(long)from)/4))&0x03FFFFFFu);
    private static uint Adrp(ulong from,ulong to,uint rd)
    {uint n=unchecked((uint)(((long)(to&~0xFFFUL)-(long)(from&~0xFFFUL))/4096))&0x1FFFFF;return 0x90000000u|((n&3)<<29)|((n>>2)<<5)|rd;}
    private static void Segment(byte[] b,int p,uint kind,uint flags,ulong va,ulong size)
    {Put32(b,p,kind);Put32(b,p+4,flags);Put64(b,p+8,va);Put64(b,p+16,va);Put64(b,p+24,va);Put64(b,p+32,size);Put64(b,p+40,size);Put64(b,p+48,1);}
    private static void Section(byte[] b,int p,uint name,uint kind,ulong flags,ulong va,ulong size,uint link,ulong entry)
    {Put32(b,p,name);Put32(b,p+4,kind);Put64(b,p+8,flags);Put64(b,p+16,va);Put64(b,p+24,va);Put64(b,p+32,size);Put32(b,p+40,link);Put64(b,p+48,1);Put64(b,p+56,entry);}
    private static void Put16(byte[] b,int p,ushort v)=>BinaryPrimitives.WriteUInt16LittleEndian(b.AsSpan(p,2),v);
    private static void Put32(byte[] b,int p,uint v)=>BinaryPrimitives.WriteUInt32LittleEndian(b.AsSpan(p,4),v);
    private static void Put64(byte[] b,int p,ulong v)=>BinaryPrimitives.WriteUInt64LittleEndian(b.AsSpan(p,8),v);
}
