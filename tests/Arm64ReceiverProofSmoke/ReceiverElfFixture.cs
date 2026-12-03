using System.Buffers.Binary;
using System.Text;
using System.Reflection;
using Rewind.Binary;

// Small actual ELF64/AArch64 image: ElfImage parses its imported personality,
// CIE/FDE, LSDA, read-only section permissions and native instruction bytes.
internal static class ReceiverElfFixture
{
    internal const ulong Start = 0x1000, End = 0x1080, Header = 0x3000, Frame = 0x3100,
        Fde = Frame + 32, Lsda = 0x3200, Got = 0x3300;
    private sealed record Section(string Name, ulong Va, byte[] Data, ulong Flags = 2,
        uint Kind = 1, uint Link = 0, ulong EntrySize = 0);
    internal static ElfImage Create(uint[]? words = null, byte[]? exceptionTable = null, ulong lsdaAddress = Lsda)
    {
        words ??= [0xA9BF7BFD,0x910003FD,0xD2800000,0xA8C17BFD,0xD65F03C0];
        byte[] code = new byte[128];
        for(int i=0;i<32;i++)Put32(code,i*4,0xD503201F);
        for(int i=0;i<words.Length;i++)Put32(code,i*4,words[i]);
        Put32(code,64,0xD65F03C0);
        byte[] frames = new byte[72];
        Put32(frames,0,28);
        new byte[]{1,(byte)'z',(byte)'P',(byte)'L',(byte)'R',0,1,0x7C,30,11,0x9C}.CopyTo(frames,8);
        Put64(frames,19,unchecked(Got-(Frame+19)));
        new byte[]{0x1C,0x1B,0x0C,31,0}.CopyTo(frames,27);
        Put32(frames,32,36);Put32(frames,36,36);
        Put32(frames,40,unchecked((uint)(Start-(Fde+8))));Put32(frames,44,(uint)(End-Start));
        frames[48]=8;Put64(frames,49,unchecked(lsdaAddress-(Fde+17)));
        new byte[]{0x44,0x0E,16,0x9E,2,0x9D,4,0x4C,0xDE,0xDD,0x0E,0,0,0,0}.CopyTo(frames,57);
        byte[] header = new byte[20];
        new byte[]{1,0x1B,3,0x3B}.CopyTo(header,0);
        Put32(header,4,unchecked((uint)(Frame-(Header+4))));Put32(header,8,1);
        Put32(header,12,unchecked((uint)(Start-Header)));Put32(header,16,unchecked((uint)(Fde-Header)));
        // Explicit unprotected [0,32), caught [32,36), unprotected [36,128).
        byte[] lsda = exceptionTable?.ToArray() ?? new byte[32];
        if (exceptionTable == null)
        {
            new byte[]{0xFF,0x9C,29,1,12,0,32,0,0,32,4,64,1,36,92,0,0,1,0}.CopyTo(lsda,0);
            Put64(lsda,24,0x100); // nonzero type-info entry; action 1 is a typed catch
        }
        byte[] names = Encoding.ASCII.GetBytes("\0__gxx_personality_v0\0");
        byte[] symbols = new byte[48];Put32(symbols,24,1);symbols[28]=0x12;
        byte[] rela = new byte[24];Put64(rela,0,Got);Put64(rela,8,(1UL<<32)|1025UL);
        var tags = new (ulong Key,ulong Value)[]{(5,0x3400),(10,(ulong)names.Length),(6,0x3500),(11,24),
            (7,0x3600),(8,24),(9,24),(0,0)};
        byte[] dynamic = new byte[tags.Length*16];
        for(int i=0;i<tags.Length;i++){Put64(dynamic,i*16,tags[i].Key);Put64(dynamic,i*16+8,tags[i].Value);}
        Section[] sections = [new(".text",Start,code,6),new(".eh_frame_hdr",Header,header),
            new(".eh_frame",Frame,frames),new(".gcc_except_table",lsdaAddress,lsda),new(".got",Got,new byte[8],3),
            new(".dynstr",0x3400,names,2,3),new(".dynsym",0x3500,symbols,2,11,6,24),
            new(".rela.dyn",0x3600,rela,2,4,7,24),new(".dynamic",0x3700,dynamic,3,6,6,16)];
        using var nameStream = new MemoryStream();nameStream.WriteByte(0);
        var offsets = new Dictionary<string,uint>();
        foreach(string name in sections.Select(s=>s.Name).Append(".shstrtab")) {
            offsets[name]=(uint)nameStream.Position;nameStream.Write(Encoding.ASCII.GetBytes(name));nameStream.WriteByte(0);
        }
        byte[] file = new byte[Math.Max(0x5000, checked((int)lsdaAddress + lsda.Length))];
        file[0]=0x7F;file[1]=(byte)'E';file[2]=(byte)'L';file[3]=(byte)'F';file[4]=2;file[5]=1;file[6]=1;
        Put16(file,16,3);Put16(file,18,183);Put32(file,20,1);Put64(file,32,64);Put64(file,40,0x4000);
        Put16(file,52,64);Put16(file,54,56);Put16(file,56,(ushort)(sections.Length+2));
        Put16(file,58,64);Put16(file,60,(ushort)(sections.Length+2));Put16(file,62,(ushort)(sections.Length+1));
        for(int i=0;i<sections.Length;i++){
            var s=sections[i];s.Data.CopyTo(file,(int)s.Va);
            Segment(file,64+i*56,1,(uint)(4|((s.Flags&1)!=0?2:0)|((s.Flags&4)!=0?1:0)),s.Va,(ulong)s.Data.Length);
            SectionHeader(file,0x4000+(i+1)*64,offsets[s.Name],s.Kind,s.Flags,s.Va,(ulong)s.Data.Length,s.Link,s.EntrySize);
        }
        Segment(file,64+sections.Length*56,0x6474E550,4,Header,(ulong)header.Length);
        Segment(file,64+(sections.Length+1)*56,2,6,0x3700,(ulong)dynamic.Length);
        nameStream.ToArray().CopyTo(file,0x3800);
        SectionHeader(file,0x4000+(sections.Length+1)*64,offsets[".shstrtab"],3,0,0x3800,(ulong)nameStream.Length,0,0);
        return (ElfImage)NativeImage.Load(file,"receiver-entry-fixture.so");
    }
    private static byte[] Memory(ElfImage image)=>(byte[])typeof(NativeImage).GetField("Memory",BindingFlags.Instance|BindingFlags.NonPublic)!.GetValue(image)!;
    private static ulong MemoryBase(ElfImage image)=>(ulong)typeof(NativeImage).GetField("MemoryBase",BindingFlags.Instance|BindingFlags.NonPublic)!.GetValue(image)!;
    internal static byte[] Snapshot(ElfImage image)=>Memory(image).ToArray();
    internal static void Byte(ElfImage image,ulong address,byte value)=>Memory(image)[(int)(address-MemoryBase(image))]=value;
    internal static void Word(ElfImage image,ulong address,uint value)=>BinaryPrimitives.WriteUInt32LittleEndian(Memory(image).AsSpan((int)(address-MemoryBase(image)),4),value);
    private static void Segment(byte[] b,int at,uint kind,uint flags,ulong va,ulong length){
        Put32(b,at,kind);Put32(b,at+4,flags);Put64(b,at+8,va);Put64(b,at+16,va);Put64(b,at+24,va);
        Put64(b,at+32,length);Put64(b,at+40,length);Put64(b,at+48,1);
    }
    private static void SectionHeader(byte[] b,int at,uint name,uint kind,ulong flags,ulong va,ulong length,uint link,ulong entrySize){
        Put32(b,at,name);Put32(b,at+4,kind);Put64(b,at+8,flags);Put64(b,at+16,va);Put64(b,at+24,va);
        Put64(b,at+32,length);Put32(b,at+40,link);Put64(b,at+48,1);Put64(b,at+56,entrySize);
    }
    private static void Put16(byte[] b,int at,ushort value)=>BinaryPrimitives.WriteUInt16LittleEndian(b.AsSpan(at,2),value);
    private static void Put32(byte[] b,int at,uint value)=>BinaryPrimitives.WriteUInt32LittleEndian(b.AsSpan(at,4),value);
    private static void Put64(byte[] b,int at,ulong value)=>BinaryPrimitives.WriteUInt64LittleEndian(b.AsSpan(at,8),value);
}
