using System.Buffers.Binary;
using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using Rewind.Binary;

// A real ELF/FDE fixture, parsed by NativeImage.Load. The complete public
// readers below contain the ordinary metadata/interface search and BLR, not
// placeholder code paired with an injected HIR/Contract cache entry.
internal sealed class ManagedReadRouteElf
{
    internal const ulong Completed = 0x2000, Result = 0x2400, Forwarder = 0x2800, StatusGetter = 0x2C00,
        Caller = 0x3000, Lookup = 0x5000, Observe = 0x5400, InterfaceSlot = 0x9000;
    internal const ulong Header = 0xA000, Frame = 0xB000;
    internal const ulong ClassSlot = InterfaceSlot + 8, ClassApi = 0x5800, ClassAlias = 0x5840, ClassCore = 0x5880;
    internal readonly ElfImage Image;
    internal readonly Dictionary<string, ulong> CallerLabels;
    internal readonly Dictionary<string, ulong> CompletedLabels;
    internal readonly Dictionary<ulong, ulong> Fdes = [];
    internal readonly string OriginalNativePins;

    internal ManagedReadRouteElf(bool status, int sourceRegister = 19, bool reverse = false, bool wideCount = true,
        bool joinTokenRead = false, bool classInitialization = false, bool directStatus = false,
        bool statusInitialization = false)
    {
        var methods = new Dictionary<ulong, uint[]>();
        methods[Completed] = Reader(Completed, completed: true, forwarder: false, wideCount, joinTokenRead, out var completedLabels, classInitialization);
        CompletedLabels = completedLabels;
        methods[Result] = Reader(Result, completed: false, forwarder: false, wideCount, joinTokenRead, out _);
        methods[Forwarder] = Reader(Forwarder, completed: false, forwarder: true, wideCount, joinTokenRead, out _);
        if (directStatus)
            methods[StatusGetter] = Reader(StatusGetter, completed: false, forwarder: false, wideCount, joinTokenRead,
                out _, statusInitialization, statusValue: true);
        methods[Caller] = CallerCode(status, sourceRegister, reverse, wideCount, joinTokenRead, out var labels,
            classInitialization && status && (!directStatus || !statusInitialization), directStatus); CallerLabels = labels;
        // The fixture explicitly registers the existing runtime entry contract.
        // Its opaque implementation is never used as a managed behavior oracle.
        methods[Lookup] = [0xD65F03C0]; methods[Observe] = [Add(0,1,5,false),0xD65F03C0];
        if (classInitialization)
        {
            // Complete synthetic API registration bodies. No native helper is
            // executed as the behavior oracle; the emitted comparison invokes
            // the real CLR RunClassConstructor and a throwing/effectful .cctor.
            methods[ClassApi] = [DirectBranch(ClassApi, ClassCore)];
            methods[ClassAlias] = [DirectBranch(ClassAlias, ClassCore)];
            methods[ClassCore] = [0xD503201F, 0xD65F03C0];
        }
        byte[] text = new byte[0x5000];
        for (int i = 0; i < text.Length; i += 4) U32(text, i, 0xD503201F);
        foreach (var (start, words) in methods)
            for (int i = 0; i < words.Length; i++) U32(text, checked((int)(start - 0x1000)) + i * 4, words[i]);
        var ranges = methods.OrderBy(p => p.Key).Select(p => (Start: p.Key, Size: (uint)p.Value.Length * 4)).ToArray();
        byte[] frames = new byte[24 + ranges.Length * 24], header = new byte[12 + ranges.Length * 8];
        new byte[] { 0x14,0,0,0,0,0,0,0,1,0x7A,0x52,0,1,0x7C,30,1,0x1B,0x0C,31,0,0,0,0,0 }.CopyTo(frames, 0);
        new byte[] { 1,0x1B,3,0x3B }.CopyTo(header, 0);
        U32(header, 4, unchecked((uint)(Frame - (Header + 4)))); U32(header, 8, (uint)ranges.Length);
        for (int i = 0; i < ranges.Length; i++)
        {
            int at = 24 + i * 24; ulong fde = Frame + (ulong)at; Fdes.Add(ranges[i].Start, fde);
            U32(frames, at, 20); U32(frames, at + 4, checked((uint)(fde + 4 - Frame)));
            U32(frames, at + 8, unchecked((uint)(ranges[i].Start - (fde + 8)))); U32(frames, at + 12, ranges[i].Size);
            U32(header, 12 + i * 8, unchecked((uint)(ranges[i].Start - Header)));
            U32(header, 16 + i * 8, unchecked((uint)(fde - Header)));
        }
        var sections = new List<(string Name, ulong Va, byte[] Data, ulong Flags, uint Kind, uint Link, ulong EntrySize)>
        { (".text",0x1000,text,6,1,0,0), (".data",InterfaceSlot,new byte[classInitialization ? 16 : 8],3,1,0,0),
          (".eh_frame_hdr",Header,header,2,1,0,0), (".eh_frame",Frame,frames,2,1,0,0) };
        if (classInitialization)
        {
            byte[] strings=Encoding.ASCII.GetBytes("\0il2cpp_runtime_class_init\0"), symbols=new byte[48];
            U32(symbols,24,1);symbols[28]=0x12;U16(symbols,30,1);U64(symbols,32,ClassApi);U64(symbols,40,4);
            sections.Add((".dynstr",0x9200,strings,2,3,0,0));
            sections.Add((".dynsym",0x9300,symbols,2,11,5,24));
            byte[] dynamic=new byte[80];
            U64(dynamic,0,5);U64(dynamic,8,0x9200); // DT_STRTAB
            U64(dynamic,16,10);U64(dynamic,24,(ulong)strings.Length); // DT_STRSZ
            U64(dynamic,32,6);U64(dynamic,40,0x9300); // DT_SYMTAB
            U64(dynamic,48,11);U64(dynamic,56,24); // DT_SYMENT, followed by DT_NULL
            sections.Add((".dynamic",0x9400,dynamic,2,6,5,16));
        }
        byte[] file = new byte[0xE000]; var names = new List<byte> { 0 }; var offsets = new Dictionary<string,uint>();
        foreach (string name in sections.Select(s => s.Name).Append(".shstrtab"))
        { offsets[name] = (uint)names.Count; names.AddRange(Encoding.ASCII.GetBytes(name)); names.Add(0); }
        file[0]=0x7F;file[1]=(byte)'E';file[2]=(byte)'L';file[3]=(byte)'F';file[4]=2;file[5]=1;file[6]=1;
        U16(file,16,3);U16(file,18,183);U32(file,20,1);U64(file,32,64);U64(file,40,0xD000);
        U16(file,52,64);U16(file,54,56);U16(file,56,(ushort)(sections.Count+1+(classInitialization?1:0)));U16(file,58,64);
        U16(file,60,(ushort)(sections.Count+2));U16(file,62,(ushort)(sections.Count+1));
        for (int i = 0; i < sections.Count; i++)
        {
            var s = sections[i]; s.Data.CopyTo(file, (int)s.Va);
            Segment(file,64+i*56,1,(uint)(4|((s.Flags&1)!=0?2:0)|((s.Flags&4)!=0?1:0)),s.Va,(ulong)s.Data.Length);
            Section(file,0xD000+(i+1)*64,offsets[s.Name],s.Kind,s.Flags,s.Va,(ulong)s.Data.Length);
            U32(file,0xD000+(i+1)*64+40,s.Link);U64(file,0xD000+(i+1)*64+56,s.EntrySize);
        }
        Segment(file,64+sections.Count*56,0x6474E550,4,Header,(ulong)header.Length);
        if(classInitialization)Segment(file,64+(sections.Count+1)*56,2,4,0x9400,80); // PT_DYNAMIC
        names.ToArray().CopyTo(file,0xC000); Section(file,0xD000+(sections.Count+1)*64,offsets[".shstrtab"],3,0,0xC000,(ulong)names.Count);
        OriginalNativePins=JsonSerializer.Serialize(new {
            image_sha256=Convert.ToHexString(SHA256.HashData(file)).ToLowerInvariant(),
            image_bytes=file.Length,
            methods=methods.OrderBy(p=>p.Key).Select(p=>{
                byte[] code=new byte[p.Value.Length*4];
                for(int i=0;i<p.Value.Length;i++)U32(code,i*4,p.Value[i]);
                return new {start=$"0x{p.Key:X}",bytes=code.Length,fde=$"0x{Fdes[p.Key]:X}",
                    sha256=Convert.ToHexString(SHA256.HashData(code)).ToLowerInvariant(),
                    words=p.Value.Select((word,i)=>new {pc=$"0x{p.Key+(ulong)i*4:X}",word=$"0x{word:X8}"})};
            })
        });
        Image = (ElfImage)NativeImage.Load(file, "original-public-read-routes.so");
    }

    private static uint[] Reader(ulong root, bool completed, bool forwarder, bool wideCount, bool joinTokenRead,
        out Dictionary<string,ulong> labels, bool classInitialization = false, bool statusValue = false)
    {
        var a = new Code(root); Prologue(a, 64);
        a.Add(Move(20,0));
        if (classInitialization) Initialize(a);
        if (forwarder) { a.Add(Move(19,0)); a.Add(Move(21,1,false)); }
        else { a.Add(Load(19,20,0,8)); a.Branch("null",19,true,false); }
        Search(a, completed || statusValue ? 0 : 2, forwarder, wideCount:wideCount, joinTokenRead:joinTokenRead);
        if (completed) { a.Add(0x7100001F); a.Add(0x1A9F07E0); }
        a.Jump("end");
        if (!forwarder) { a.Label("null"); if (completed || statusValue) a.Add(Constant(0,1)); }
        a.Label("end"); Epilogue(a,64); labels=a.Labels; return a.Finish();
    }

    private static uint[] CallerCode(bool status, int sourceRegister, bool reverse, bool wideCount, bool joinTokenRead,
        out Dictionary<string,ulong> labels, bool classInitialization = false, bool directStatus = false)
    {
        var a = new Code(Caller); Prologue(a,128);
        a.Add(Pair(false,0,1,31,0)); a.Add(Move(21,2,false)); a.Add(Move(22,3,false));
        a.Add(Add(20,31,0)); a.Add(Move(0,20)); a.Add(Move(1,21,false)); a.Add(Constant(2,0)); a.Call(Observe);
        a.Add(Move(21,0,false)); // one actual nontrivial producer, used on both copies and the resume path
        a.Branch("resume",22,false,true);
        a.Label("guard"); if (classInitialization) Initialize(a);
        a.Label("source-read");
        if (directStatus)
        {
            // The public inner getter is a real original native BL target. Its
            // receiver is the value field at byte zero of the typed wrapper;
            // the Builder must recover that field address without a HIR rewrite.
            a.Add(Move(0,20)); a.Add(Constant(1,0));
            a.Label("direct-status-call"); a.Call(StatusGetter);
        }
        else
        {
            a.Add(Load(sourceRegister,20,0,8));
            if (reverse) { a.Branch("used",sourceRegister,true,true); a.Jump("null"); }
            else a.Branch("null",sourceRegister,true,false);
            a.Label("used"); Search(a,status ? 0 : 2,false,sourceRegister,wideCount,joinTokenRead);
        }
        if (status)
        {
            if (reverse) { a.Branch("complete",0,false,true); a.Jump("pending"); }
            else a.Branch("pending",0,false,false);
        }
        a.Label("complete"); if (status) a.Add(Move(23,21,false)); a.Jump("join");
        a.Label("null"); if (status) a.Add(Move(23,21,false)); a.Jump("join");
        if (status) { a.Label("pending"); a.Add(Constant(23,91)); a.Jump("join"); }
        a.Label("resume"); a.Add(Add(23,21,1,false)); a.Jump(status ? "join" : "return");
        a.Label("join"); if (!status) a.Add(Move(23,21,false));
        a.Label("return"); a.Add(Move(0,23,false)); Epilogue(a,128);
        labels = a.Labels; return a.Finish();
    }

    private static void Initialize(Code a)
    {
        a.Add(Adrp(a.Pc,ClassSlot,0));a.Add(Load(0,0,8,8));
        a.Label("class-init-flag");a.Add(Load(8,0,224,4));
        a.Branch("class-initialized",8,false,true);
        a.Label("class-init-call");a.Call(ClassAlias);a.Label("class-initialized");
    }
    private static uint DirectBranch(ulong pc,ulong target)=>0x14000000u|
        (unchecked((uint)(((long)target-(long)pc)/4))&0x03FFFFFF);

    private static void Search(Code a, int slot, bool savedToken, int sourceRegister=19, bool wideCount=true,
        bool joinTokenRead=false)
    {
        string prefix = "lookup" + a.Pc.ToString("X");
        a.Label(prefix+"klass"); a.Add(Load(8,sourceRegister,0,8));
        // Original B9/BA and the saved 1A65 inlining read the token after the
        // class read, before count/search/helper, into a callee-saved W register.
        // W22 is free after the caller's resume branch; W21 still owns its seed.
        // This is fixture native input, not permission to move a production read.
        if (!savedToken&&!joinTokenRead) { a.Label(prefix+"token"); a.Add(Load(22,20,8,2)); }
        a.Add(Adrp(a.Pc,InterfaceSlot,1)); a.Add(Load(1,1,0,8));
        // Preserve both native count widths. W-only consumers make narrowing
        // create a second ZExt of this same LDRH at the Phi edge; R4 exposed the
        // strict count/zero-guard identity gap. That original W form remains a
        // full CoreBody/consumer/CLR regression, alongside the X form. LDRH
        // starts at 0..65535 and only a nonzero count is decremented, so neither
        // variant wraps; both retain the complete search and its effects.
        a.Label(prefix+"count"); a.Add(Load(9,8,0x12E,2)); a.Branch(prefix+"slow",9,wideCount,false);
        a.Add(Load(10,8,0xB0,8)); a.Add(Add(10,10,8));
        a.Label(prefix+"loop"); a.Add(0xF85F814Bu); // ldur x11,[x10,#-8]
        a.Add(0xEB01017Fu); a.Condition(prefix+"fast",0);
        a.Add(wideCount?0xD1000529u:0x51000529u); a.Add(Add(10,10,16)); a.Branch(prefix+"loop",9,wideCount,true);
        a.Label(prefix+"slow"); a.Add(Move(0,sourceRegister)); a.Add(Constant(2,slot));
        a.Label(prefix+"helper"); a.Call(Lookup); a.Jump(prefix+"invoke");
        a.Label(prefix+"fast"); a.Add(Load(9,10,0,4)); a.Add(0x93407D29u);
        a.Add(0x8B091100u); a.Add(Add(0,0,0x138+slot*16));
        a.Label(prefix+"invoke"); a.Add(Load(8,0,0,8)); a.Add(Load(2,0,8,8));
        if (!savedToken&&joinTokenRead)
        { a.Label(prefix+"token"); a.Add(Load(1,20,8,2,signed:true)); } // retain the rejected R5 native input exactly
        else a.Add(Move(1,savedToken?21:22,false));
        a.Add(Move(0,sourceRegister)); a.Label(prefix+"dispatch"); a.Add(0xD63F0100u);
    }

    private static void Prologue(Code a,int size)
    {
        a.Add(0xD10003FFu | (uint)size<<10);
        int save=size-64; a.Add(Pair(false,19,20,31,save));a.Add(Pair(false,21,22,31,save+16));
        a.Add(Pair(false,23,24,31,save+32));a.Add(Store(30,31,save+48));
    }
    private static void Epilogue(Code a,int size)
    {
        int save=size-64;a.Add(Load(30,31,save+48,8));a.Add(Pair(true,23,24,31,save+32));
        a.Add(Pair(true,21,22,31,save+16));a.Add(Pair(true,19,20,31,save));a.Add(Add(31,31,size));a.Add(0xD65F03C0u);
    }
    private static uint Move(int to,int from,bool wide=true) => (wide?0xAA0003E0u:0x2A0003E0u)|(uint)from<<16|(uint)to;
    private static uint Constant(int to,int value) => 0x52800000u | (uint)value<<5 | (uint)to;
    private static uint Add(int to,int from,int value,bool wide=true) => (wide?0x91000000u:0x11000000u)|(uint)value<<10|(uint)from<<5|(uint)to;
    private static uint Load(int to,int from,int offset,int width,bool signed=false) =>
        (width==8?0xF9400000u:width==4?0xB9400000u:signed?0x79C00000u:0x79400000u)|
        (uint)(offset/width)<<10|(uint)from<<5|(uint)to;
    private static uint Store(int value,int from,int offset) => 0xF9000000u|(uint)(offset/8)<<10|(uint)from<<5|(uint)value;
    private static uint Pair(bool load,int first,int second,int from,int offset) => (load?0xA9400000u:0xA9000000u)|
        (uint)(offset/8)<<15|(uint)second<<10|(uint)from<<5|(uint)first;
    private static uint Adrp(ulong pc,ulong target,int register)
    { long pages=((long)(target&~4095UL)-(long)(pc&~4095UL))>>12;return 0x90000000u|((uint)pages&3)<<29|(((uint)pages>>2)&0x7FFFF)<<5|(uint)register; }

    private sealed class Code(ulong start)
    {
        private readonly List<uint> _words=[];
        private readonly List<(int At,string Label,uint Opcode,int Shift,uint Mask)> _fixups=[];
        internal readonly Dictionary<string,ulong> Labels=[];
        internal ulong Pc=>start+(ulong)_words.Count*4;
        internal void Add(uint word)=>_words.Add(word);
        internal void Label(string name)=>Labels.Add(name,Pc);
        internal void Jump(string target) { _fixups.Add((_words.Count,target,0x14000000u,0,0x03FFFFFF));Add(0); }
        internal void Branch(string target,int register,bool wide,bool nonzero)
        { _fixups.Add((_words.Count,target,(wide?0xB4000000u:0x34000000u)|(nonzero?0x01000000u:0)|(uint)register,5,0x7FFFF));Add(0); }
        internal void Condition(string target,int condition)
        { _fixups.Add((_words.Count,target,0x54000000u|(uint)condition,5,0x7FFFF));Add(0); }
        internal void Call(ulong target)=>Add(0x94000000u|(unchecked((uint)(((long)target-(long)Pc)/4))&0x03FFFFFF));
        internal uint[] Finish()
        {
            foreach (var f in _fixups)
            { ulong at=start+(ulong)f.At*4;_words[f.At]=f.Opcode|((unchecked((uint)(((long)Labels[f.Label]-(long)at)/4))&f.Mask)<<f.Shift); }
            return _words.ToArray();
        }
    }

    internal void Word(ulong at,uint value)
    {
        const BindingFlags hidden=BindingFlags.Instance|BindingFlags.NonPublic;
        byte[] memory=(byte[])typeof(NativeImage).GetField("Memory",hidden)!.GetValue(Image)!;
        ulong root=(ulong)typeof(NativeImage).GetField("MemoryBase",hidden)!.GetValue(Image)!;U32(memory,checked((int)(at-root)),value);
    }
    private static void Segment(byte[] b,int at,uint kind,uint flags,ulong address,ulong size)
    { U32(b,at,kind);U32(b,at+4,flags);U64(b,at+8,address);U64(b,at+16,address);U64(b,at+24,address);U64(b,at+32,size);U64(b,at+40,size);U64(b,at+48,1); }
    private static void Section(byte[] b,int at,uint name,uint kind,ulong flags,ulong address,ulong size)
    { U32(b,at,name);U32(b,at+4,kind);U64(b,at+8,flags);U64(b,at+16,address);U64(b,at+24,address);U64(b,at+32,size);U64(b,at+48,1); }
    private static void U16(byte[] b,int at,ushort value)=>BinaryPrimitives.WriteUInt16LittleEndian(b.AsSpan(at,2),value);
    private static void U32(byte[] b,int at,uint value)=>BinaryPrimitives.WriteUInt32LittleEndian(b.AsSpan(at,4),value);
    private static void U64(byte[] b,int at,ulong value)=>BinaryPrimitives.WriteUInt64LittleEndian(b.AsSpan(at,8),value);
}
