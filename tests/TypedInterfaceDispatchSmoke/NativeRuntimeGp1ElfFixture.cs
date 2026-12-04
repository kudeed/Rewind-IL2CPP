using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using Rewind.Binary;

// Original complete cleanup/runtime bodies in a parsed ELF. Only direct BL
// destinations and the three known tail thunks are relocated. Tests do not seed
// FunctionTable, imports, exports or exception caches, and execute no native code.
internal sealed class NativeRuntimeGp1ElfFixture
{
    internal const ulong Root=0x8000, NullThrow=0x9000, Pending=0x9100, Implementation=0x9200;
    internal const ulong AllocateBody=0x9300, ThrowBody=0x9400, ClassThunk=0x9500, ClassBody=0x9600;
    internal const ulong ThreadThunk=0x9B00, ThreadAlias=0x9C00, MethodBody=0x9D00, HandleBody=0x9E00;
    internal const ulong BeginBody=0xA000, TerminateBody=0xA100;
    internal const ulong Plt=0x12000, AllocatePlt=Plt+32, ThrowPlt=Plt+48, BeginPlt=Plt+64;
    internal const ulong TerminatePlt=Plt+80, ThreadPlt=Plt+96;
    internal const ulong Header=0x13000, Frame=0x14000, Lsda=0x15000;
    internal const ulong Symbols=0x16000, Strings=0x16100, Dynamic=0x16200, Relocs=0x16300;
    internal const ulong Got=0x16400, OtherRelocs=0x16500, Personality=0x16600, TypeInfo=0x16700;
    internal const string AllocateName="__cxa_allocate_exception", ThrowName="__cxa_throw";
    internal const string BeginName="__cxa_begin_catch", TerminateName="_ZSt9terminatev", ThreadName="pthread_self";
    internal readonly ElfImage Image;
    internal readonly Dictionary<ulong,ulong> Fdes=[];
    internal readonly Dictionary<string,ulong> SymbolRows=[];
    internal readonly Dictionary<string,ulong> NameAddresses=[];
    internal readonly bool NoReturn;
    internal readonly uint RootSize;
    internal static readonly (string Name,ulong Original,string Hex)[] Profiles=
    [
        ("0x1C54D8C",0x1C54D8C,"fe57bea9f44f01a9080440f9f30300aa080140b9280cf836680a40f9080140f9680c00b41fe50139358101f009814239b55e42f969020034a00240f9142940f909e040b949000035be620b94e00314aae1031faa290dab9440010036680a40f9080140f9480a00b4002940f9000a00b40189502d008140bde1031faa5922ab94680a40f9080140f9280900b41f810239a00240f9142940f909e040b949000035a8620b94e00314aae1031faa130dab9480010036680a40f9080140f9880700b4002940f9400700b4e1031faa29f3aa94e00600b4e1031f2ae2031faa65ffaa94a00240f9680a40f909e040b9140140f94900003593620b94e00314aae1031faafe0cab94a0040036680a40f9000140f9e00400b4afef1194680e40f9080140f9001540f9400400b4dbf21194e1031faa20431294680e40f9080140f9084140b91f00086bad020054680a40f9080140f9e80200b4002540f9a00200b4e1031faa55ffaa94a0010036680a40f9080140f9e80100b4002540f9a00100b4e1031faa0dffaa94688101d0089d42f9e2031faa010140f94a5a1294600240f9a00000b5f44f41a9fe57c2a8c0035fd6ad620b94aa620b94"),
        ("0x1C550D0",0x1C550D0,"fe0f1ef8f44f01a9080440f9f30300aa080140b94804f836680a40f9080140f9880400b41f050139298101d0295d42f9140d40f9200140f909e040b949000035ef610b94e00314aae1031faa5a0cab9460020036680a40f9080140f9a80200b4000d40f9600200b4e1031faa54e98c9460010036680a40f9080140f9a80100b4000d40f9600100b44a0e1294680a40f9000140f9e00000b4ef121294600240f9a00000b5f44f41a9fe0742f8c0035fd61b620b9418620b94"),
        ("0x1C5524C",0x1C5524C,"fe5fbda9f65701a9f44f02a9080440f9f30300aa080140b9a807f836378101d0680a40f9f75e42f9080140f9e00240f9141d40f909e040b94900003591610b94e00314aae1031faafc0bab9400030036682641a96a8101b0080140f94a1146f9360140f9141d40f9400140f9ca610b94688101b0081d46f9e10316aae3031faaf50300aa020140f966357194f40400b4688101b0080d46f9e00314aae20315aae3031faa010140f927448994e00240f9680e40f909e040b9140140f94900003570610b94e00314aae1031faadb0bab94e0010036680e40f9000140f9600200b4e1031faaf3f1aa94e80240f9f40300aa09e140b969000035e00308aa61610b94e00314aae1031faa640eab94600240f9a00000b5f44f42a9f65741a9fe5fc3a8c0035fd69d610b949e610b94"),
        ("0x1C553B4",0x1C553B4,"fe57bea9f44f01a9080440f9f30300aa080140b9280bf836288101d0085d42f9000140f9680a40f909e040b9140140f94900003539610b94e00314aae1031faaa40bab94a0090036680a40f9080140f9080a00b4690e40f90a8140b9290140f9293140b93f010a6b81080054001540f91ff50139c2561294680a40f9080140f9880800b4690e40f90a0480520b058052081540f9290140f9758101b0298140393f01007169018a9a6a6a69f86b8101b06b8d46f9480100f9b55a46f96a1a40f96801959a080140f9480100f9686a69f8691e40f9080140f9280100f9682240f91f0100f969a243a96a1a40f9020140f9200140f9410140f995571294680a40f9080140f9680400b4001140f9200400b4680e40f9e2031faa080140f901814039cafdaa94680e40f9080140f90981403949020034298101f0292140f914a10091200140f909e040b949000035f3600b94e00314aae1031faae6a98294e0000037680a40f9080140f9480100b4001540f9a10240f9c8581294600240f9800000b5f44f41a9fe57c2a8c0035fd629610b942a610b94"),
        ("0x1C55570",0x1C55570,"fe0f1ef8f44f01a9080440f9f30300aa080140b9a808f836288101d0085d42f9000140f9680a40f909e040b9140140f949000035ca600b94e00314aae1031faa350bab9420070036680a40f9080140f9880700b4690e40f90b8940b9290140f92a3140b95f010b6b010600541f110239201540f9600600b4e1031faad1feaa9468810190083147f9f40300aa080140f9e00308aa06103b94400500b4e1031faa04f11194800100b4681240f9000100f9e80313aa098d42f8340100f9691240f9290140f9e90300b4299140392901005207000014681a40f9e9031f2a1f0100f9e80313aa0a8d43f8540100f96a2240f9490100b9080140f9692640f9080140f9280100f9682640f9000140f9a00100b4682240f9e2031faa080140b91f010071e1079f1a5afdaa94600240f9800000b5f44f41a9fe0742f8c0035fd6ce600b94cf600b94"),
        ("0x1C5583C",0x1C5583C,"fe57bea9f44f01a9080440f9f30300aa080140b9a804f836680a40f9080140f9080500b42a8101d0690e40f94a5d42f9142140f9290140f9400140f9351940f908e040b94800003512600b94e00314aae10315aae2031faa5cffaa9460020036680a40f9000140f9c00200b41f0c04f8e1031faa925f0b94680e40f9080140f9001540f9e00100b4021940f9688101d0698101d008f541f929c941f9010140f9230140f90b1a2794600240f9800000b5f44f41a9fe57c2a8c0035fd63b600b943c600b94"),
        ("0x1C56D38",0x1C56D38,"fe0f1ef8f44f01a9080440f9f30300aa080140b94806f836748101d094e643f9800240f908e040b968000035da5a0b94800240f9680a40f9080140f9a80500b4095c40f90a0140f9e00308aa340140f9498557a920013fd6d40400b4688101d0089540f9e103002ae00314aa020140f966fe7094680e40f91f0100f9680a40f9000140f9600300b4080040f9098557a920013fd6680e40f9000100b9691240f9290140f929c1403909110039498101b029d143f9140140f9200140f909e040b949000035b45a0b9488810190080544f9e00314aa010140f97b5a2a94600240f9a00000b5f44f41a9fe0742f8c0035fd6f15a0b94ee5a0b94"),
        ("0x1C57684",0x1C57684,"fe0f1ef8f44f01a9080440f9f30300aa080140b96803f836680a40f9080140f9a80300b429810190295d42f9141940f9200140f909e040b94900003583580b94e00314aae1031faaee02ab9420010036680a40f9080140f9e80100b4001940f9a00100b4e1031f2ae2031faaae388994680a40f9080140f9e80000b41fe10039600240f9a00000b5f44f41a9fe0742f8c0035fd6b5580b94b2580b94"),
        ("0x1C57734",0x1C57734,"fe0f1ef8f44f01a9080440f9f30300aa080140b94804f836680a40f9080140f9880400b429810190295d42f9141140f9200140f909e040b94900003557580b94e00314aae1031faac202ab9400020036680a40f9080140f9c80200b4012540f9610100b4001140f9400200b4e2031faa016a8a94680a40f9000140f9a00100b41f8c04f8e1031faacf570b94680a40f9080140f9e80000b41f010139600240f9a00000b5f44f41a9fe0742f8c0035fd682580b947f580b94"),
        ("0x1C590F4",0x1C590F4,"fe0f1ef8f44f01a9080440f9f30300aa080140b92804f836680a40f9080140f9081140f9480400b41fe50039680e40f9080140f9c80300b41f210139098101d0295d42f9140d40f9200140f909e040b949000035e1510b94e00314aae1031faa4cfcaa94a0010036680e40f9080140f9e80100b4000d40f9a00100b4e1031faa46d98c94a0000036680e40f9000140f9e00000b4400d1994600240f9a00000b5f44f41a9fe0742f8c0035fd613520b9410520b94"),
        ("0x1C59BCC",0x1C59BCC,"fe5fbda9f65701a9f44f02a9080440f9f30300aa080140b9a80af836680a40f9080140f9081540f9e80a00b4178101d0f75e42f9141940f9e00240f909e040b9490000352f4f0b94e00314aae1031faae2031faa75ebaa94c0020036680a40f9080140f9151540f9f50800b4288101d0b41a40f9086942f9000140f9664f0b94a8810190089141f9e10315aae3031faaf60300aa020140f902237194540700b4e00314aae10316aae2031faacc608a94680a40f9080140f9081540f9480600b4e00240f9141940f909e040b9490000350c4f0b94e00314aae1031faae2031faa52ebaa9480010036680a40f9080140f9081540f9880400b4001940f9400400b4288101d0087144f9e2031faa010140f9bf5f8a94680a40f9e00240f9080140f909e040b9141940f949000035f54e0b94e00314aae1031faae2031faa3bebaa9460010036680a40f9e00240f9080140f909e040b9141940f949000035e94e0b94e00314aae1031faaecfbaa94600240f9c00000b5f44f42a9f65741a9fe5fc3a8c0035fd6274f0b94244f0b94"),
        ("0x1C51BF8",0x1C51BF8,"fe0f1ff819f7b59428f7b594"),
    ];
    internal const string OriginalClass="ff0302d1fe6704a9f85f05a9f65706a9f44f07a9f60300aac80e4eb8e8000034f44f47a9f65746a9f85f45a9fe6744a9ff030291c0035fd6f30300aaaffbff97989201d0085344f9949201d094822191979201d01f0008ebc01b0054f50300aae9031f2a88fe5f881f01096bc100005429050011897e0a888a0000352a008052030000145f3f03d5ea031f2a1f09007160000054e903082a6afeff3448010034590080524100805202008012e00314aa823e009488fe5f88997e0988c9ffff3528ffff35155304f928008052e8aa08b928008052c9fe5f883f05007161030054c8fe098889ffff35bf3b03d5e8aa48b9080500716bf9ff5421170054889201d0088122911f0100f91f0900b9887e5f889ffe0988c9ffff351f09007121f8ff54f44f47a9f65746a9f85f45a9fe6744a9809201d00080219121008052e2031f2aff030291733e00145f3f03d5bf3b03d5787203912800805209ff5f883f050071e103005408ff098889ffff35bf3b03d5e8aa48b9080500710b02005481130054889201d0088122911f0100f91f0900b9887e5f889ffe0988c9ffff351f090071c1000054809201d00080219121008052e2031f2a573e0094d9ddfe9769a2039128fd5fc81f0100eb610a005420fd0ac88affff3529008052510000145f3f03d5bf3b03d575a20391cdddfe97bffe5fc8a0fe08c8c8ffff35bf3b03d5280080521fff5f8808ff0988c9ffff35bf3b03d5e8aa48b9080500710b020054410e0054889201d0088122911f0100f91f0900b9887e5f889ffe0988c9ffff351f090071c1000054809201d00080219121008052e2031f2a2f3e0094e00313aaff1f00f942fffd97a00000b4e3e30091e1031faae2031faa81060094bffe5fc8bffe08c8c8ffff35bf3b03d5e81f40f9080600b460820091e8230091e1031f2af4230091a2eefe97e8234039e90f40f98a0240b21f0100724101899ae06dff9000843f91e8830091969cfe97e823403968000036e00f40f98bb2a994e8834039e90743a9ea8300914a0140b21f0100724001899a448cfe97e10300aae00313aabdf6fd97e8834039e8020036e01b40f97db2a994140000145f3f03d5e9031f2a3f010071bf3b03d50810889a1f0100eba0e7ff5428008052c9fe5f883f050071c1010054c8fe098889ffff350500001428008052dffe5f88c8fe0988c9ffff35bf3b03d560da40b9e0e5ff345542ff97e1031faa3389fe975f3f03d5bf3b03d5746203913500805288fe5f88080200359ffe0888a8ffff35bf3b03d520008052e1031f2a5dddfe97c8fe5f881f05007181000054d5fe088888ffff35e9ffff175f3f03d5bf3b03d5f0ffff175f3f03d5e4ffff17e8aa48b9080500113dffff17e8aa08b910ffff17e8aa08b99cffff17e8aa08b972ffff17e8234039f30300aa08010036e00f40f905000014e8834039f30300aa68000036e01b40f93ab2a994e00313aa62bc0194";
    internal const string OriginalHandle="fe0f1bf8fa6701a9f85f02a9f65703a9f44f04a908080012180500511f0f007169000054f4031faa53000014f403002a177c035382b80094199401b0288346f9139401b073023391169401b01f0008eb400a0054f50300aae9031f2a68fe5f881f01096bc100005429050011697e0a888a0000352a008052030000145f3f03d5ea031f2a1f09007160000054e903082a6afeff34480100345a0080524100805202008012e00313aa55fb009468fe5f887a7e0988c9ffff3528ffff35358306f928008052c982019029012f912a15188b4a1140b9c80a0db9ff020a6b820200540aeb7bd32a696af88b7e08534a596bb84a25d71aca0100362915188b2a514039290540f95f050071214d378b280400540000009000002091ae50fe97c80a4db91f0400b1f403809a02000014f4031faa080500710b02005461030054089401b0080134911f0100f91f0900b9687e5f887ffe0988c9ffff351f090071c1000054009401b00000339121008052e2031f2a39fb0094e00314aaf44f44a9f65743a9f85f42a9fa6741a9fe0745f8c0035fd6340040f9e7ffff17c80a4db908050011c9ffff17c80a0db9f3ffff17";
    internal const string OriginalMethod="08d8443968001037e0031faac0035fd6c172ffd0212031910200801203008152e4031faa75f6ff17";
    internal const string OriginalBegin="3f2303d5fd7bbea9f44f01a9fd030091140040f9f30300aad05ca894686585d268e8a8f2c889c9f26808e0f21f2154eb688201d10102005469825db83f0100712955895a2905001169821db8090040f93f0108eb6000005469021df8080000f9080840b908050051080800b960825ff805000014090040f9e90000b5080000f960820091f44f41a9fd7bc2a8bf2303d5c0035fd62154a894ac5ca894";
    internal const string OriginalTerminate="3f2303d5fe4fbfa9755aa894600000b4130040f9b30000b5a86901f008dd44f900fddfc81b0000946082019104fdff9740ff0736601640f916000094a25af297a15af297";

    internal NativeRuntimeGp1ElfFixture(int profile=0)
    {
        var chosen=Profiles[profile]; NoReturn=chosen.Original==0x1C51BF8;
        byte[] file=new byte[0x19000],code=new byte[0x11000],plt=new byte[112];
        for(int i=0;i<code.Length;i+=4) Put32(code,i,0xD503201F);
        void Code(ulong at,uint word)=>Put32(code,checked((int)(at-0x1000)),word);
        var effects=new Dictionary<ulong,ulong>();
        var known=new Dictionary<ulong,ulong>
        {
            [0x1F2D8CC]=ClassThunk,[0x1F620D8]=ThreadThunk,[0x1F1AAFC]=ThreadAlias,
            [0x1EE3148]=MethodBody,[0x1F33E9C]=HandleBody,
            [0x1F2D9EC]=NullThrow,[0x1F2D9E4]=Pending,
            [0x49CF860]=BeginPlt,[0x49CF8A0]=TerminatePlt
        };
        ulong Mapped(ulong original)
        {
            if(known.TryGetValue(original,out ulong at))return at;
            if(!effects.TryGetValue(original,out at)){at=0xB000+(ulong)effects.Count*16;effects.Add(original,at);}
            return at;
        }
        void Copy(ulong original,ulong at,string hex)
        {
            byte[] bytes=Convert.FromHexString(hex);
            for(int i=0;i<bytes.Length;i+=4)
            {
                uint word=BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(i));
                if((word&0xFC000000)==0x94000000)
                {
                    long delta=((long)(word&0x03FFFFFF)<<38)>>36;
                    ulong target=checked((ulong)((long)original+i+delta));
                    word=Bl(at+(ulong)i,Mapped(target));
                }
                Code(at+(ulong)i,word);
            }
        }
        byte[] root=Convert.FromHexString(chosen.Hex);RootSize=checked((uint)root.Length);
        Copy(chosen.Original,Root,chosen.Hex);
        Copy(0x1F631E0,ClassBody,OriginalClass);Copy(0x1F33E9C,HandleBody,OriginalHandle);
        Copy(0x1EE3148,MethodBody,OriginalMethod);Copy(0x1FBA788,BeginBody,OriginalBegin);
        Copy(0x1FBB134,TerminateBody,OriginalTerminate);
        Code(ClassThunk,B(ClassThunk,ClassBody));Code(ThreadThunk,B(ThreadThunk,ThreadPlt));
        Code(ThreadAlias,B(ThreadAlias,ThreadThunk));
        foreach(ulong at in effects.Values.Prepend(Fixture.StageAddress))Code(at,0xD65F03C0);
        Code(NullThrow,0xD4200000);Code(Pending,0xF81F0FFE);Code(Pending+4,Bl(Pending+4,Implementation));
        uint[] wrapper=[0xA9BF4FFE,0xAA0003F3,0x52800100,Bl(Implementation+12,AllocatePlt),
            Adrp(Implementation+16,TypeInfo,1),0x91000021u|(uint)((TypeInfo&0xFFF)<<10),
            0xAA1F03E2,0xF9000013,Bl(Implementation+32,ThrowPlt)];
        for(int i=0;i<wrapper.Length;i++)Code(Implementation+(ulong)i*4,wrapper[i]);
        Code(AllocateBody,0xAA1F03E1);Code(AllocateBody+4,0xD503201F);
        Code(AllocateBody+8,0xD503201F);Code(AllocateBody+12,0xD65F03C0);Code(ThrowBody,0xD4200000);
        for(int i=0;i<5;i++)
        {
            ulong at=Plt+32+(ulong)i*16,slot=Got+(ulong)i*8;int offset=32+i*16;
            Put32(plt,offset,Adrp(at,slot,16));Put32(plt,offset+4,0xF9400211u|(uint)(((slot&0xFFF)/8)<<10));
            Put32(plt,offset+8,0x91000210u|(uint)((slot&0xFFF)<<10));Put32(plt,offset+12,0xD61F0220);
        }
        var ranges=new List<(ulong Start,uint Size)>
        {
            (Fixture.StageAddress,4),(Root,RootSize),(NullThrow,4),(Pending,8),(Implementation,36),
            (AllocateBody,16),(ThrowBody,4),(ClassThunk,4),(ClassBody,1060),(ThreadThunk,4),
            (ThreadAlias,4),(MethodBody,40),(HandleBody,428),(BeginBody,156),(TerminateBody,68),
            (0x10000,0x600)
        };
        ranges.AddRange(effects.Values.Select(at=>(at,4U)));ranges.Sort((a,b)=>a.Start.CompareTo(b.Start));
        var lsdaAt=new Dictionary<ulong,ulong>{{ClassBody,Lsda},{AllocateBody,Lsda+0x40},{BeginBody,Lsda+0x80},{TerminateBody,Lsda+0xC0}};
        byte[] frames=new byte[56+ranges.Sum(r=>lsdaAt.ContainsKey(r.Start)?32:24)];
        new byte[]{0x14,0,0,0,0,0,0,0,1,0x7A,0x52,0,1,0x7C,30,1,0x1B,0x0C,31,0,0,0,0,0}.CopyTo(frames,0);
        Put32(frames,24,28);new byte[]{1,0x7A,0x50,0x4C,0x52,0,1,0x7C,30,11,0x9C}.CopyTo(frames,32);
        Put64(frames,43,unchecked(Personality-(Frame+43)));new byte[]{0x1C,0x1B,0x0C,31,0}.CopyTo(frames,51);
        byte[] header=new byte[12+ranges.Count*8];new byte[]{1,0x1B,3,0x3B}.CopyTo(header,0);
        Put32(header,4,unchecked((uint)(Frame-(Header+4))));Put32(header,8,(uint)ranges.Count);
        int cursor=56;
        for(int i=0;i<ranges.Count;i++)
        {
            var range=ranges[i];bool cpp=lsdaAt.TryGetValue(range.Start,out ulong lsda);
            ulong fde=Frame+(ulong)cursor,cie=cpp?Frame+24:Frame;Fdes[range.Start]=fde;
            Put32(frames,cursor,cpp?28u:20u);Put32(frames,cursor+4,checked((uint)(fde+4-cie)));
            Put32(frames,cursor+8,unchecked((uint)(range.Start-(fde+8))));Put32(frames,cursor+12,range.Size);
            if(cpp){frames[cursor+16]=8;Put64(frames,cursor+17,unchecked(lsda-(fde+17)));}
            Put32(header,12+i*8,unchecked((uint)(range.Start-Header)));
            Put32(header,16+i*8,unchecked((uint)(fde-Header)));cursor+=cpp?32:24;
        }
        byte[] lsdaBytes=new byte[256];
        Convert.FromHexString("ffff011700b8050000b80510f40700f005108808008006a4020000").CopyTo(lsdaBytes,0);
        new byte[]{0xFF,0x9C,13,1,4,0,16,0,0,0,0,0,0,0,0,0}.CopyTo(lsdaBytes,0x40);
        Convert.FromHexString("ff9c11010a18049801011c800100007f00000000").CopyTo(lsdaBytes,0x80);
        Convert.FromHexString("ff9c150108080440012c043c010100000000000000000000").CopyTo(lsdaBytes,0xC0);
        string[] symbolNames=[AllocateName,ThrowName,BeginName,TerminateName,ThreadName,"__gxx_personality_v0"];
        ulong[] bodies=[AllocateBody,ThrowBody,BeginBody,TerminateBody,0,0],sizes=[16,4,156,68,0,0];
        byte[] strings=Encoding.ASCII.GetBytes("\0"+string.Join('\0',symbolNames)+"\0"),symbols=new byte[168];
        int nameOffset=1;
        for(int i=0;i<symbolNames.Length;i++)
        {
            int row=(i+1)*24;string name=symbolNames[i];SymbolRows[name]=Symbols+(ulong)row;
            NameAddresses[name]=Strings+(ulong)nameOffset;Put32(symbols,row,(uint)nameOffset);symbols[row+4]=0x12;
            if(i<4){Put16(symbols,row+6,1);Put64(symbols,row+8,bodies[i]);Put64(symbols,row+16,sizes[i]);}
            nameOffset+=name.Length+1;
        }
        byte[] relocs=new byte[120],other=new byte[24];
        for(int i=0;i<5;i++){Put64(relocs,i*24,Got+(ulong)i*8);Put64(relocs,i*24+8,((ulong)(i+1)<<32)|1026);}
        Put64(other,0,Personality);Put64(other,8,(6UL<<32)|1025);
        var tags=new (ulong Tag,ulong Value)[]{(6,Symbols),(5,Strings),(10,(ulong)strings.Length),(11,24),
            (23,Relocs),(2,120),(20,7),(7,OtherRelocs),(8,24),(9,24),(0,0)};
        byte[] dynamic=new byte[tags.Length*16];
        for(int i=0;i<tags.Length;i++){Put64(dynamic,i*16,tags[i].Tag);Put64(dynamic,i*16+8,tags[i].Value);}
        var sections=new (string Name,ulong Va,byte[] Data,ulong Flags,uint Kind,uint Link,ulong Entry)[]
        {
            (".text",0x1000,code,6,1,0,0),(".plt",Plt,plt,6,1,0,0),
            (".eh_frame_hdr",Header,header,2,1,0,0),(".eh_frame",Frame,frames,2,1,0,0),
            (".gcc_except_table",Lsda,lsdaBytes,2,1,0,0),(".dynsym",Symbols,symbols,2,11,7,24),
            (".dynstr",Strings,strings,2,3,0,0),(".dynamic",Dynamic,dynamic,3,6,7,16),
            (".rela.plt",Relocs,relocs,2,4,6,24),(".got.plt",Got,new byte[40],3,1,0,0),
            (".rela.dyn",OtherRelocs,other,2,4,6,24),(".data.rel.ro",Personality,new byte[8],3,1,0,0),
            (".rodata",TypeInfo,new byte[16],2,1,0,0)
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
            var section=sections[i];section.Data.CopyTo(file,(int)section.Va);
            Segment(file,64+i*56,1,(uint)(4|((section.Flags&1)!=0?2:0)|((section.Flags&4)!=0?1:0)),section.Va,(ulong)section.Data.Length);
            Section(file,0x18000+(i+1)*64,nameOffsets[section.Name],section.Kind,section.Flags,section.Va,(ulong)section.Data.Length,section.Link,section.Entry);
        }
        Segment(file,64+sections.Length*56,0x6474E550,4,Header,(ulong)header.Length);
        Segment(file,64+(sections.Length+1)*56,2,6,Dynamic,(ulong)dynamic.Length);
        names.ToArray().CopyTo(file,0x17000);
        Section(file,0x18000+(sections.Length+1)*64,nameOffsets[".shstrtab"],3,0,0x17000,(ulong)names.Count,0,0);
        Image=(ElfImage)NativeImage.Load(file,"native-runtime-gp1-fixture.so");
    }

    internal void Byte(ulong at,byte value)=>Memory[checked((int)(at-MemoryBase))]=value;
    internal void Word(ulong at,uint value)=>Put32(Memory,checked((int)(at-MemoryBase)),value);
    internal void Quad(ulong at,ulong value)=>Put64(Memory,checked((int)(at-MemoryBase)),value);
    private byte[] Memory=>(byte[])typeof(NativeImage).GetField("Memory",BindingFlags.Instance|BindingFlags.NonPublic)!.GetValue(Image)!;
    private ulong MemoryBase=>(ulong)typeof(NativeImage).GetField("MemoryBase",BindingFlags.Instance|BindingFlags.NonPublic)!.GetValue(Image)!;
    internal static uint Bl(ulong from,ulong to)=>0x94000000u|(unchecked((uint)(((long)to-(long)from)/4))&0x03FFFFFFu);
    internal static uint B(ulong from,ulong to)=>Bl(from,to)&0x7FFFFFFF;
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
