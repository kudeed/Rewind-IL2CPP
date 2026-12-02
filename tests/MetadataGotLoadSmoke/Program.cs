using System.Buffers.Binary;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
static void Check(bool pass,string why) { if(!pass)throw new Exception(why); }
bool Known(ulong a)=>a==0x1080;
var image=new FixtureImage();
Check(MetadataGotLoad.TryResolve(image,0x1008,Known,out ulong slot)&&slot==0x1080,"relocated metadata pointer");
Check(!MetadataGotLoad.TryResolve(image,0x1009,Known,out _),"unaligned");
Check(!MetadataGotLoad.TryResolve(image,0x1080,Known,out _),"mutable slot");
Check(!MetadataGotLoad.TryResolve(image,0x1010,Known,out _),"unknown target");
Check(!MetadataGotLoad.TryResolve(image,0x1018,Known,out _),"import slot");
Check(!MetadataGotLoad.TryResolve(image,0x1020,Known,out _),"partial RELRO");
Check(!MetadataGotLoad.TryResolve(image,0x1030,Known,out _),"executable section");
Check(!MetadataGotLoad.TryResolve(image,0x1038,Known,out _),"cross-section read");
Check(!MetadataGotLoad.TryResolve(image,ulong.MaxValue-7,Known,out _),"unmapped");
Check(!MetadataGotLoad.TryResolve(new FixtureImage(CpuArch.X64),0x1008,Known,out _),"unsupported architecture");
// A retained double read is not a dynamic pointer guess: both the
// immutable GOT slot and the original closed MethodRef must be present.
static Node C(ulong value) => new() { Op=Op.Const, Type=VT.I64, Imm=unchecked((long)value) };
static Node L(Node at) => new() { Op=Op.Load, Type=VT.I64, In=[at] };
var owner = new TypeDef { Name="SharedPool" };
var t = new GenericParam { Name="T", Position=0, OwnerType=owner };
owner.GenericParameters=[t];
var method = new MethodDef { Name="Get", DeclaringType=owner };
TypeSig closed = new PrimitiveSig(Il2CppTypeEnum.Object,null);
var inst = new MethodInst { Method=method, SpecIndex=7, ClassArguments=[closed] };
MetadataUsage descriptor = new(UsageKind.MethodRef, 7) { Method=method, MethodInst=inst };
MetadataUsage? At(ulong address) => address==0x1080 ? descriptor : null;
Check(ReferenceEquals(LateMethodRefSlot.Resolve(image,L(C(0x1080)),At),descriptor),"late direct MethodRef");
Check(ReferenceEquals(LateMethodRefSlot.Resolve(image,L(L(C(0x1008))),At),descriptor),"late double-read MethodRef");
Check(ReferenceEquals(LateMethodRefSlot.Resolve(image,L(L(new Node { Op=Op.Add,Type=VT.I64,In=[C(0x1000),C(8)] })),At),descriptor),"late GOT constant sum");
Check(LateMethodRefSlot.Resolve(image,L(L(C(0x1080))),At)==null,"mutable GOT rejected");
Check(LateMethodRefSlot.Resolve(image,L(L(C(0x1018))),At)==null,"import GOT rejected");
Check(LateMethodRefSlot.Resolve(image,L(L(C(0x1020))),At)==null,"partial RELRO rejected");
Check(LateMethodRefSlot.Resolve(image,L(L(C(0x1010))),At)==null,"unregistered descriptor rejected");
var narrow=L(C(0x1008)); narrow.Type=VT.I32;
Check(LateMethodRefSlot.Resolve(image,L(narrow),At)==null,"narrow GOT rejected");
var effect=L(C(0x1080)); effect.Aux=new object();
Check(LateMethodRefSlot.Resolve(image,effect,At)==null,"annotated read rejected");
Check(LateMethodRefSlot.Resolve(image,L(C(0x1080)),_=>new MetadataUsage(UsageKind.TypeInfo,7))==null,"class usage is not MethodRef");
Check(LateMethodRefSlot.Resolve(image,L(C(0x1080)),_=>descriptor with { Method=new MethodDef() })==null,"conflicting MethodDef rejected");
inst.SpecIndex=-1;
Check(LateMethodRefSlot.Resolve(image,L(C(0x1080)),At)==null,"synthetic descriptor rejected");
inst.SpecIndex=8;
Check(LateMethodRefSlot.Resolve(image,L(C(0x1080)),At)==null,"different MethodSpec index rejected");
inst.SpecIndex=7;
inst.ClassArguments=[];
Check(LateMethodRefSlot.Resolve(image,L(C(0x1080)),At)==null,"missing generic argument rejected");
inst.ClassArguments=[new GenericParamSig(t)];
Check(LateMethodRefSlot.Resolve(image,L(C(0x1080)),At)==null,"open class argument rejected");
inst.ClassArguments=[closed];
Check(LateMethodRefSlot.Resolve(new FixtureImage(CpuArch.X64),L(C(0x1080)),At)==null,"architecture mismatch");
Console.WriteLine("METADATA_GOT_LOAD_PASS positive=1 negative=9; late MethodRef prepared positive=3 negative=13");
sealed class FixtureImage:NativeImage
{
    public override ImageFormat Format=>ImageFormat.Elf;
    public FixtureImage(CpuArch arch=CpuArch.Arm64) {
        Arch=arch;PointerSize=8;MemoryBase=0x1000;Memory=new byte[0x100];
        Sections.Add(new ImageSection(".got",0x1000,0x2c,SectionFlags.Read|SectionFlags.Write));
        Sections.Add(new ImageSection(".text",0x1030,8,SectionFlags.Read|SectionFlags.Execute));
        Sections.Add(new ImageSection(".split",0x1038,4,SectionFlags.Read|SectionFlags.Write));
        Sections.Add(new ImageSection(".data",0x1080,0x80,SectionFlags.Read|SectionFlags.Write));
        foreach(int at in new[]{8,24,32,48,56,128})BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan(at),0x1080);
        BinaryPrimitives.WriteUInt64LittleEndian(Memory.AsSpan(16),0x10c0);
    }
    public override bool IsReadOnlyAfterLoad(ulong a)=>a>=0x1000&&a<0x1040&&a!=0x1018&&a!=0x1027;
}
