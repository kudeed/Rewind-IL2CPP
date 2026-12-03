using System.Buffers.Binary;
using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
void Check(bool value,string message){if(!value)throw new InvalidDataException(message);}
var scan=typeof(NativeMethodInfoReadProof).GetMethod("Scan",BindingFlags.Static|BindingFlags.NonPublic)!;
bool Scan(uint[] words,byte gp,Func<ulong,bool>? callee=null)=>(bool)scan.Invoke(null,[new CodeImage(words),0x1000UL,0x1000UL+(ulong)words.Length*4,gp,null,null,callee,true])!;
const uint ret=0xd65f03c0;
var runtimeContract=typeof(NativeMethodInfoReadProof).GetMethod("RuntimeHelperDoesNotReadRegister",BindingFlags.Static|BindingFlags.NonPublic)!;
bool Runtime(HelperInfo? helper,byte gp)=>(bool)runtimeContract.Invoke(null,[helper,gp])!;
foreach(var kind in new[]{HelperKind.Memcpy,HelperKind.Memset}){
 var helper=new HelperInfo(kind,3,false,true,"exact-three-GP-runtime-contract");
 for(byte gp=0;gp<8;gp++)Check(Runtime(helper,gp)==(gp>=3),"Memory helper must exclude only original registers beyond its three arguments");
 Check(!Runtime(helper with{IntArgs=2},4),"Wrong helper arity is not the exact registered three-argument contract");
 Check(!Runtime(helper with{NoReturn=true},4)&&!Runtime(helper with{ReturnsValue=false},4),"Wrong runtime return/effect contract must be rejected");
}
var terminalContract=typeof(NativeMethodInfoReadProof).GetMethod("RuntimeNonReturningDoesNotReadRegister",BindingFlags.Static|BindingFlags.NonPublic)!;
bool Terminal(HelperInfo? helper,byte gp)=>(bool)terminalContract.Invoke(null,[helper,gp])!;
var raise=new HelperInfo(HelperKind.Throw,2,true,false,"original-raise-exception");
for(byte gp=0;gp<8;gp++)Check(Terminal(raise,gp)==(gp>=2),"Exact throw consumes original x0/x1 and no higher GP input");
Check(!Terminal(raise with{IntArgs=1},4)&&!Terminal(raise with{NoReturn=false},4)&&!Terminal(raise with{ReturnsValue=true},4),"Wrong throw count or return contract remains a proof barrier");
Check(!Terminal(raise with{Kind=HelperKind.CxxThrow},4),"A different runtime exception contract cannot borrow raise_exception proof");
bool ScanThrow(uint[] words,byte gp,Func<ulong,bool>? terminal)=>(bool)scan.Invoke(null,[new CodeImage(words),0x1000UL,0x1000UL+(ulong)words.Length*4,gp,null,terminal,null,false])!;
Check(ScanThrow([0x94000004u],7,_=>true)&&ScanThrow([0x14000004u],7,_=>true),"Proven nonconsuming original throw terminates direct and tail paths without a return-slot assumption");
Check(!ScanThrow([0xaa0703e0u,0x94000004u],7,_=>true),"Earlier original input read cannot be hidden by a later nonreturning throw");
Check(!Runtime(null,4)&&!Runtime(new HelperInfo(HelperKind.ResolveICall,1,false,true,"dynamic-runtime-target"),4),"Unregistered and lazy indirect callees retain explicit proof gaps");
bool ScanRuntime(uint[] words,byte gp,Func<ulong,bool>? runtime,bool safe=true)=>(bool)scan.Invoke(null,[new CodeImage(words),0x1000UL,0x1000UL+(ulong)words.Length*4,gp,runtime,null,null,safe])!;
Check(ScanRuntime([0x14000004u],7,_=>true),"Original external runtime tail service may use the same exact nonconsumption contract as BL");
Check(!ScanRuntime([0x14000004u],7,null),"Unknown external tail target must remain a proof barrier");
Check(!ScanRuntime([0x14000004u],0,_=>true,false),"Tail service cannot bypass the exact root return-slot gate");
Check(!ScanRuntime([0x94000004u,0xaa0703e0u,ret],7,_=>true),"Runtime call is never a fabricated GP clobber");
Check(!ScanRuntime([0xd61f0060u],4,_=>true),"An indirect BR x3 is not a registered direct runtime target");
foreach(uint word in new[]{0x0e0c0480u,0x0e0c0460u}){
 var original=A64Decoder.Decode(word,0x1000);
 Check(original.Op==A64Op.Dup&&original.ElemSize==4&&original.Imm==1,"Actual AddFace/Tetrahedron DUP must retain exact source-lane identity");
 for(byte gp=0;gp<8;gp++){
  Check(Scan([word,ret],gp),"Original SIMD-only DUP must neither read nor kill any GP input");
  uint read=0xaa0003e0u|((uint)gp<<16);
  Check(!Scan([word,read,ret],gp),"DUP cannot invent a GP overwrite before a genuine later read");
  uint sameNumbers=(word&~0x3ffu)|gp|((uint)gp<<5);
  Check(Scan([sameNumbers,ret],gp),"Equal SIMD source/destination register numbers do not alias GP registers");
  Check(!Scan([word|0x800u,ret],(byte)original.Rn),"The distinct DUP(GP) encoding must still consume its real GP source");
 }
}
foreach(uint word in new[]{0x4ea41c83u,0x4ea11c24u,0x4ea71ce1u}){
 Check(A64Decoder.Decode(word,0x1000).Op==A64Op.VMov,"Actual whole-callee SIMD alias must retain VMov identity");
 for(byte gp=0;gp<8;gp++){
  Check(Scan([word,ret],gp),"Canonical ORR Vd,Vn,Vn alias is SIMD-only");
  Check(!Scan([word,0xaa0003e0u|((uint)gp<<16),ret],gp),"SIMD register move cannot kill an equally numbered GP input");
 }
}
foreach(byte width in new byte[]{1,2,4,8})foreach(bool q in new[]{false,true}){
 int imm5=width;uint word=0x0e000400u|((uint)imm5<<16)|(q?0x40000000u:0);
 Check(Scan([word,ret],7)==(width!=8||q),"Only allocated element widths and vector arrangements may be certified");
}
Check(!Scan([0x0e000400u,ret],7),"Zero imm5 is not a canonical element lane");
Check(!Scan([0x0e100400u,ret],7),"A reserved element width is not a canonical DUP");
Check(!Scan([0xffffffffu,ret],7),"Unknown opcodes remain proof barriers");
Check(!Scan([0x0e0c0480u,0x94000004u,ret],7),"An unproved following callee remains a barrier");
Check(Scan([0x0e0c0480u,0x94000004u,ret],7,_=>true),"An independently proved callee can follow a SIMD-only DUP without replacing the input");
if(args.Length!=2||!UnityVersion.TryParse("6000.3.11f1",out var unity))throw new ArgumentException("Exact original native/metadata required");
var model=Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]),"original-methodinfo-simd-dup"),File.ReadAllBytes(args[1]),unity);
var found=HelperDiscovery.Discover(model,Directory.GetFiles("/var/tmp/cars-work/final-shared-sdk1/signatures","*.sig"),Console.Error.WriteLine);
var program=new ProgramAnalysis(model,found.Helpers,found.Context);
var slotsFrom=typeof(ProgramAnalysis).GetMethod("SlotsFrom",BindingFlags.Static|BindingFlags.NonPublic)!;
foreach(var expected in new[]{(Index:29638,GP:7,Proven:true),(Index:29654,GP:4,Proven:false)}){
 var method=model.Methods.Single(m=>m.Index==expected.Index);var abi=program.Abi.For(method,[],[]);
 Check(abi.Known&&abi.Params.Single(p=>p.Role==ParamRole.MethodInfo).Position==expected.GP,"Original exact callee hidden ABI changed");
 bool proven=new NativeMethodInfoReadProof(program).TryProve(method,abi)!=null;
 Check(proven==expected.Proven,"Original bounded proof changed beyond its exact runtime-service certificate: "+method.FullName);
 object shape=slotsFrom.Invoke(null,[abi,RegisterModel.Arm64])??throw new InvalidDataException("Original ABI shape missing");
 var slots=(List<ArgSlot>)(shape.GetType().GetField("Slots",BindingFlags.Instance|BindingFlags.Public)?.GetValue(shape)??throw new InvalidDataException("Original ABI slots missing"));
 var inputs=slots.Select((_,i)=>new Node{Op=Op.Param,Type=VT.I64,Imm=i}).ToArray();
 var block=new Block{Id=0};var fn=new Function{Regs=RegisterModel.Arm64,Blocks=[block]};
 var info=new CallInfo{Target=method.Address,Slots=slots.ToList()};var call=new Node{Op=Op.Call,Block=block,In=inputs.ToArray(),Aux=info};block.Nodes.Add(call);
 if(!expected.Proven){
  Check(DirectMethodInfoInputs.Trim(program,fn)==0&&call.In.SequenceEqual(inputs),"Reduce's unresolved UnsafeUtility.MemCpy lazy ICall must retain every original input");
  Console.WriteLine("METHODINFO_KNOWN_REJECT 29654 UnsafeUtility.MemCpy original ResolveICall->BR x3 lacks target nonconsumption certificate; no hidden input removed");
  continue;
 }
 Check(DirectMethodInfoInputs.Trim(program,fn)==1,"Actual direct ABI must discard only its independently proved unused hidden input");
 int removed=slots.IndexOf(new(ArgSlotKind.IntReg,expected.GP));
 Check(removed>=0&&call.In.SequenceEqual(inputs.Where((_,i)=>i!=removed)),"Every original managed input and its order must remain");
 Check(DirectMethodInfoInputs.Trim(program,fn)==0,"Exact hidden-input trimming must reach a decreasing fixed point");
}
Console.WriteLine("METHODINFO_SIMD_DUP_PASS canonical-words actual-ABI AddFace-transitive-closure Reduce-explicit-knownReject original-input-identity no-GP-kill GP-read-reserved-unknown-rejected");
sealed class CodeImage:NativeImage{
 public override ImageFormat Format=>ImageFormat.Elf;
 public CodeImage(uint[] words){Arch=CpuArch.Arm64;PointerSize=8;MemoryBase=0x1000;Memory=new byte[words.Length*4];for(int i=0;i<words.Length;i++)BinaryPrimitives.WriteUInt32LittleEndian(Memory.AsSpan(i*4),words[i]);Sections.Add(new ImageSection(".text",MemoryBase,(ulong)Memory.Length,SectionFlags.Read|SectionFlags.Execute));}
}
