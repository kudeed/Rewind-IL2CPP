using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;
void Check(bool ok,string message){if(!ok)throw new InvalidDataException(message);}
if(args.Length!=2||!UnityVersion.TryParse("6000.3.11f1",out var unity))throw new ArgumentException("Original native and metadata required");
var model=Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]),"noreturn-original-schema"),File.ReadAllBytes(args[1]),unity);
var setter=model.Methods.Single(m=>m.Index==60800);var callerMethod=model.Methods.Single(m=>m.Index==60798);var owner=setter.DeclaringType;
var field=owner.Fields.Single(f=>f.Name=="lastError");var str=setter.Parameters[0].Type;var exception=model.FindType("System.Exception")!;
var exceptionCtor=exception.Methods.Single(m=>m.IsConstructor&&!m.IsStatic&&m.Parameters.Length==1&&ReferenceEquals(m.Parameters[0].Type,str));
var @void=model.Sigs.Primitive(Il2CppTypeEnum.Void);
HMethod Callee()
{
 var value=new HVar{Name="message",Type=str};var made=new HVar{Name="exception",Type=exception.Sig};
 HField Field()=>new(){Object=new HArg(-1){Type=owner.Sig},Field=field,Type=str};
 return new HMethod{Method=setter,Locals=[value,made],Blocks=[new HBlock{Statements=[new HAssign(Field(),new HArg(0){Type=str}),new HAssign(new HLocal(value){Type=str},Field()),new HAssign(new HLocal(made){Type=exception.Sig},new HNewObject{Constructor=exceptionCtor,DeclaringType=exception.Sig,Arguments=[new HLocal(value){Type=str}],Type=exception.Sig}),new HThrow(new HLocal(made){Type=exception.Sig})]}]};
}
(HMethod Caller,Function Native,HCall Call,Node Site) Case()
{
 var native=new Function();var block=new Block{Id=0};native.Blocks=[block];
 var site=native.NewNode(Op.Call,VT.None,block);site.Addr=0x2456fac;site.Aux=new CallInfo{Target=setter.Address,NoReturn=true};block.Nodes.Add(site);
 var terminal=native.NewNode(Op.Unreachable,VT.None,block);terminal.Addr=site.Addr;block.Nodes.Add(terminal);
 var effect=new MethodDef{Name="ActualValueWithEffects",DeclaringType=owner,Flags=MethodDef.Static,ReturnType=str};
 var call=new HCall{Method=setter,This=new HArg(-1){Type=owner.Sig},Arguments=[new HCall{Method=effect,Arguments=[],Type=str}],Type=@void};
 return(new HMethod{Method=callerMethod,Blocks=[new HBlock{Statements=[new HEval(call){Address=site.Addr},new HThrow(new HOpaque("unreachable")){Address=site.Addr}]}]},native,call,site);
}
var body=Callee();var good=Case();Check(NoReturnCallInlining.Run(good.Caller,good.Native,m=>ReferenceEquals(m,setter)?body:null)==1,"Original direct NoReturn plus complete throwing body must inline");
var result=good.Caller.Blocks[0].Statements;
Check(result.Count==6&&result[0]is HAssign{Value:HArg{Index:-1}}&&result[1]is HAssign{Value:HCall},"Receiver then side-effecting actual evaluated exactly once before the original body");
Check(result[2]is HAssign{Target:HField store}&&ReferenceEquals(store.Field,field)&&result[3]is HAssign{Value:HField read}&&ReferenceEquals(read.Field,field)&&result[4]is HAssign{Value:HNewObject n}&&ReferenceEquals(n.Constructor,exceptionCtor)&&result[5]is HThrow,"Original field write, field read, exception construction and throw order retained");
Check(body.Blocks[0].Statements.Count==4&&body.Blocks[0].Statements[0]is HAssign{Value:HArg{Index:0}},"Original cached body is never mutated");
var normal=Case();((CallInfo)normal.Site.Aux!).NoReturn=false;Check(NoReturnCallInlining.Run(normal.Caller,normal.Native,_=>Callee())==0,"NoReturn cannot be guessed from method name/body");
var wrong=Case();((CallInfo)wrong.Site.Aux!).Target++;Check(NoReturnCallInlining.Run(wrong.Caller,wrong.Native,_=>Callee())==0,"Different original target rejected");
var returning=Case();var returnBody=Callee();returnBody.Blocks[0].Statements[^1]=new HReturn(null);Check(NoReturnCallInlining.Run(returning.Caller,returning.Native,_=>returnBody)==0,"Normal return cannot replace a native unreachable marker");
var marked=Case();var opaqueBody=Callee();opaqueBody.Blocks[0].Statements.Insert(0,new HEval(new HOpaque("unknown")));Check(NoReturnCallInlining.Run(marked.Caller,marked.Native,_=>opaqueBody)==0,"Any callee diagnostic marker remains explicit");
var differentSite=Case();differentSite.Caller.Blocks[0].Statements[^1].Address++;Check(NoReturnCallInlining.Run(differentSite.Caller,differentSite.Native,_=>Callee())==0,"Sentinel must belong to exact call site");
var virtualCall=Case();virtualCall.Call.Virtual=true;Check(NoReturnCallInlining.Run(virtualCall.Caller,virtualCall.Native,_=>Callee())==0,"Virtual dispatch cannot be replaced by a guessed direct body");
Console.WriteLine("NORETURN_ORIGINAL_BODY_PASS side-effects ordering exact-site nonreturn proof negatives");
