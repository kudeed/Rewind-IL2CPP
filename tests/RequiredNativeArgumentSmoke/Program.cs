using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Output;
void Check(bool ok,string message){if(!ok)throw new InvalidDataException(message);}
Check(NativeArgumentMapping.OmitsFirst([1,2,3],3,4),"Exact original formal mapping accepted");
Check(!NativeArgumentMapping.OmitsFirst([0,2,3],3,4),"Keeping first and silently omitting another formal rejected");
Check(!NativeArgumentMapping.OmitsFirst([1,1,3],3,4),"Duplicate formal rejected");
Check(!NativeArgumentMapping.OmitsFirst([1,2],3,4),"Map length mismatch rejected");
var original=new HCall{NativeArgumentMap=[1,2,3],Arguments=[new HConst(1, null),new HConst(2, null),new HConst(3, null)]};
var copyMethod=typeof(HCall).Assembly.GetType("Rewind.Analysis.Hir.HirCopy",true)!.GetMethods(BindingFlags.Public|BindingFlags.Static)
 .Single(m=>m.Name=="Of"&&m.GetParameters()[0].ParameterType==typeof(HExpr));
var copy=(HCall)copyMethod.Invoke(null,[original,null])!;
Check(NativeArgumentMapping.Same(original,copy),"Cloning preserves exact formal identity");
copy.NativeArgumentMap![0]=0;Check(original.NativeArgumentMap![0]==1,"Clone owns mapping array");
Check(!NativeArgumentMapping.Same(original,new HCall()),"Mapped and ordinary call cannot unify");
var remove=typeof(BodyEmitter).GetMethod("RemoveUnusedFirstParameter",BindingFlags.NonPublic|BindingFlags.Static)!;
using var module=ModuleDefinition.CreateModule("native-argument-fixture",ModuleKind.Dll);
var owner=new TypeDefinition("","Owner",Mono.Cecil.TypeAttributes.Public,module.TypeSystem.Object);module.Types.Add(owner);
MethodDefinition Make()
{
 var method=new MethodDefinition("Test"+owner.Methods.Count,Mono.Cecil.MethodAttributes.Static|Mono.Cecil.MethodAttributes.Assembly,module.TypeSystem.Void);
 method.Parameters.Add(new ParameterDefinition("unused",Mono.Cecil.ParameterAttributes.None,new ByReferenceType(module.TypeSystem.Int32)));
 method.Parameters.Add(new ParameterDefinition("kept",Mono.Cecil.ParameterAttributes.None,module.TypeSystem.Int32));
 method.Parameters.Add(new ParameterDefinition("floatArg",Mono.Cecil.ParameterAttributes.None,module.TypeSystem.Single));
 method.Body=new Mono.Cecil.Cil.MethodBody(method);owner.Methods.Add(method);return method;
}
var good=Make();var il=good.Body.GetILProcessor();il.Emit(OpCodes.Ldarg_1);il.Emit(OpCodes.Pop);il.Emit(OpCodes.Ret);
remove.Invoke(null,[good]);
Check(good.Parameters.Count==2&&good.Parameters[0].Name=="kept"&&good.Body.Instructions[0].OpCode.Code==Code.Ldarg_0,"Cecil argument macros rebind to retained original formal before removal");
foreach(var code in new[]{OpCodes.Ldarg,OpCodes.Ldarga,OpCodes.Starg})
{
 var bad=Make();var badIl=bad.Body.GetILProcessor();badIl.Emit(code,bad.Parameters[0]);badIl.Emit(OpCodes.Ret);
 bool rejected=false;try{remove.Invoke(null,[bad]);}catch(TargetInvocationException e)when(e.InnerException is InvalidDataException){rejected=true;}
 Check(rejected&&bad.Parameters.Count==3,"Any original omitted formal use must reject: "+code);
}
Console.WriteLine("NATIVE_ARGUMENT_PASS map clone positional-contract IL-load-address-store rejection");

Check(Rewind.Analysis.Recover.ConstructorArgumentElision.OmitsOne([0,1,2,4],5,out int omittedCtor) && omittedCtor==3,"Constructor map retains every other original formal in order");
Check(!Rewind.Analysis.Recover.ConstructorArgumentElision.OmitsOne([0,2,1,4],5,out _),"Constructor map cannot reorder arguments");
var ctorNew=new HNewObject { NativeArgumentMap=[0,1,2,4],Arguments=[] };
var ctorCopy=(HNewObject)copyMethod.Invoke(null,[ctorNew,null])!;
ctorCopy.NativeArgumentMap![0]=9;Check(ctorNew.NativeArgumentMap![0]==0,"Constructor map clone owns array");
var removeCtor=typeof(BodyEmitter).GetMethod("RemoveUnusedConstructorParameter",BindingFlags.NonPublic|BindingFlags.Static)!;
MethodDefinition MakeCtor()
{
 var m=new MethodDefinition(".ctor",Mono.Cecil.MethodAttributes.Assembly|Mono.Cecil.MethodAttributes.SpecialName|Mono.Cecil.MethodAttributes.RTSpecialName,module.TypeSystem.Void);
 for(int i=0;i<5;i++)m.Parameters.Add(new ParameterDefinition("p"+i,Mono.Cecil.ParameterAttributes.None,module.TypeSystem.Int32));
 m.Body=new Mono.Cecil.Cil.MethodBody(m);owner.Methods.Add(m);return m;
}
var goodCtor=MakeCtor();var ctorIl=goodCtor.Body.GetILProcessor();ctorIl.Emit(OpCodes.Ldarg_0);ctorIl.Emit(OpCodes.Pop);ctorIl.Emit(OpCodes.Ldarg,goodCtor.Parameters[4]);ctorIl.Emit(OpCodes.Pop);ctorIl.Emit(OpCodes.Ret);
removeCtor.Invoke(null,[goodCtor,3]);Check(goodCtor.Parameters.Count==4&&goodCtor.Parameters[3].Name=="p4"&&goodCtor.Body.Instructions[0].OpCode.Code==Code.Ldarg_0,"Ctor retains this and exact final argument while omitting unused middle formal");
foreach(var op in new[]{OpCodes.Ldarg,OpCodes.Ldarga,OpCodes.Starg})
{
 var badCtor=MakeCtor();badCtor.Body.GetILProcessor().Emit(op,badCtor.Parameters[3]);badCtor.Body.GetILProcessor().Emit(OpCodes.Ret);
 bool refused=false;try{removeCtor.Invoke(null,[badCtor,3]);}catch(TargetInvocationException e)when(e.InnerException is InvalidDataException){refused=true;}
 Check(refused&&badCtor.Parameters.Count==5,"Constructor full IL omitted-formal use rejected: "+op);
}
Console.WriteLine("CONSTRUCTOR_ARGUMENT_IL_PASS");
