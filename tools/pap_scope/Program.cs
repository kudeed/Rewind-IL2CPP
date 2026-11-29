using System.Security.Cryptography;
using System.Text.Json;
using Mono.Cecil;
using Mono.Cecil.Cil;

if(args.Length!=3){Console.Error.WriteLine("usage: scope-inspect <compiled-dir> <metadata-dir> <output-dir>");return 2;}
var targets=new HashSet<string>(new[]{"AstarPathfindingProject","BehaviorDesigner.Runtime","Drawing","PackageTools","Clipper2Lib","andywiecko.BurstTriangulator","Pathfinding.Ionic.Zip.Reduced"},StringComparer.Ordinal);
var output=Path.GetFullPath(args[2]);Directory.CreateDirectory(output);
var opts=new JsonSerializerOptions{WriteIndented=false};
using var asmOut=new StreamWriter(Path.Combine(output,"assemblies.jsonl"));
using var typesOut=new StreamWriter(Path.Combine(output,"library-types.jsonl"));
using var methodsOut=new StreamWriter(Path.Combine(output,"library-methods.jsonl"));
using var edgesOut=new StreamWriter(Path.Combine(output,"compiled-target-edges.jsonl"));
using var dynamicOut=new StreamWriter(Path.Combine(output,"compiled-dynamic-calls.jsonl"));
using var gameEdges=new StreamWriter(Path.Combine(output,"game-calls.jsonl"));
using var gameStrings=new StreamWriter(Path.Combine(output,"game-strings.jsonl"));
using var typeDeps=new StreamWriter(Path.Combine(output,"compiled-type-dependencies.jsonl"));
void Write(StreamWriter file,object value)=>file.WriteLine(JsonSerializer.Serialize(value,opts));
string Scope(TypeReference t){
 while(t is TypeSpecification s)t=s.ElementType;
 return t.Scope switch {AssemblyNameReference a=>a.Name,ModuleDefinition m=>m.Assembly.Name.Name,ModuleReference m=>m.Name,_=>t.Scope?.Name??""};
}
string Friendly(TypeReference t){
 if(t is GenericParameter g)return (g.Type==GenericParameterType.Method?"!!":"!")+g.Position;
 if(t is GenericInstanceType gi)return Friendly(gi.ElementType).Split('<')[0]+"<"+string.Join(", ",gi.GenericArguments.Select(Friendly))+">";
 if(t is ArrayType a)return Friendly(a.ElementType)+"["+new string(',',a.Rank-1)+"]";
 if(t is ByReferenceType br)return Friendly(br.ElementType)+"&";
 if(t is PointerType pr)return Friendly(pr.ElementType)+"*";
 return t.FullName;
}
IEnumerable<TypeDefinition> Walk(TypeDefinition t){yield return t;foreach(var n in t.NestedTypes)foreach(var x in Walk(n))yield return x;}
object TypeRef(TypeReference t)=>new{assembly=Scope(t),full_name=Friendly(t)};
object MethodRef(MethodReference m){
 var e=m is GenericInstanceMethod gm?gm.ElementMethod:m;
 return new{assembly=Scope(e.DeclaringType),type=Friendly(e.DeclaringType),name=e.Name,generic_arity=e.GenericParameters.Count,return_type=Friendly(e.ReturnType),parameters=e.Parameters.Select(p=>Friendly(p.ParameterType)).ToArray(),full_name=e.FullName,generic_arguments=m is GenericInstanceMethod g?g.GenericArguments.Select(Friendly).ToArray():Array.Empty<string>()};
}
IEnumerable<TypeReference> TypeParts(TypeReference t){
 yield return t;
 if(t is GenericInstanceType gi)foreach(var a in gi.GenericArguments)foreach(var x in TypeParts(a))yield return x;
 if(t is TypeSpecification ts)foreach(var x in TypeParts(ts.ElementType))yield return x;
}
object[] Attributes(ICustomAttributeProvider p){
 if(!p.HasCustomAttributes)return Array.Empty<object>();
 return p.CustomAttributes.Select(a=>{
  try{return (object)new{type=a.AttributeType.FullName,args=a.ConstructorArguments.Select(x=>Convert.ToString(x.Value)).ToArray(),resolved=true};}
  catch(Exception ex){return (object)new{type=a.AttributeType.FullName,resolved=false,reason=ex.GetType().Name};}
 }).ToArray();
}
var paths=Directory.GetFiles(args[0],"*.dll").Order().Select(p=>(path:p,compiled:true))
 .Concat(targets.Order().Select(n=>(path:Path.Combine(args[1],n+".dll"),compiled:false))).ToArray();
var summaries=new List<object>();int externalEdgeCount=0,dynamicCount=0;
foreach(var (path,compiled) in paths){
 if(!File.Exists(path)){summaries.Add(new{path,status="missing"});continue;}
 using var module=ModuleDefinition.ReadModule(path,new ReaderParameters{ReadingMode=ReadingMode.Deferred,InMemory=true,ReadSymbols=false});
 var asm=module.Assembly.Name.Name;var hash=Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(path))).ToLowerInvariant();
 var allTypes=module.Types.SelectMany(Walk).ToArray();var allMethods=allTypes.SelectMany(t=>t.Methods).ToArray();
 int noBody=0,throwOnly=0,otherBody=0;
 foreach(var m in allMethods){
  if(!m.HasBody){noBody++;continue;}
  var ins=m.Body.Instructions.Where(i=>i.OpCode.Code!=Code.Nop).ToArray();
  if(ins.Length==2&&ins[0].OpCode.Code==Code.Ldnull&&ins[1].OpCode.Code==Code.Throw)throwOnly++;else otherBody++;
 }
 Write(asmOut,new{path,sha256=hash,compiled,assembly=asm,version=module.Assembly.Name.Version.ToString(),mvid=module.Mvid,references=module.AssemblyReferences.Select(a=>new{name=a.Name,version=a.Version.ToString()}).ToArray(),types=allTypes.Length,methods=allMethods.Length,bodies=new{no_body=noBody,ldnull_throw=throwOnly,other=otherBody}});
 if(!compiled){
  foreach(var t in allTypes){
   Write(typesOut,new{assembly=asm,metadata_token=t.MetadataToken.ToUInt32().ToString("x8"),full_name=t.FullName,generic_arity=t.GenericParameters.Count,base_type=t.BaseType is {} bt?TypeRef(bt):null,interfaces=t.Interfaces.Select(i=>TypeRef(i.InterfaceType)).ToArray(),flags=t.Attributes.ToString(),custom_attributes=Attributes(t),fields=t.Fields.Select(f=>new{name=f.Name,type=TypeRef(f.FieldType),flags=f.Attributes.ToString()}).ToArray()});
   foreach(var m in t.Methods)Write(methodsOut,new{assembly=asm,metadata_token=m.MetadataToken.ToUInt32().ToString("x8"),metadata_token_origin="reference DLL; native model token correspondence must be checked",type=t.FullName,name=m.Name,generic_arity=m.GenericParameters.Count,signature=MethodRef(m),flags=m.Attributes.ToString(),impl_flags=m.ImplAttributes.ToString(),has_body=m.HasBody,il_rva=m.RVA,custom_attributes=Attributes(m),overrides=m.Overrides.Select(MethodRef).ToArray()});
  }
  continue;
 }
 foreach(var t in allTypes){
  var deps=new List<object>();
  void AddTypes(string kind,string member,TypeReference? tr){if(tr is null)return;foreach(var x in TypeParts(tr))if(targets.Contains(Scope(x)))deps.Add(new{kind,member,type=TypeRef(x)});}
  AddTypes("base",t.FullName,t.BaseType);
  foreach(var i in t.Interfaces)AddTypes("interface",t.FullName,i.InterfaceType);
  foreach(var f in t.Fields)AddTypes("field",f.Name,f.FieldType);
  foreach(var m in t.Methods){AddTypes("return",m.Name,m.ReturnType);foreach(var p in m.Parameters)AddTypes("parameter",m.Name,p.ParameterType);}
  if(deps.Count>0)Write(typeDeps,new{assembly=asm,type=t.FullName,dependencies=deps});
  foreach(var m in t.Methods){
   if(!m.HasBody)continue;
   var caller=new{assembly=asm,token=m.MetadataToken.ToUInt32().ToString("x8"),type=t.FullName,name=m.Name,signature=m.FullName};
   var code=m.Body.Instructions;
   for(var ix=0;ix<code.Count;ix++){
    var i=code[ix];
    if(i.Operand is string str&&(asm=="Assembly-CSharp"||asm=="Assembly-CSharp-firstpass"))Write(gameStrings,new{caller,offset=i.Offset,value=str});
    if(i.Operand is MethodReference mr){
     var target=MethodRef(mr);var destAsm=Scope(mr.DeclaringType);
     var edge=new{caller,offset=i.Offset,opcode=i.OpCode.Name,target};
     if(targets.Contains(destAsm)){Write(edgesOut,edge);externalEdgeCount++;}
     if(asm=="Assembly-CSharp"||asm=="Assembly-CSharp-firstpass")Write(gameEdges,edge);
     var tn=mr.DeclaringType.FullName;
     if(tn.StartsWith("System.Reflection.")||tn=="System.Activator"||tn=="System.Type"&&(mr.Name.Contains("Get")||mr.Name.Contains("Invoke"))||tn.StartsWith("UnityEngine.")&&(mr.Name.Contains("AddComponent")||mr.Name.Contains("GetComponent")||mr.Name.Contains("SendMessage")||mr.Name=="Invoke"||mr.Name=="InvokeRepeating")){
      Write(dynamicOut,new{caller,offset=i.Offset,opcode=i.OpCode.Name,target,nearby=code.Skip(Math.Max(0,ix-5)).Take(Math.Min(11,code.Count-Math.Max(0,ix-5))).Select(z=>new{offset=z.Offset,op=z.OpCode.Name,operand=z.Operand?.ToString()}).ToArray()});dynamicCount++;
     }
    }else if(i.Operand is TypeReference tr&&targets.Contains(Scope(tr)))Write(typeDeps,new{assembly=asm,type=t.FullName,method=m.FullName,offset=i.Offset,opcode=i.OpCode.Name,operand=TypeRef(tr)});
    else if(i.Operand is FieldReference fr&&targets.Contains(Scope(fr.DeclaringType)))Write(typeDeps,new{assembly=asm,type=t.FullName,method=m.FullName,offset=i.Offset,opcode=i.OpCode.Name,field=fr.FullName,target_assembly=Scope(fr.DeclaringType)});
   }
  }
 }
}
File.WriteAllText(Path.Combine(output,"SUMMARY.json"),JsonSerializer.Serialize(new{created_utc=DateTimeOffset.UtcNow,compiled_directory=Path.GetFullPath(args[0]),metadata_directory=Path.GetFullPath(args[1]),external_edge_count=externalEdgeCount,dynamic_call_count=dynamicCount,missing=summaries,limitations=new[]{"Reads actual managed IL only; no assembly execution and no native call scan.","Reference DLL MethodDef token is not asserted to equal the original native metadata token.","No direct managed reference is not proof of native, virtual, reflection, or serialized unreachability."}},new JsonSerializerOptions{WriteIndented=true}));
Console.WriteLine(JsonSerializer.Serialize(new{external_edge_count=externalEdgeCount,dynamic_call_count=dynamicCount,output}));
return 0;
