using System.Buffers.Binary;
using System.Drawing;
using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Output;
using Rewind.Runtime;
using MA = Mono.Cecil.MethodAttributes;
using TA = Mono.Cecil.TypeAttributes;

internal static class TwoInt32PackingCases
{
    const BindingFlags Private = BindingFlags.Instance | BindingFlags.Static | BindingFlags.NonPublic | BindingFlags.Public;
    static void Check(bool ok,string message) { if(!ok)throw new InvalidOperationException(message); }
    static Fixture Saved(Type type)
    {
        var f=new Fixture(type);f.Value=new HLocal(new HVar{Type=f.Type,Name="snapshot",Index=0}){Type=f.Type};return f;
    }
    static HExpr? Pack(Fixture f,bool signed=false,bool supplyProof=true)=>TwoInt32RegisterPacking.Pack(f.Value,
        f.Sigs.Primitive(signed?Il2CppTypeEnum.I8:Il2CppTypeEnum.U8),_=>f.Layout,f.Sigs,
        field=>supplyProof?f.ProvenGetters.Where(p=>ReferenceEquals(p.Key,field)).Select(p=>p.Value).SingleOrDefault():null);
    static Il2CppModel Model()=>(Il2CppModel)typeof(BuilderHooks).GetMethod("EmptyModel",Private)!.Invoke(null,null)!;
    internal static void Run()
    {
        int positive=0,negative=0,runtime=0,emitted=0;
        foreach(Type type in new[]{typeof(Point),typeof((int,int))})
        foreach(bool signed in new[]{false,true})
        {
            var f=Saved(type);HExpr packed=Pack(f,signed)??throw new Exception("Complete typed pair rejected");
            Check(packed.Type is PrimitiveSig p && p.Element==(signed?Il2CppTypeEnum.I8:Il2CppTypeEnum.U8),"Numeric width/sign changed");
            Check(((HLocal)f.Value).Variable.Type==f.Type && !((HLocal)f.Value).Variable.AddressTaken,"Packing mutated source storage");
            runtime+=Emit(f,packed,signed);emitted++;positive++;
            var model=Model();var analysis=new ProgramAnalysis(model,new Rewind.Analysis.Runtime.RuntimeHelpers());
            Type context=typeof(BuilderHooks).GetNestedType("Context",Private)!;
            using var holder=(IDisposable)Activator.CreateInstance(context,Private,null,[model,analysis,f,false],null)!;
            var builder=(HirBuilder)context.GetField("Builder",Private)!.GetValue(holder)!;
            var body=(HMethod)typeof(HirBuilder).GetField("_h",Private)!.GetValue(builder)!;
            body.Locals.Add(((HLocal)f.Value).Variable);
            HExpr actual=(HExpr)typeof(HirBuilder).GetMethod("StructAsNumber",Private)!.Invoke(builder,
                [f.Value,model.Sigs.Primitive(signed?Il2CppTypeEnum.I8:Il2CppTypeEnum.U8)])!;
            Check(actual is not HOpaque && body.Problems.Count==0 && body.Notes.Count==1,"Real numeric hook did not preserve exact two-field proof");
            ((HLocal)f.Value).Variable.AddressTaken=true;
            HExpr rejected=(HExpr)typeof(HirBuilder).GetMethod("StructAsNumber",Private)!.Invoke(builder,
                [f.Value,model.Sigs.Primitive(Il2CppTypeEnum.U8)])!;
            Check(rejected is HOpaque{Text:"struct_bits"} && body.Problems.Count==1,"Aliased source must retain its explicit gap");
        }
        void Reject(string label,Action<Fixture> change,bool proof=true)
        {
            var f=Saved(typeof(Point));change(f);HExpr original=f.Value;
            Check(Pack(f,supplyProof:proof)==null,label+" was accepted");Check(ReferenceEquals(original,f.Value),label+" mutated source");negative++;
        }
        Reject("address-taken source",f=>((HLocal)f.Value).Variable.AddressTaken=true);
        Reject("direct argument without snapshot",f=>f.Value=new HArg(0){Type=f.Type});
        Reject("effectful producer",f=>f.Value=new HCall{Method=new MethodDef{ReturnType=f.Type,DeclaringType=f.Definition},Type=f.Type});
        Reject("false local annotation",f=>((HLocal)f.Value).Variable.Type=f.Sigs.Primitive(Il2CppTypeEnum.I8));
        Reject("missing annotation",f=>f.Value.Type=null);
        Reject("padding",f=>f.Layout.Size=12);
        Reject("wrong data extent",f=>f.Layout.DataSize=4);
        Reject("overlap",f=>f.Layout.Fields[1]=f.Layout.Fields[1] with {Offset=0});
        Reject("unknown layout",f=>f.Layout.Known=false);
        Reject("short lane",f=>f.Layout.Fields[0]=f.Layout.Fields[0] with {Size=2});
        Reject("wrong alignment",f=>f.Layout.Align=8);
        Reject("missing field",f=>f.Layout.Fields=[f.Layout.Fields[0]]);
        Reject("foreign field owner",f=>f.Definition.Fields[0].DeclaringType=new TypeDef());
        Reject("reference lane",f=>{var t=f.Sigs.Primitive(Il2CppTypeEnum.Object);f.Definition.Fields[0].Type=t;f.Layout.Fields[0]=f.Layout.Fields[0] with{Type=t};});
        Reject("float lane",f=>{var t=f.Sigs.Primitive(Il2CppTypeEnum.R4);f.Definition.Fields[0].Type=t;f.Layout.Fields[0]=f.Layout.Fields[0] with{Type=t};});
        Reject("no getter proof",_=>{},false);
        Reject("private getter",f=>f.Getter0.Flags=1);
        Reject("effectful virtual getter",f=>f.Getter0.Flags|=MethodDef.Virtual);
        Reject("getter return mismatch",f=>f.Getter0.ReturnType=f.Sigs.Primitive(Il2CppTypeEnum.U4));
        Reject("private value type",f=>f.Definition.Flags&=~TypeDef.VisibilityMask);
        var narrow=Saved(typeof(Point));
        Check(TwoInt32RegisterPacking.Pack(narrow.Value,narrow.Sigs.Primitive(Il2CppTypeEnum.I4),_=>narrow.Layout,narrow.Sigs,_=>null)==null,"32-bit consumer cannot request whole64 bits");negative++;
        var nullable=Saved(typeof(ProbeEnum?));Check(Pack(nullable)==null,"Nullable padding became integer bits");negative++;
        Console.WriteLine($"TWO_INT32_PACKING_PASS positive={positive} negative={negative} emitted_bodies={emitted} runtime={runtime} actual_original_hits_not_claimed=true");
    }
    static int Emit(Fixture f,HExpr packed,bool signed)
    {
        string name="PairPacking_"+Guid.NewGuid().ToString("N");
        using var assembly=AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name,new Version(1,0)),name,ModuleKind.Dll);
        using var external=AssemblyDefinition.ReadAssembly(f.ClrType.Assembly.Location);
        var module=assembly.MainModule;
        var runtimeType=external.MainModule.GetType((f.ClrType.IsConstructedGenericType?f.ClrType.GetGenericTypeDefinition():f.ClrType).FullName!);
        TypeReference argument=module.ImportReference(runtimeType);
        if(f.ClrType.IsConstructedGenericType){var closed=new GenericInstanceType(argument);foreach(var _ in f.ClrType.GenericTypeArguments)closed.GenericArguments.Add(module.TypeSystem.Int32);argument=closed;}
        var host=new TypeDefinition("Fixture","PairProbe",TA.Public,module.TypeSystem.Object);module.Types.Add(host);
        var probe=new MethodDefinition("Pack",MA.Public|MA.Static,signed?module.TypeSystem.Int64:module.TypeSystem.UInt64);host.Methods.Add(probe);
        probe.Parameters.Add(new ParameterDefinition("value",Mono.Cecil.ParameterAttributes.None,argument));
        var model=Model();var declaration=new TypeDef{Index=0,Name="PairProbe",Namespace="Fixture",Flags=1,Assembly=new AssemblyModel{Name=name}};declaration.Sig=model.Sigs.TypeDef(declaration);
        var caller=new MethodDef{Index=0,Name="Pack",Flags=MethodDef.Static|6,DeclaringType=declaration,ReturnType=packed.Type!,Parameters=[new ParamDef{Position=0,Name="value",Type=f.Type}]};declaration.Methods=[caller];
        model.Types=[declaration,f.Definition];model.Fields=f.Definition.Fields;model.Methods=[caller,..f.Definition.Methods];
        var body=new HMethod{Method=caller};body.Locals.Add(((HLocal)f.Value).Variable);var block=new HBlock{Id=0};body.Blocks.Add(block);
        block.Statements.Add(new HAssign(f.Value,new HArg(0){Type=f.Type}));block.Statements.Add(new HReturn(packed));
        var emitter=new AssemblyEmitter(model);
        var types=(Dictionary<TypeDef,TypeDefinition>)typeof(AssemblyEmitter).GetField("_types",Private)!.GetValue(emitter)!;types[declaration]=host;types[f.Definition]=runtimeType;
        var methods=(Dictionary<MethodDef,MethodDefinition>)typeof(AssemblyEmitter).GetField("_methods",Private)!.GetValue(emitter)!;methods[caller]=probe;
        foreach(var pair in f.ProvenGetters)methods[pair.Value]=runtimeType.Methods.Single(m=>m.Name==pair.Value.Name&&m.Parameters.Count==0);
        var fields=(Dictionary<FieldDef,FieldDefinition>)typeof(AssemblyEmitter).GetField("_fields",Private)!.GetValue(emitter)!;
        foreach(var field in f.Definition.Fields)fields[field]=runtimeType.Fields.Single(x=>x.Name==field.Name);
        string? error=new BodyEmitter(emitter,model).Emit(caller,body);Check(error==null,"Complete production emission failed: "+error);
        Check(!probe.Body.Instructions.Any(i=>i.OpCode.Code is Code.Castclass or Code.Ldobj or Code.Cpblk),"Emission introduced a whole-value bitcast or unsafe memory operation");
        if(f.ClrType==typeof(Point))Check(!probe.Body.Instructions.Any(i=>i.OpCode.Code==Code.Ldfld),"Private fields leaked into emitted body");
        using var stream=new MemoryStream();assembly.Write(stream);var loaded=Assembly.Load(stream.ToArray());var method=loaded.GetType(host.FullName,true)!.GetMethod("Pack")!;
        int[] values=[int.MinValue,int.MaxValue,-1,0,1,0x12345678,unchecked((int)0x87654321u)];int count=0;byte[] bytes=new byte[8];
        foreach(int x in values)foreach(int y in values)
        {
            BinaryPrimitives.WriteInt32LittleEndian(bytes,x);BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(4),y);
            object argumentValue=f.ClrType==typeof(Point)?(object)new Point(x,y):(x,y);
            object result=method.Invoke(null,[argumentValue])!;ulong bits=result is long integer?unchecked((ulong)integer):(ulong)result;
            Check(bits==BinaryPrimitives.ReadUInt64LittleEndian(bytes),"Whole emitted packing changed sign, lane, or bit pattern");count++;
        }
        return count;
    }
}
