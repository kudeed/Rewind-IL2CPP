using System.Reflection;
using Mono.Cecil;
using Mono.Cecil.Cil;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Output;
using ModelType=Rewind.Model.TypeDef;
using ModelMethod=Rewind.Model.MethodDef;
using ModelField=Rewind.Model.FieldDef;

internal static class ManagedReadRouteRuntime
{
    internal static int Compare(ManagedReadRouteFixture fixture,HMethod before,HMethod after)
    {
        var original=Build(fixture,before);var restored=Build(fixture,after);int checkedCases=0;
        foreach(bool source in new[]{false,true})
        foreach(bool resume in new[]{false,true})
        foreach(int status in new[]{0,1,2,3})
        foreach(bool throws in new[]{false,true})
        foreach(short token in new short[]{-7,0,32767})
        {
            string a=original(source,resume,status,throws,token,13),b=restored(source,resume,status,throws,token,13);
            ManagedValueReadRouteV17Cases.Check(a==b,$"CLR before/after effects and returned copy: source={source},resume={resume},status={status},throw={throws},token={token}: {a} / {b}");
            string expected=resume?"ok:19":source&&throws?"InvalidOperationException:original-reader":
                "ok:"+(fixture.IsStatus&&source&&status==0?91:18);
            string events="observe"+(resume||!source?"":fixture.IsStatus?",status:"+token:",result:"+token);
            ManagedValueReadRouteV17Cases.Check(b==events+"|"+expected,
                "each original observation/call/exception and the observable Phi copy occur in their original order: "+b);
            checkedCases++;
        }
        return checkedCases;
    }

    internal static int CompareInitialization(ManagedReadRouteFixture fixture,HMethod before,HMethod after)
    {
        var scenarios=new List<(bool Source,bool Resume,bool InitThrows,bool ReaderThrows,int Status,short Token)>();
        foreach(bool source in new[]{false,true})
        foreach(bool resume in new[]{false,true})
        foreach(bool initThrows in new[]{false,true})
        foreach(bool readerThrows in new[]{false,true})
            scenarios.Add((source,resume,initThrows,readerThrows,0,(short)(readerThrows?-7:32767)));
        scenarios.Add((true,false,false,false,1,-7));
        scenarios.Add((true,false,false,false,1,32767));
        foreach(var c in scenarios)
        {
            // Each pair has new real CLR type state. A second invocation on the
            // same pair checks once-only initialization and cached exceptions.
            var original=Build(fixture,before,c.InitThrows);var restored=Build(fixture,after,c.InitThrows);
            for(int repeat=0;repeat<2;repeat++)
            {
                string a=original(c.Source,c.Resume,c.Status,c.ReaderThrows,c.Token,13);
                string b=restored(c.Source,c.Resume,c.Status,c.ReaderThrows,c.Token,13);
                PublicReadClassInitializationCases.Check(a==b,"complete emitted caller/callee retain initialization order and failure: "+a+" / "+b);
                bool initializes=fixture.IsStatus&&!c.Resume;
                bool failed=initializes&&c.InitThrows;
                string events="observe"+(initializes&&repeat==0?",init":"")+
                    (!c.Resume&&!failed&&c.Source?(fixture.IsStatus?",status:":",result:")+c.Token:"");
                string result=c.Resume?"ok:19":failed?"TypeInitializationException:original-initializer":
                    c.Source&&c.ReaderThrows?"InvalidOperationException:original-reader":
                    "ok:"+(fixture.IsStatus&&c.Source&&c.Status==0?91:18);
                PublicReadClassInitializationCases.Check(b==events+"|"+result,
                    "independent oracle: no eager, missing, reordered, repeated, or swallowed initialization: "+b);
            }
        }
        return scenarios.Count;
    }

    private static Func<bool,bool,int,bool,short,int,string> Build(ManagedReadRouteFixture fixture,HMethod body,
        bool initializationThrows=false)
    {
        string name="PublicReadRoutes_"+Guid.NewGuid().ToString("N");
        using var assembly=AssemblyDefinition.CreateAssembly(new AssemblyNameDefinition(name,new Version(1,0)),name,ModuleKind.Dll);
        ModuleDefinition module=assembly.MainModule;
        var emitter=new AssemblyEmitter(fixture.Model);
        const BindingFlags hidden=BindingFlags.Instance|BindingFlags.NonPublic;
        T Map<T>(string field)=>(T)typeof(AssemblyEmitter).GetField(field,hidden)!.GetValue(emitter)!;
        var types=Map<Dictionary<ModelType,TypeDefinition>>("_types");
        var methods=Map<Dictionary<ModelMethod,MethodDefinition>>("_methods");
        var fields=Map<Dictionary<ModelField,FieldDefinition>>("_fields");
        // The executable oracle emits only its own synthetic assembly, but the
        // production BodyEmitter can import model core types in post-processing.
        // Bind those declarations to real CLR definitions, never same-named
        // types fabricated inside this output module.
        using var core=AssemblyDefinition.ReadAssembly(typeof(object).Assembly.Location);
        var coreTypes=new List<(ModelType Model,Type Runtime)> { (fixture.Object,typeof(object)),
            (fixture.ValueType,typeof(ValueType)),(fixture.EnumType,typeof(Enum)) };
        if(fixture.InitializationEnabled)
        {
            coreTypes.Add((fixture.RuntimeOwner!,typeof(System.Runtime.CompilerServices.RuntimeHelpers)));
            coreTypes.Add((fixture.RuntimeHandle!,typeof(RuntimeTypeHandle)));
        }
        foreach(var (modelType,runtimeType) in coreTypes)
        {
            ManagedValueReadRouteV17Cases.Check(modelType.FullName==runtimeType.FullName&&
                modelType.Assembly.Name==core.Name.Name&&runtimeType.Assembly.GetName().FullName==core.Name.FullName,
                "synthetic external declaration has the exact current CLR core identity: "+modelType.FullName);
            TypeDefinition definition=core.MainModule.GetType(runtimeType.FullName!)??
                throw new InvalidOperationException("current CLR core type is missing: "+runtimeType.FullName);
            types.Add(modelType,definition);
            TypeReference imported=emitter.Import(module,modelType);
            ManagedValueReadRouteV17Cases.Check(imported.FullName==runtimeType.FullName&&
                imported.Scope is AssemblyNameReference scope&&scope.FullName==core.Name.FullName&&
                !module.Types.Any(t=>t.FullName==modelType.FullName),
                "external core type imports with its real assembly scope: "+modelType.FullName);
        }
        ManagedValueReadRouteV17Cases.Check(fixture.Model.Types.Where(t=>!ReferenceEquals(t.Assembly,fixture.Host.Assembly))
            .All(types.ContainsKey),"every external model type has an explicit runtime mapping");
        foreach(ModelType original in fixture.Model.Types.Where(t=>ReferenceEquals(t.Assembly,fixture.Host.Assembly)))
        {
            // The dispatch source is a concrete synthetic virtual provider for
            // the executable oracle. Model interface identity/slots and all
            // native/ABI proofs remain unchanged. This is a behavior comparison,
            // not a foreign-private-access or native machine execution claim.
            var definition=new TypeDefinition(original.Namespace,original.Name,
                Mono.Cecil.TypeAttributes.Public|(original.IsEnum?Mono.Cecil.TypeAttributes.Sealed|Mono.Cecil.TypeAttributes.AutoLayout:
                    original.IsValueType?Mono.Cecil.TypeAttributes.Sealed|Mono.Cecil.TypeAttributes.SequentialLayout:Mono.Cecil.TypeAttributes.Class),
                emitter.Import(module,original.IsEnum?fixture.EnumType:original.IsValueType?fixture.ValueType:fixture.Object));
            module.Types.Add(definition);types.Add(original,definition);
        }
        foreach(ModelField original in fixture.Model.Fields)
        {
            // The baseline intentionally exposes the synthetic original fields;
            // accessibility is separately tested by the unmodified Model proof.
            var attributes=Mono.Cecil.FieldAttributes.Public;
            if(original.DeclaringType.IsEnum)attributes|=Mono.Cecil.FieldAttributes.SpecialName|Mono.Cecil.FieldAttributes.RTSpecialName;
            else attributes|=Mono.Cecil.FieldAttributes.InitOnly;
            var field=new FieldDefinition(original.Name,attributes,emitter.Import(module,original.Type));
            types[original.DeclaringType].Fields.Add(field);fields.Add(original,field);
        }
        MethodDefinition Method(ModelMethod original)
        {
            var attributes=Mono.Cecil.MethodAttributes.Public|Mono.Cecil.MethodAttributes.HideBySig;
            if(original.IsStatic)attributes|=Mono.Cecil.MethodAttributes.Static;
            if(original.IsVirtual)attributes|=Mono.Cecil.MethodAttributes.Virtual|Mono.Cecil.MethodAttributes.NewSlot;
            if((original.Flags&ModelMethod.Final)!=0)attributes|=Mono.Cecil.MethodAttributes.Final;
            var method=new MethodDefinition(original.Name,attributes,emitter.Import(module,original.ReturnType));
            foreach(ParamDef parameter in original.Parameters)
                method.Parameters.Add(new ParameterDefinition(parameter.Name,Mono.Cecil.ParameterAttributes.None,emitter.Import(module,parameter.Type)));
            types[original.DeclaringType].Methods.Add(method);methods.Add(original,method);return method;
        }
        foreach(ModelMethod method in fixture.Model.Methods.Where(m=>ReferenceEquals(m.DeclaringType.Assembly,fixture.Host.Assembly)))Method(method);
        if(fixture.InitializationEnabled)
        {
            PublicReadClassInitializationCases.Check(fixture.RuntimeInitialization!=null&&
                ReferenceEquals(FrameworkClassConstructor.MethodFor(fixture.Model),fixture.RuntimeInitialization)&&
                !FrameworkClassConstructor.IsReferenceOnly(fixture.Model,fixture.RuntimeInitialization)&&
                ReferenceEquals(fixture.Model.Methods[fixture.RuntimeInitialization.Index],fixture.RuntimeInitialization)&&
                fixture.RuntimeOwner!.Methods is [var original]&&ReferenceEquals(original,fixture.RuntimeInitialization),
                "emission maps the proven present original declaration, never a reference-only descriptor without its catalog");
            MethodDefinition runtime=types[fixture.RuntimeOwner!].Methods.Single(m=>m.Name=="RunClassConstructor"&&
                m.IsPublic&&m.IsStatic&&!m.HasGenericParameters&&m.ReturnType.FullName=="System.Void"&&
                m.Parameters.Count==1&&m.Parameters[0].ParameterType.FullName=="System.RuntimeTypeHandle");
            MethodInfo hostRuntime=typeof(System.Runtime.CompilerServices.RuntimeHelpers).GetMethod("RunClassConstructor",
                BindingFlags.Public|BindingFlags.Static,null,[typeof(RuntimeTypeHandle)],null)!;
            PublicReadClassInitializationCases.Check(runtime.Module.Mvid==hostRuntime.Module.ModuleVersionId&&
                runtime.MetadataToken.ToUInt32()==(uint)hostRuntime.MetadataToken&&
                runtime.DeclaringType.Module.Assembly.Name.FullName==hostRuntime.DeclaringType!.Assembly.GetName().FullName,
                "exact real host core MVID/token/full identity binds the present original runtime declaration");
            methods.Add(fixture.RuntimeInitialization!,runtime);
            MethodReference importedRuntime=emitter.ImportMethod(module,fixture.RuntimeInitialization!);
            PublicReadClassInitializationCases.Check(importedRuntime.DeclaringType.Scope is AssemblyNameReference scope&&
                scope.FullName==core.Name.FullName&&importedRuntime.FullName==runtime.FullName&&
                !module.Types.Any(t=>t.FullName==fixture.RuntimeOwner!.FullName),
                "the runtime call imports the external member; no generated RuntimeHelpers substitute exists");
            var initializer=new MethodDefinition(".cctor",Mono.Cecil.MethodAttributes.Private|Mono.Cecil.MethodAttributes.Static|
                Mono.Cecil.MethodAttributes.SpecialName|Mono.Cecil.MethodAttributes.RTSpecialName,module.TypeSystem.Void);
            types[fixture.InitializationTarget!].Methods.Add(initializer);
            ILProcessor initializerIl=initializer.Body.GetILProcessor();
            initializerIl.Emit(OpCodes.Call,module.ImportReference(typeof(PublicReadRouteProbe).GetMethod(nameof(PublicReadRouteProbe.Initialize))!));
            initializerIl.Emit(OpCodes.Ret);
        }
        var constructor=new MethodDefinition(".ctor",Mono.Cecil.MethodAttributes.Public|Mono.Cecil.MethodAttributes.HideBySig|
            Mono.Cecil.MethodAttributes.SpecialName|Mono.Cecil.MethodAttributes.RTSpecialName,module.TypeSystem.Void);
        types[fixture.Source].Methods.Add(constructor);ILProcessor il=constructor.Body.GetILProcessor();
        il.Emit(OpCodes.Ldarg_0);il.Emit(OpCodes.Call,module.ImportReference(typeof(object).GetConstructor(Type.EmptyTypes)!));il.Emit(OpCodes.Ret);
        il=methods[fixture.InterfaceStatus].Body.GetILProcessor();il.Emit(OpCodes.Ldarg_1);
        il.Emit(OpCodes.Call,module.ImportReference(typeof(PublicReadRouteProbe).GetMethod(nameof(PublicReadRouteProbe.Status))!));il.Emit(OpCodes.Ret);
        il=methods[fixture.InterfaceResult].Body.GetILProcessor();il.Emit(OpCodes.Ldarg_1);
        il.Emit(OpCodes.Call,module.ImportReference(typeof(PublicReadRouteProbe).GetMethod(nameof(PublicReadRouteProbe.Result))!));il.Emit(OpCodes.Ret);
        il=methods[fixture.Observe].Body.GetILProcessor();il.Emit(OpCodes.Ldarg_1);
        il.Emit(OpCodes.Call,module.ImportReference(typeof(PublicReadRouteProbe).GetMethod(nameof(PublicReadRouteProbe.Observe))!));il.Emit(OpCodes.Ret);
        var bodyEmitter=new BodyEmitter(emitter,fixture.Model);
        var originals=new List<(ModelMethod Method,HMethod Body)> {(fixture.Completed,fixture.CompletedBody),(fixture.Result,fixture.ResultBody),
            (fixture.Forwarder,fixture.ForwarderBody),(fixture.Caller,body)};
        if(fixture.StatusGetter!=null)
            originals.Add((fixture.StatusGetter,fixture.StatusGetterBody??throw new InvalidOperationException("complete status body missing")));
        foreach(var (method,hir) in originals)
        {
            string? error=bodyEmitter.Emit(method,hir);
            ManagedValueReadRouteV17Cases.Check(error==null,"production emission of exact synthetic original body: "+method.Name+": "+error);
            ManagedValueReadRouteV17Cases.Check(!methods[method].Body.Instructions.Any(i=>i.Operand is MethodReference m&&m.DeclaringType.Name=="__Rewind"),
                "no note/gap helper is used as the behavior oracle");
        }
        using var bytes=new MemoryStream();assembly.Write(bytes);
        var loaded=System.Reflection.Assembly.Load(bytes.ToArray());
        // Enums are auto-layout CLR declarations; sequential layout is only
        // appropriate for the non-enum structs emitted by this oracle.
        Type statusType=loaded.GetType(types[fixture.Status].FullName,true)!;
        ManagedValueReadRouteV17Cases.Check(statusType.IsEnum&&statusType.IsSealed&&statusType.IsAutoLayout&&
            statusType.BaseType==typeof(Enum)&&statusType.GetEnumUnderlyingType()==typeof(int),
            "the emitted status is a valid automatic-layout Int32 enum with the real CLR base");
        Type sourceType=loaded.GetType(types[fixture.Source].FullName,true)!,valueType=loaded.GetType(types[fixture.Value].FullName,true)!,
            wrapperType=loaded.GetType(types[fixture.Wrapper].FullName,true)!;
        MethodInfo run=loaded.GetType(types[fixture.Host].FullName,true)!.GetMethod(fixture.Caller.Name)!;
        return (hasSource,resume,status,throws,token,seed)=>
        {
            object value=Activator.CreateInstance(valueType)!,wrapper=Activator.CreateInstance(wrapperType)!;
            valueType.GetField(fixture.SourceField.Name)!.SetValue(value,hasSource?Activator.CreateInstance(sourceType):null);
            valueType.GetField(fixture.TokenField.Name)!.SetValue(value,token);wrapperType.GetField(fixture.Task.Name)!.SetValue(wrapper,value);
            PublicReadRouteProbe.Reset(status,throws,initializationThrows);string result;
            try{result="ok:"+run.Invoke(null,[wrapper,seed,resume]);}
            catch(TargetInvocationException failure) when(failure.InnerException is{} inner)
            {result=fixture.InitializationEnabled&&inner is TypeInitializationException { InnerException: InvalidOperationException init }&&
                init.Message=="original-initializer"?"TypeInitializationException:original-initializer":inner.GetType().Name+":"+inner.Message;}
            return PublicReadRouteProbe.Events+"|"+result;
        };
    }
}

public static class PublicReadRouteProbe
{
    private static readonly List<string> _events=[];
    private static int _status;
    private static bool _throws, _initializationThrows;
    internal static string Events=>string.Join(",",_events);
    internal static void Reset(int status,bool throws,bool initializationThrows=false)
    {_events.Clear();_status=status;_throws=throws;_initializationThrows=initializationThrows;}
    public static void Initialize()
    {_events.Add("init");if(_initializationThrows)throw new InvalidOperationException("original-initializer");}
    public static int Observe(int seed){_events.Add("observe");return unchecked(seed+5);}
    public static int Status(short token)
    {_events.Add("status:"+token);if(_throws)throw new InvalidOperationException("original-reader");return _status;}
    public static void Result(short token)
    {_events.Add("result:"+token);if(_throws)throw new InvalidOperationException("original-reader");}
}
