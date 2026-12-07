using System.Collections.Concurrent;
using System.Reflection;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

internal sealed class ManagedReadRouteFixture
{
    internal const BindingFlags Hidden = BindingFlags.Instance | BindingFlags.NonPublic;
    internal readonly ManagedReadRouteElf Native;
    internal readonly Il2CppModel Model;
    internal readonly ProgramAnalysis Analysis;
    internal readonly MethodPipeline Pipeline;
    internal readonly TypeDef Object, ValueType, EnumType, Source, Value, Wrapper, Status, Host;
    internal readonly FieldDef Task, SourceField, TokenField;
    internal readonly MethodDef InterfaceStatus, InterfaceResult, Forwarder, Completed, Result, Caller, Observe;
    internal readonly MethodDef? StatusGetter;
    internal readonly TypeSig Integer, Short, Boolean, Void;
    internal HMethod CompletedBody = null!, ResultBody = null!, ForwarderBody = null!, Baseline = null!, Body = null!;
    internal HMethod? StatusGetterBody;
    internal ManagedValueReadBoundary Boundary = null!;
    internal readonly bool IsStatus, InitializationEnabled;
    internal readonly bool DirectStatus, StatusInitialization;
    internal readonly TypeDef? RuntimeOwner, RuntimeHandle, InitializationTarget;
    internal readonly MethodDef? RuntimeInitialization;
    internal string BuildStage { get; private set; } = "constructed";

    internal ManagedReadRouteFixture(bool status, bool build = true, int sourceRegister = 19, bool reverse = false, bool wideCount = true,
        bool joinTokenRead = false, bool classInitialization = false, bool directStatus = false,
        bool statusInitialization = false)
    {
        if (directStatus && (!status || !classInitialization) || statusInitialization && !directStatus)
            throw new ArgumentException("direct status requires the complete initialized public reader fixture");
        IsStatus = status; InitializationEnabled = classInitialization;
        DirectStatus = directStatus; StatusInitialization = statusInitialization;
        Native = new(status,sourceRegister,reverse,wideCount,joinTokenRead,classInitialization,directStatus,statusInitialization);
        var md = typeof(MetadataFile).GetConstructor(Hidden, null, [typeof(byte[]),typeof(int),typeof(int)],null)!;
        var bin = typeof(Il2CppBinary).GetConstructor(Hidden,null,[typeof(NativeImage),typeof(int)],null)!;
        Model = new Il2CppModel(Native.Image,(MetadataFile)md.Invoke([Array.Empty<byte>(),31,MetaVersion.V31_1]),
            (Il2CppBinary)bin.Invoke([Native.Image,MetaVersion.V31_1]));
        Integer=Model.Sigs.Primitive(Il2CppTypeEnum.I4);Short=Model.Sigs.Primitive(Il2CppTypeEnum.I2);
        Boolean=Model.Sigs.Primitive(Il2CppTypeEnum.Boolean);Void=Model.Sigs.Primitive(Il2CppTypeEnum.Void);
        var core=new AssemblyModel { Name="System.Private.CoreLib",ImageName="System.Private.CoreLib.dll" };
        var own=new AssemblyModel { Name="PublicReadRouteFixture",ImageName="PublicReadRouteFixture.dll" };
        var types=new List<TypeDef>();
        TypeDef Type(string space,string name,AssemblyModel assembly,uint flags,bool value=false)
        {
            var t=new TypeDef { Index=types.Count,Token=(uint)(0x02000001+types.Count),Namespace=space,Name=name,
                Assembly=assembly,Flags=flags,IsValueType=value };
            t.Sig=Model.Sigs.TypeDef(t);types.Add(t);assembly.Types.Add(t);return t;
        }
        Object=Type("System","Object",core,1);
        ValueType=Type("System","ValueType",core,1);ValueType.BaseType=Object.Sig;
        EnumType=Type("System","Enum",core,1);EnumType.BaseType=ValueType.Sig;
        Source=Type("RouteFixture","Source",own,1|TypeDef.Interface|TypeDef.Abstract);
        uint structure=1|TypeDef.SequentialLayout|TypeDef.Sealed|TypeDef.BeforeFieldInit;
        Value=Type("RouteFixture","Value",own,structure,true);Value.BaseType=ValueType.Sig;
        Wrapper=Type("RouteFixture","Wrapper",own,structure,true);Wrapper.BaseType=ValueType.Sig;
        Value.Sizes=Wrapper.Sizes=new RawTypeSizes(32,16,0,0);
        Status=Type("RouteFixture","Status",own,structure,true);Status.BaseType=EnumType.Sig;
        Status.IsEnum=true;Status.EnumUnderlyingType=Integer;Status.Sizes=new RawTypeSizes(20,4,0,0);
        Host=Type("RouteFixture","Host",own,1|TypeDef.Sealed);Host.BaseType=Object.Sig;
        if(classInitialization)
        {
            RuntimeOwner=Type("System.Runtime.CompilerServices","RuntimeHelpers",core,1);RuntimeOwner.BaseType=Object.Sig;
            RuntimeHandle=Type("System","RuntimeTypeHandle",core,structure,true);RuntimeHandle.BaseType=ValueType.Sig;
            RuntimeHandle.Sizes=new RawTypeSizes(24,8,0,0);
            InitializationTarget=Type("RouteFixture","InitializationTarget",own,1|TypeDef.Sealed);
            InitializationTarget.BaseType=Object.Sig;InitializationTarget.HasStaticConstructor=true;
        }
        SourceField=new FieldDef { Index=0,Token=0x04000001,Name="source",DeclaringType=Value,Type=Source.Sig,Offset=16,Attrs=33 };
        TokenField=new FieldDef { Index=1,Token=0x04000002,Name="token",DeclaringType=Value,Type=Short,Offset=24,Attrs=33 };
        Task=new FieldDef { Index=2,Token=0x04000003,Name="task",DeclaringType=Wrapper,Type=Value.Sig,Offset=16,Attrs=33 };
        var underlying=new FieldDef { Index=3,Token=0x04000004,Name="value__",DeclaringType=Status,Type=Integer,Offset=16,Attrs=6 };
        Value.Fields=[SourceField,TokenField];Wrapper.Fields=[Task];Status.Fields=[underlying];
        var methods=new List<MethodDef>();
        MethodDef Method(TypeDef owner,string name,TypeSig result,ushort flags,ulong address=0,ushort slot=MethodDef.InvalidSlot,params TypeSig[] parameters)
        {
            var method=new MethodDef { Index=methods.Count,Token=(uint)(0x06000001+methods.Count),Name=name,DeclaringType=owner,
                ReturnType=result,Flags=flags,Address=address,Slot=slot,Parameters=parameters.Select((t,i)=>new ParamDef { Position=i,Type=t,Name="p"+i }).ToArray() };
            methods.Add(method);return method;
        }
        ushort declaration=6|MethodDef.Virtual|MethodDef.Abstract|MethodDef.NewSlot|128;
        InterfaceStatus=Method(Source,"ReadStatus",Status.Sig,declaration,slot:0,parameters:[Short]);
        // The original v31 metadata distinguishes the public result declaration
        // (slot 2, abstract/public) from the private final bridge (slot 5).
        // The bridge's own native body dispatches the public slot; it is not
        // an abstract interface declaration or a concrete vtable entry.
        InterfaceResult=Method(Source,"ReadResult",Void,declaration,slot:2,parameters:[Short]);
        Forwarder=Method(Source,"FinalForwarder",Void,225,ManagedReadRouteElf.Forwarder,5,Short);
        Completed=Method(Wrapper,"get_Finished",Boolean,2182,ManagedReadRouteElf.Completed);
        Result=Method(Wrapper,"Finish",Void,134,ManagedReadRouteElf.Result);
        Caller=Method(Host,"Run",Integer,6|MethodDef.Static,ManagedReadRouteElf.Caller,parameters:[Wrapper.Sig,Integer,Boolean]);
        Observe=Method(Host,"Observe",Integer,6|MethodDef.Static,ManagedReadRouteElf.Observe,parameters:[Model.Sigs.ByRef(Wrapper.Sig),Integer]);
        if(directStatus)
        {
            StatusGetter=Method(Value,"get_State",Status.Sig,2182,ManagedReadRouteElf.StatusGetter);
            Value.Methods=[StatusGetter];Value.Properties=[new PropertyDef {DeclaringType=Value,Getter=StatusGetter}];
        }
        if(classInitialization)
        {
            RuntimeInitialization=Method(RuntimeOwner!,"RunClassConstructor",Void,6|MethodDef.Static|MethodDef.HideBySig,
                parameters:[RuntimeHandle!.Sig]);RuntimeOwner!.Methods=[RuntimeInitialization];
        }
        Source.Methods=[InterfaceStatus,InterfaceResult,Forwarder];Wrapper.Methods=[Completed,Result];Host.Methods=[Caller,Observe];
        Wrapper.Properties=[new PropertyDef { DeclaringType=Wrapper,Getter=Completed }];
        Source.VTable=[]; // The original IUniTaskSource declaration has no raw vtable.
        Model.Types=types.ToArray();Model.Methods=methods.ToArray();Model.Fields=[SourceField,TokenField,Task,underlying];Model.Assemblies=[core,own];
        foreach (MethodDef method in methods.Where(m=>m.Address!=0)) Model.MethodsByAddress.Add(method.Address,[method]);
        var names=(Dictionary<string,TypeDef>)typeof(Il2CppModel).GetField("_typesByName",Hidden)!.GetValue(Model)!;
        foreach (TypeDef type in types) names.Add(type.FullName,type);
        var usages=(ConcurrentDictionary<ulong,MetadataUsage?>)typeof(Il2CppModel).GetField("_usageCache",Hidden)!.GetValue(Model)!;
        usages[ManagedReadRouteElf.InterfaceSlot]=new MetadataUsage(UsageKind.TypeInfo,Source.Index) { Type=Source.Sig };
        if(classInitialization) usages[ManagedReadRouteElf.ClassSlot]=new MetadataUsage(UsageKind.TypeInfo,InitializationTarget!.Index) {Type=InitializationTarget.Sig};
        var helpers=new RuntimeHelpers();
        helpers.Add(ManagedReadRouteElf.Lookup,new HelperInfo(HelperKind.InterfaceInvokeDataEntry,3,false,true,"synthetic registered original entry contract"));
        Analysis=new ProgramAnalysis(Model,helpers);
        if(classInitialization)
        {
            ManagedValueReadRouteV17Cases.Check(RuntimeInitialization!=null&&
                ReferenceEquals(FrameworkClassConstructor.MethodFor(Model),RuntimeInitialization)&&
                !FrameworkClassConstructor.IsReferenceOnly(Model,RuntimeInitialization)&&
                ReferenceEquals(Model.Methods[RuntimeInitialization.Index],RuntimeInitialization)&&
                RuntimeOwner!.Methods is [var runtime]&&ReferenceEquals(runtime,RuntimeInitialization),
                "the fixture uses its actual original runtime MethodDef; no CWT reference-only descriptor is weakly remapped");
            _=Arm64ClassConstructorShape.Add(Native.Image,Analysis.Klass,Analysis.Context.IsManaged,helpers,Analysis.Context.FunctionStarts);
            ManagedValueReadRouteV17Cases.Check(Native.Image.Exports.TryGetValue("il2cpp_runtime_class_init",out ulong api)&&
                api==ManagedReadRouteElf.ClassApi&&
                helpers.At(ManagedReadRouteElf.ClassAlias)?.Kind==HelperKind.RuntimeClassConstructor,
                "parsed complete ELF API and alias enter the existing effectful recognizer");
        }
        Pipeline=new MethodPipeline(Analysis);Boundary=new(Pipeline,Analysis);
        ManagedValueReadRouteV17Cases.Check(InterfaceResult.IsAbstract&&(InterfaceResult.Flags&MethodDef.AccessMask)==6&&
            Forwarder.Flags==225&&!Forwarder.IsAbstract&&Forwarder.Slot==5&&Source.VTable.Length==0&&
            ReferenceEquals(ClosedInterfaceDispatchContract.Select(Model,Source.Sig,Source.Sig,2)?.Method,InterfaceResult)&&
            ClosedInterfaceDispatchContract.Select(Model,Source.Sig,Source.Sig,5)==null,
            "original public declaration and private final bridge remain separate; private dispatch is not authorized as an abstract slot");
        if (build) Build();
    }

    internal void Build()
    {
        HMethod Core(MethodDef method)
        {
            BuildStage="core-body:0x"+method.Address.ToString("X");
            using var classInputs=InitializationEnabled&&ReferenceEquals(method,Completed)
                ? new ClassInitializationMir(method) : null;
            var observations=new List<string>();var keys=new HashSet<string>();int capped=0;
            Action<string>? oldSink=InterfaceSearchCollapseDiagnostic.DiagnosticSink;
            Func<ulong,ulong,bool>? oldSelection=InterfaceSearchCollapseDiagnostic.DiagnosticSelection;
            int oldFailures=InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
            string stage="original-core-body";
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection=(function,_)=>function==method.Address;
            InterfaceSearchCollapseDiagnostic.DiagnosticSink=text=>
            {
                using JsonDocument item=JsonDocument.Parse(text);JsonElement root=item.RootElement;
                string key=stage+"/"+root.GetProperty("call_pc").GetString()+"/"+
                    root.GetProperty("phase").GetString()+"/"+root.GetProperty("gate").GetString();
                if(!keys.Add(key))return;
                if(observations.Count<48)observations.Add(stage+": "+text);else capped++;
            };
            try
            {
                HMethod? body=Pipeline.CoreBody(method);
                if (body==null)
                {
                    // Each matrix case gets only its original Build. A failed
                    // CoreBody is not rebuilt for diagnostics; absent HIR is
                    // explicit in the per-case evidence emitted by the runner.
                    string evidence=JsonSerializer.Serialize(new {
                        function=$"0x{method.Address:X}", observations, capped,
                        klass=new {Analysis.Klass.InterfaceOffsets,Analysis.Klass.InterfaceOffsetsCount,
                            Analysis.Klass.VTable,Analysis.Klass.VTableEntrySize},
                        hir_available=false,diagnostic_rebuilds=0});
                    throw new InvalidOperationException("actual native Lift/Normalizer/Builder CoreBody failed for "+method.FullName+
                        "\nNATIVE_CORE_FAILURE_EVIDENCE "+evidence);
                }
                ManagedValueReadRouteV17Cases.Check(body.Problems.Count==0&&body.UnidentifiedNativeCalls.Count==0,
                    "complete real synthetic core: "+method.FullName+"\n"+HirPrinter.Print(body));
                return body;
            }
            finally
            {
                InterfaceSearchCollapseDiagnostic.DiagnosticSink=oldSink;
                InterfaceSearchCollapseDiagnostic.DiagnosticSelection=oldSelection;
                ManagedValueReadRouteV17Cases.Check(ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSink,oldSink)&&
                    ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSelection,oldSelection)&&
                    InterfaceSearchCollapseDiagnostic.DiagnosticFailures==oldFailures,
                    "synthetic native first-gate observation restores both hooks without swallowed failures");
            }
        }
        CompletedBody=Core(Completed);ResultBody=Core(Result);ForwarderBody=Core(Forwarder);
        if(StatusGetter!=null)StatusGetterBody=Core(StatusGetter);
        ManagedValueReadRouteV17Cases.Check(InitializationEnabled || ManagedValueReadBoundaryProof.Match(CompletedBody,Task,SourceField,TokenField,
            ManagedValueReadBoundaryProof.Kind.IsCompleted,out MethodDef? status)&&ReferenceEquals(status,InterfaceStatus),
            "actual native completed reader proves every path\n"+HirPrinter.Print(CompletedBody));
        ManagedValueReadRouteV17Cases.Check(ManagedValueReadBoundaryProof.Match(ResultBody,Task,SourceField,TokenField,
            ManagedValueReadBoundaryProof.Kind.GetResult,out MethodDef? result)&&ReferenceEquals(result,InterfaceResult),
            "actual native result reader proves every path\n"+HirPrinter.Print(ResultBody));
        ManagedValueReadRouteV17Cases.Check(ManagedValueReadBoundaryProof.MatchFinalForwarder(ForwarderBody,InterfaceResult,Source.Sig,Short),
            "actual native final forwarder proves exact this/token and one invocation\n"+HirPrinter.Print(ForwarderBody));
        foreach (MethodDef method in new[]{Completed,Result,Forwarder}.Where(m=>!InitializationEnabled||!ReferenceEquals(m,Completed)))
            ManagedValueReadRouteV17Cases.Check(UnusedMethodInfoInput.CaptureReadBoundaryNative(Analysis,method)?.Invoke()==true,
                "parsed ELF/FDE/code snapshot is live for "+method.Name);
        if(InitializationEnabled) _=CaptureContract();
        // CoreBody is the shared read-only baseline. Rebuild the caller through
        // the production fresh-body API before any consumer or negative mutates
        // it; apply exactly the same parameter normalization as CoreBody.
        Baseline=Core(Caller);
        BuildStage="fresh-core-body:0x"+Caller.Address.ToString("X");
        Body=Pipeline.FreshCoreBody(Caller)??throw new InvalidOperationException("actual fresh native caller CoreBody failed");
        BuildStage="whole-parameters";
        new InlineFolding(Pipeline,Analysis).WholeParameters(Body);
        var baselineExpressions=new HashSet<HExpr>();var freshExpressions=new HashSet<HExpr>();
        ManagedValueReadRouteV17Cases.Check(InlineProofTraversal.TryVisit(Baseline,e=>baselineExpressions.Add(e))&&
            InlineProofTraversal.TryVisit(Body,e=>freshExpressions.Add(e))&&!ReferenceEquals(Baseline,Body)&&
            !Baseline.Blocks.Intersect(Body.Blocks).Any()&&!Baseline.Locals.Intersect(Body.Locals).Any()&&
            !Baseline.Blocks.SelectMany(b=>b.Statements).Intersect(Body.Blocks.SelectMany(b=>b.Statements)).Any()&&
            !baselineExpressions.Overlaps(freshExpressions)&&HirPrinter.Print(Baseline)==HirPrinter.Print(Body)&&
            Body.Problems.Count==0&&Body.UnidentifiedNativeCalls.Count==0,
            "fresh and shared native caller graphs are independent and initially identical\n"+HirPrinter.Print(Body));
        ManagedValueReadRouteV17Cases.Check(Body.FrameTypes.Values.Any(t=>ReferenceEquals(t,Wrapper.Sig)),
            "actual Builder frame typing retains the wrapper from the declared byref argument\n"+HirPrinter.Print(Body));
        if(DirectStatus)
            ManagedValueReadRouteV17Cases.Check(Expressions().OfType<HCall>().Count(c=>ReferenceEquals(c.Method,StatusGetter))==1&&
                Expressions().OfType<HCall>().Single(c=>ReferenceEquals(c.Method,StatusGetter)).This is
                    HField {Object:HLocal} field&&ReferenceEquals(field.Field,Task)&&
                !Expressions().OfType<HCall>().Any(c=>ReferenceEquals(c.Method,Completed)),
                "actual native BL recovers the original public status call and wrapper field receiver before the new consumer\n"+HirPrinter.Print(Body));
        else
            ManagedValueReadRouteV17Cases.Check(Expressions().OfType<HCall>().Count(c=>
                ReferenceEquals(c.Method,IsStatus?InterfaceStatus:InterfaceResult)&&c.Virtual)==1&&
                !Expressions().OfType<HCall>().Any(c=>ReferenceEquals(c.Method,Forwarder)),
                "native interface lookup selects the public declaration; CoreBody does not invent a private bridge target\n"+HirPrinter.Print(Body));
        BuildStage="complete";
    }

    internal object CaptureContract()
    {
        const string trace="REWIND_TRACE_MANAGED_VALUE_READ_BOUNDARY";
        string? previous=Environment.GetEnvironmentVariable(trace);
        object? result;
        // Observe the original single call. The three cores below already
        // exist; failure diagnostics must not rebuild a callee or caller.
        try
        {
            if(InitializationEnabled)Environment.SetEnvironmentVariable(trace,"1");
            result=typeof(ManagedValueReadBoundary).GetMethod("ContractOf",Hidden)!.Invoke(Boundary,[Wrapper]);
        }
        finally
        {
            if(InitializationEnabled)Environment.SetEnvironmentVariable(trace,previous);
        }
        if(result==null)
            Console.Error.WriteLine("PUBLIC_READ_CONTRACT_FAILURE "+JsonSerializer.Serialize(new {
                schema="rewind.public-read-contract-failure.v1",status=IsStatus,class_initialization=InitializationEnabled,
                stage=BuildStage,native_pins=Native.OriginalNativePins,diagnostic_rebuilds=0,
                cores=new[]{CompletedBody,ResultBody,ForwarderBody}.Select(core=>new {
                    method_index=core.Method.Index,method_token=$"0x{core.Method.Token:X8}",
                    native_start=$"0x{core.Method.Address:X}",hir=HirPrinter.Print(core),
                    evaluations=core.Blocks.SelectMany((block,index)=>block.Statements.OfType<HEval>()
                        .Where(s=>s.Expression is HCall).Select(statement=> {
                            var call=(HCall)statement.Expression;
                            return new {block=index,scope=block.Scope,pc=$"0x{statement.Address:X}",
                                method_index=call.Method.Index,method_token=$"0x{call.Method.Token:X8}",
                                call.Method.Flags,call.Method.ImplFlags,call.Method.Slot,
                                original_runtime_method=ReferenceEquals(call.Method,RuntimeInitialization),
                                return_type_identity=ReferenceEquals(call.Type,call.Method.ReturnType),
                                this_absent=call.This==null,call.Virtual,constrained=call.Constrained?.Key,
                                declaring=call.DeclaringType?.Key,method_arguments=call.MethodArguments.Length,
                                argument_types=call.Arguments.Select(a=>a.Type?.Key).ToArray(),
                                formal_types=call.Method.Parameters.Select(p=>p.Type.Key).ToArray(),
                                type_tokens=call.Arguments.OfType<HTypeExpr>().Select(t=>new {
                                    op=t.Op.ToString(),target=t.Target.Key,type=t.Type?.Key,operand_absent=t.Operand==null,
                                    original_target=ReferenceEquals(t.Target,InitializationTarget?.Sig)}).ToArray()};
                        })).ToArray()
                }).ToArray()
            }));
        ManagedValueReadRouteV17Cases.Check(result!=null,"entire existing native/ABI/metadata/public body contract succeeds before mutation");
        return result!;
    }

    // Observe the existing Normalizer decision in this one original Core call.
    // Neither the observer nor its selector runs a proof or changes the graph.
    private sealed class ClassInitializationMir : IDisposable
    {
        private const string Phase="post-slot-canonicalization/pre-class-init";
        private const int MaxSnapshots=8, MaxBytes=4*1024*1024;
        private readonly MethodDef _method;
        private readonly Action<object>? _previousObserver=A64Lifter.ExceptionPlanObserver;
        private readonly Func<ulong,bool>? _previousSelector=A64Lifter.ExceptionPlanObserveFunction;
        private readonly long _failuresBefore=A64Lifter.ExceptionPlanObservationFailures;
        private readonly Action<object> _observer;
        private readonly Func<ulong,bool> _selector;
        private readonly List<(int Sequence,string Json)> _snapshots=[];
        private int _observed,_capped,_bytes,_callbackFailures,_incomplete;
        private bool _forwardPrevious,_captureSelected;

        internal ClassInitializationMir(MethodDef method)
        {
            _method=method;_selector=Select;_observer=Observe;
            A64Lifter.ExceptionPlanObserveFunction=_selector;
            A64Lifter.ExceptionPlanObserver=_observer;
        }
        private bool Select(ulong function)
        {
            bool previous=false;
            try { previous=_previousObserver!=null&&(_previousSelector?.Invoke(function)??false); }
            catch(Exception) { _callbackFailures++; }
            // Assigned after the old selector returns, including any nested
            // observations it caused. Each old selector is called only once.
            _forwardPrevious=previous;
            _captureSelected=function==_method.Address;
            return previous||_captureSelected;
        }
        private void Observe(object payload)
        {
            bool forward=_forwardPrevious,capture=_captureSelected;
            try
            {
                if(capture)
                {
                string json=JsonSerializer.Serialize(payload);
                using JsonDocument document=JsonDocument.Parse(json);
                JsonElement root=document.RootElement;
                if(root.GetProperty("function").GetString()==$"0x{_method.Address:X}"&&
                    root.GetProperty("stage").GetString()==Phase)
                {
                    int sequence=++_observed;
                    JsonElement data=root.GetProperty("data");
                    if(!data.GetProperty("complete").GetBoolean()||data.GetProperty("truncated").GetBoolean())_incomplete++;
                    int bytes=System.Text.Encoding.UTF8.GetByteCount(json);
                    if(_snapshots.Count==MaxSnapshots||bytes>MaxBytes-_bytes)_capped++;
                    else { _snapshots.Add((sequence,json));_bytes+=bytes; }
                }
                }
            }
            catch(Exception) { _callbackFailures++; }
            if(forward&&_previousObserver is { } previous)
                try { previous(payload); } catch(Exception) { _callbackFailures++; }
        }
        public void Dispose()
        {
            bool owned=ReferenceEquals(A64Lifter.ExceptionPlanObserver,_observer)&&
                ReferenceEquals(A64Lifter.ExceptionPlanObserveFunction,_selector);
            A64Lifter.ExceptionPlanObserver=_previousObserver;
            A64Lifter.ExceptionPlanObserveFunction=_previousSelector;
            bool restored=ReferenceEquals(A64Lifter.ExceptionPlanObserver,_previousObserver)&&
                ReferenceEquals(A64Lifter.ExceptionPlanObserveFunction,_previousSelector);
            long failureDelta=A64Lifter.ExceptionPlanObservationFailures-_failuresBefore;
            // Printing and assertions occur outside the passive callbacks. The
            // complete producer payload is retained in original event order.
            foreach(var snapshot in _snapshots)
                Console.Error.WriteLine("PUBLIC_READ_CLASS_INIT_MIR "+JsonSerializer.Serialize(new {
                    ordinal=snapshot.Sequence,payload=JsonSerializer.Deserialize<JsonElement>(snapshot.Json)}));
            Console.Error.WriteLine("PUBLIC_READ_CLASS_INIT_MIR_RECEIPT "+JsonSerializer.Serialize(new {
                schema="rewind.public-read-class-init-mir.v1",original_method_index=_method.Index,
                original_method_token=$"0x{_method.Token:X8}",original_native_start=$"0x{_method.Address:X}",
                phase=Phase,observed=_observed,saved=_snapshots.Count,saved_bytes=_bytes,
                saved_ordinals=_snapshots.Select(s=>s.Sequence).ToArray(),capped=_capped,
                producer_incomplete=_incomplete,callback_failures=_callbackFailures,producer_failure_delta=failureDelta,
                max_snapshots=MaxSnapshots,max_bytes=MaxBytes,owned,restored,
                no_events=_observed==0,complete=_observed>0&&_capped==0&&_incomplete==0&&_callbackFailures==0&&failureDelta==0,
                extra_CoreBody=0,extra_Lift=0,extra_Current=0,semantic_credit=0}));
            ManagedValueReadRouteV17Cases.Check(owned&&restored&&_callbackFailures==0&&failureDelta==0,
                "class initialization MIR observation restores both hooks without callback failures");
        }
    }
    internal int Fold()=>Boundary.Run(Body);
    internal IEnumerable<HExpr> Expressions()
    {
        var values=new List<HExpr>();if(!InlineProofTraversal.TryVisit(Body,values.Add))throw new InvalidOperationException("unknown fixture HIR");return values;
    }
    internal (HBlock Guard,HAssign Assign,HBranch Branch,HBlock Empty,HBlock Used) Diamond()
    {
        foreach(HBlock block in Body.Blocks)
            if(block.Statements is [..,HAssign {Target:HLocal local} assign,HBranch branch]&&
               assign.Value is HField field&&ReferenceEquals(field.Field,SourceField)&&
               ManagedValueReadBoundaryProof.NullCondition(branch.Condition,local.Variable,out bool whenNull))
                return(block,assign,branch,whenNull?branch.WhenTrue:branch.WhenFalse,whenNull?branch.WhenFalse:branch.WhenTrue);
        throw new InvalidOperationException("actual Builder retained source-null diamond missing\n"+HirPrinter.Print(Body));
    }
}
