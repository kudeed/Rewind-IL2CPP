using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Model;

internal static class PublicReadClassInitializationCases
{
    private const BindingFlags Hidden=BindingFlags.Instance|BindingFlags.NonPublic|BindingFlags.Public;
    private static int _checks;
    internal static void Check(bool value,string message)
    { if(!value)throw new InvalidOperationException(message);_checks++; }

    internal static void Run()
    {
        int positive=0,negative=0,current=0,runtime=0;
        foreach(bool wide in new[]{false,true})
        foreach(bool status in new[]{false,true})
        {
            var f=New(status,wide);
            string baseline=HirPrinter.Print(f.Baseline);
            HEval callee=Initialization(f.CompletedBody,f);
            object contract=f.CaptureContract();
            var proof=GetInitialization(contract);
            Check(proof!=null&&proof.Current()&&ReferenceEquals(proof.Statement,callee)&&
                ReferenceEquals(proof.FrameworkMethod,f.RuntimeInitialization)&&
                ReferenceEquals(proof.Target,f.InitializationTarget!.Sig),
                "full native completed-reader contract owns exactly the original effectful initialization");
            Check(!ManagedValueReadBoundaryProof.Match(f.CompletedBody,f.Task,f.SourceField,f.TokenField,
                    ManagedValueReadBoundaryProof.Kind.IsCompleted,out _) &&
                UnusedMethodInfoInput.CaptureReadBoundaryNative(f.Analysis,f.Completed)==null,
                "legacy pure read/native-only contracts stay closed to an effectful reader");
            Check(ManagedValueReadBoundaryProof.Match(f.ResultBody,f.Task,f.SourceField,f.TokenField,
                ManagedValueReadBoundaryProof.Kind.GetResult,out _)&&Initializations(f.ResultBody,f).Length==0,
                "the result callee remains the independently complete no-initializer original");
            HEval? caller=status?Initialization(f.Body,f):null;
            ulong originalCallPc=caller?.Address??0;
            Check(caller==null||originalCallPc==f.Native.CallerLabels["class-init-call"],
                "caller initialization retains the exact native BL operation address");
            Check(f.Fold()==1,"one complete actual Builder read route folds\n"+HirPrinter.Print(f.Body));
            Check(Initializations(f.Body,f).Length==0&&f.Expressions().OfType<HCall>().Count(c=>
                ReferenceEquals(c.Method,status?f.Completed:f.Result))==1&&
                !f.Expressions().OfType<HField>().Any(h=>ReferenceEquals(h.Field,f.Task)||
                    ReferenceEquals(h.Field,f.SourceField)||ReferenceEquals(h.Field,f.TokenField)),
                "the original public call covers the entire read and its single initializer, without private remnants");
            if(caller!=null)
                Check(!f.Body.Blocks.Any(b=>b.Statements.Contains(caller))&&
                    f.Body.Blocks.SelectMany(b=>b.Statements).OfType<HBranch>().Any(b=>b.Address==originalCallPc&&
                        b.Condition is HCall c&&ReferenceEquals(c.Method,f.Completed)),
                    "the replacement owns the initializer's original operation position, with no duplicate direct effect");
            Check(HirPrinter.Print(f.Baseline)==baseline&&proof!.Current(),
                "caller folding cannot mutate the original callee or cached baseline");
            runtime+=ManagedReadRouteRuntime.CompareInitialization(f,f.Baseline,f.Body);positive++;
        }

        void Reject(string name,Action<ManagedReadRouteFixture> mutation)
        {
            var f=New(true,true);mutation(f);string before=HirPrinter.Print(f.Body);
            int notes=f.Body.Notes.Count;
            Check(f.Fold()==0&&HirPrinter.Print(f.Body)==before&&f.Body.Notes.Count==notes,
                name+": changed effect/path cannot authorize mutation\n"+HirPrinter.Print(f.Body));negative++;
        }
        Reject("missing caller initializer",f=>Owner(f.Body,Initialization(f.Body,f)).Statements.Remove(Initialization(f.Body,f)));
        Reject("wrong caller initialized type",f=>Token(Initialization(f.Body,f)).Target=f.Value.Sig);
        Reject("same text foreign framework method",f=>
        {
            var old=Call(Initialization(f.Body,f));
            old.Method=new MethodDef { Name=old.Method.Name,DeclaringType=old.Method.DeclaringType,
                Flags=old.Method.Flags,ReturnType=old.Method.ReturnType,Parameters=old.Method.Parameters };
        });
        Reject("extra effect between initializer and read",f=>
        {
            var d=f.Diamond();
            if(d.Assign.Value is not HField {Object:HField {Object:HLocal local}})
                throw new InvalidOperationException("original wrapper field chain");
            d.Guard.Statements.Insert(d.Guard.Statements.IndexOf(d.Assign),
                new HEval(new HCall {Method=f.Observe,Arguments=[
                    new HAddressOf(new HLocal(local.Variable) {Type=local.Variable.Type})
                        {Type=f.Model.Sigs.ByRef(local.Variable.Type)},new HConst(13,f.Integer)],Type=f.Integer}));
        });
        Reject("duplicated native initialization operation",f=>
        {
            HEval e=Initialization(f.Body,f);HBlock b=Owner(f.Body,e);
            b.Statements.Insert(b.Statements.IndexOf(e),new HEval(CloneCall(Call(e))) {Address=e.Address});
        });
        Reject("initializer moved after source read",f=>
        {
            var d=f.Diamond();HEval e=Initialization(f.Body,f);Owner(f.Body,e).Statements.Remove(e);
            d.Guard.Statements.Insert(d.Guard.Statements.IndexOf(d.Assign)+1,e);
        });
        Reject("initializer moved to used arm",f=>
        {
            var d=f.Diamond();HEval e=Initialization(f.Body,f);Owner(f.Body,e).Statements.Remove(e);d.Used.Statements.Insert(0,e);
        });
        Reject("different original operation PC",f=>Initialization(f.Body,f).Address+=4);
        Reject("native caller BL changed",f=>f.Native.Word(Initialization(f.Body,f).Address,0xD503201F));
        Reject("different EH scope for status path",f=>Protect(f,f.Diamond().Used));
        Reject("external entry bypasses initializer",f=>SplitCallerPrefix(f,true));
        Reject("initializer separated into another scope",f=>SplitCallerPrefix(f,false));

        void Stale(string name,Action<ManagedReadRouteFixture,ManagedValueReadInitialization> mutation)
        {
            var f=New(true,false);object contract=f.CaptureContract();var proof=GetInitialization(contract)!;
            Check(proof.Current(),name+": exact proof was captured from the real original callee");
            mutation(f,proof);string caller=HirPrinter.Print(f.Body);
            Check(!proof.Current()&&f.Fold()==0&&HirPrinter.Print(f.Body)==caller,
                name+": changed dependency loses the original permission without caller mutation");current++;
        }
        Stale("callee framework argument container",(_,p)=>Call(p.Statement).Arguments=[Token(p.Statement)]);
        Stale("callee token target",(f,p)=>Token(p.Statement).Target=f.Value.Sig);
        Stale("callee token operation",(_,p)=>Token(p.Statement).Op=HTypeOp.Default);
        Stale("callee original PC",(_,p)=>p.Statement.Address+=4);
        Stale("callee expression replacement",(_,p)=>p.Statement.Expression=CloneCall(Call(p.Statement)));
        Stale("callee scope",(f,p)=>Owner(f.CompletedBody,p.Statement).Scope++);
        Stale("callee method signature",(f,_)=>f.RuntimeInitialization!.Parameters[0].Type=f.Integer);
        Stale("class metadata layout",(f,_)=>f.InitializationTarget!.Flags^=TypeDef.BeforeFieldInit);
        Stale("original alias bytes",(f,_)=>f.Native.Word(ManagedReadRouteElf.ClassAlias,0xD65F03C0));
        Stale("complete implementation bytes",(f,_)=>f.Native.Word(ManagedReadRouteElf.ClassCore,0xD503203F));
        Stale("public API export",(f,_)=>f.Native.Image.Exports["il2cpp_runtime_class_init"]=ManagedReadRouteElf.ClassAlias);
        Stale("new interior implementation entry",(f,_)=>f.Native.Image.Symbols[ManagedReadRouteElf.ClassCore+4]="interior");
        Stale("caller-independent helper role",(f,_)=>f.Analysis.Helpers.Add(ManagedReadRouteElf.ClassAlias,
            new HelperInfo(HelperKind.ClassInit,1,false,false,"changed role")));

        // Unlike object freshness, order is a whole-path obligation. The same
        // original initializer object moved past a read must fail the full proof.
        Reject("callee initialization after original source read",f=>
        {
            HEval e=Initialization(f.CompletedBody,f);HBlock from=Owner(f.CompletedBody,e);
            HBlock read=f.CompletedBody.Blocks.Single(b=>b.Statements.OfType<HAssign>()
                .Any(a=>a.Value is HField h&&ReferenceEquals(h.Field,f.SourceField)));
            from.Statements.Remove(e);int at=read.Statements.FindIndex(s=>s is HAssign {Value:HField h}&&ReferenceEquals(h.Field,f.SourceField));
            read.Statements.Insert(at+1,e);
        });
        Reject("callee duplicate initialization",f=>
        {
            HEval e=Initialization(f.CompletedBody,f);HBlock b=Owner(f.CompletedBody,e);
            b.Statements.Insert(b.Statements.IndexOf(e),new HEval(CloneCall(Call(e))) {Address=e.Address});
        });
        Check(positive==4&&negative==14&&current==13&&runtime==72,
            "complete native/effect matrix and all retained refusals were executed");
        Console.WriteLine($"PUBLIC_READ_CLASS_INITIALIZATION_PASS positive={positive} negative={negative} Current={current} CLR={runtime} calls={runtime*4} checks={_checks}");
        PublicReadInitLinearPrefixCases.Run();
        PublicReadDirectInitializationCases.Run();
    }

    internal static ManagedReadRouteFixture New(bool status,bool wide)=>new(status,wideCount:wide,classInitialization:true);
    private static HEval[] Initializations(HMethod body,ManagedReadRouteFixture f)=>body.Blocks.SelectMany(b=>b.Statements)
        .OfType<HEval>().Where(s=>s.Expression is HCall c&&ReferenceEquals(c.Method,f.RuntimeInitialization)).ToArray();
    internal static HEval Initialization(HMethod body,ManagedReadRouteFixture f)=>Initializations(body,f).Single();
    private static HCall Call(HEval effect)=>(HCall)effect.Expression;
    private static HTypeExpr Token(HEval effect)=>(HTypeExpr)Call(effect).Arguments.Single();
    internal static HBlock Owner(HMethod body,HStmt statement)=>body.Blocks.Single(b=>b.Statements.Contains(statement));
    private static HCall CloneCall(HCall c)=>new() {Method=c.Method,DeclaringType=c.DeclaringType,This=c.This,
        Arguments=[..c.Arguments],Type=c.Type,Virtual=c.Virtual,MethodArguments=[..c.MethodArguments]};
    private static ManagedValueReadInitialization? GetInitialization(object contract)
    {
        object completed=contract.GetType().GetField("Completed",Hidden)!.GetValue(contract)!;
        return (ManagedValueReadInitialization?)completed.GetType().GetField("Initialization",Hidden)!.GetValue(completed);
    }
    private static void SplitCallerPrefix(ManagedReadRouteFixture f,bool externalEntry)
    {
        var d=f.Diamond();HEval effect=Initialization(f.Body,f);HBlock before=Owner(f.Body,effect),after=d.Guard;
        if(ReferenceEquals(before,after))
        {
            after=new HBlock {Id=f.Body.Blocks.Max(b=>b.Id)+1,Scope=before.Scope};
            before.Statements.Remove(d.Assign);before.Statements.Remove(d.Branch);
            after.Statements.Add(d.Assign);after.Statements.Add(d.Branch);before.Statements.Add(new HJump(after));f.Body.Blocks.Add(after);
        }
        if(externalEntry)
        {
            // Wrapper/source input definitions already dominate both paths. The
            // live resume argument may bypass only the initializer, not a value
            // definition needed by the read itself.
            HBranch choice=f.Body.Blocks.SelectMany(b=>b.Statements).OfType<HBranch>()
                .Single(b=>b.Condition is HArg {Index:2});
            choice.WhenTrue=after;
        }
        else Protect(f,after);
    }
    internal static void Protect(ManagedReadRouteFixture f,HBlock block)
    {
        int index=f.Body.TryRegions.Count==0?0:f.Body.TryRegions.Keys.Max()+1,outer=block.Scope;
        block.Scope=2*index;
        var handler=new HBlock {Id=f.Body.Blocks.Max(b=>b.Id)+1,Scope=2*index+1,
            Statements=[new HReturn(new HConst(-999,f.Integer))]};
        f.Body.Blocks.Add(handler);
        f.Body.TryRegions.Add(index,new HTryRegion {Index=index,Outer=outer,Entry=block,HandlerEntry=handler,
            Exception=f.Body.NewLocal(f.Object.Sig)});
    }
}
