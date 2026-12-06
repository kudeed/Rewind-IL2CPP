using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class ManagedValueReadRouteV17Cases
{
    private static int _checks, _positive, _negative, _current, _runtime, _joinReadHeld,
        _forwarderContracts, _forwarderCurrentRejections, _splitNative, _splitStatusNative, _nativeCases, _nativePassed;
    internal static void Check(bool value,string why)
    { if(!value)throw new InvalidOperationException(why);_checks++; }

    // Focused route contracts share the same metadata as the full native cases.
    // They do not inject a public BodyProof or manufacture a Fresh callback.
    private sealed class RouteCase
    {
        internal readonly ManagedReadRouteFixture F=new(true,build:false);
        internal readonly HMethod Method;
        internal readonly HBlock Guard, Used, Left, Right, Join, Pending;
        internal readonly HVar Wrapper, Source, From, To, Second;
        internal readonly HAssign LeftCopy,RightCopy;
        internal readonly bool Copies;
        internal RouteCase(bool copies=true,bool reference=false)
        {
            Copies=copies;Method=new HMethod { Method=F.Caller };
            Wrapper=Method.NewLocal(F.Wrapper.Sig);Source=Method.NewLocal(F.Source.Sig);
            TypeSig type=reference?F.Source.Sig:F.Integer;
            From=Method.NewLocal(type);To=Method.NewLocal(type);Second=Method.NewLocal(type);
            Guard=new HBlock {Id=0};Used=new HBlock {Id=1};Left=new HBlock {Id=2};Right=new HBlock {Id=3};
            Join=new HBlock {Id=4};Pending=new HBlock {Id=5};
            HField Read(FieldDef field)=>new() {Field=field,Type=field.Type,
                Object=new HField {Field=F.Task,Type=F.Value.Sig,Object=new HLocal(Wrapper)}};
            Guard.Statements.Add(new HAssign(new HLocal(Source),Read(F.SourceField)) {Address=0x6000});
            Guard.Statements.Add(new HBranch(new HCompare(HCompareOp.Eq,new HLocal(Source),new HConst(null,F.Source.Sig)),Left,Used) {Address=0x6004});
            var call=new HCall { Method=copies?F.InterfaceStatus:F.Forwarder,This=new HLocal(Source),
                Arguments=[Read(F.TokenField)],Virtual=true,Type=copies?F.Status.Sig:F.Void };
            if(copies)Used.Statements.Add(new HBranch(new HCompare(HCompareOp.Ne,call,new HConst(0,F.Status.Sig)),Right,Pending) {Address=0x6010});
            else Used.Statements.AddRange([new HEval(call) {Address=0x6010},new HJump(Right) {Address=0x6014}]);
            LeftCopy=new HAssign(new HLocal(To),new HLocal(From)) {Address=0x6020};
            RightCopy=new HAssign(new HLocal(To),new HLocal(From)) {Address=0x6030};
            if(copies){Left.Statements.Add(LeftCopy);Right.Statements.Add(RightCopy);}
            Left.Statements.Add(new HJump(Join) {Address=0x6024});Right.Statements.Add(new HJump(Join) {Address=0x6034});
            Join.Statements.Add(new HReturn(new HLocal(To)) {Address=0x6040});
            Pending.Statements.Add(new HReturn(new HConst(91,F.Integer)) {Address=0x6050});
            Method.Blocks.AddRange([Guard,Used,Left,Right,Join,Pending]);
        }
        internal ManagedValueReadRoutes? Capture()=>ManagedValueReadRoutes.Capture(F.Model,Method,Guard,Used,Left,Right,Copies?Pending:null,Copies);
        internal void AddBeforeReturn(HExpr expression)=>Join.Statements.Insert(0,new HEval(expression));
    }

    private static void RouteContracts()
    {
        foreach(bool copies in new[]{false,true})
        {
            var f=new RouteCase(copies);var proof=f.Capture();
            Check(proof!=null&&proof.Current()&&ReferenceEquals(proof.RetainedEntry,f.Left)&&ReferenceEquals(proof.Join,f.Join)&&
                proof.CopyCount==(copies?1:0)&&proof.RedundantBlocks.SequenceEqual(new[]{f.Right}),
                "bounded original jump/copy routes share their exact continuation");_positive++;
        }
        var order=new RouteCase();order.Method.Blocks.Remove(order.Left);order.Method.Blocks.Add(order.Left);
        Check(order.Capture()!=null,"block storage/predecessor enumeration order is not the semantic proof");_positive++;
        var chain=new RouteCase();var left=new HBlock {Id=8,Statements=[new HJump(chain.Left)]};
        var right=new HBlock {Id=9,Statements=[new HJump(chain.Right)]};
        ((HBranch)chain.Guard.Statements[^1]).WhenTrue=left;((HBranch)chain.Used.Statements[^1]).WhenTrue=right;
        chain.Method.Blocks.AddRange([left,right]);
        Check(ManagedValueReadRoutes.Capture(chain.F.Model,chain.Method,chain.Guard,chain.Used,left,right,chain.Pending,true)!=null,
            "finite empty edge prefixes do not depend on one particular split block");_positive++;
        var scope=new RouteCase();foreach(HBlock block in scope.Method.Blocks)block.Scope=0;
        var handler=new HBlock {Id=8,Scope=1,Statements=[new HReturn(new HConst(-1,scope.F.Integer))]};scope.Method.Blocks.Add(handler);
        scope.Method.TryRegions.Add(0,new HTryRegion {Index=0,Entry=scope.Guard,HandlerEntry=handler,Exception=scope.Method.NewLocal(scope.F.Object.Sig)});
        Check(scope.Capture()!=null,"one exact original EH scope and handler remain unchanged");_positive++;

        void Reject(string name,Action<RouteCase> mutation,bool reference=false,bool copies=true)
        {
            var f=new RouteCase(copies:copies,reference:reference);mutation(f);string before=HirPrinter.Print(f.Method);
            Check(f.Capture()==null&&HirPrinter.Print(f.Method)==before,name+": hold the entire unchanged graph");_negative++;
        }
        Reject("extra observable call",f=>f.Left.Statements.Insert(0,new HEval(new HCall {Method=f.F.Observe,
            Arguments=[new HAddressOf(new HLocal(f.Wrapper)),new HConst(13,f.F.Integer)],Type=f.F.Integer})));
        Reject("extra field write",f=>f.Right.Statements.Insert(0,new HAssign(new HField {Field=f.F.TokenField,Object=new HConst(null,f.F.Value.Sig)},new HConst((short)8,f.F.Short))));
        Reject("different copied destination",f=>((HLocal)f.RightCopy.Target).Variable=f.Second);
        Reject("different copied source",f=>((HLocal)f.RightCopy.Value).Variable=f.Second);
        Reject("changed source value on one arm",f=>f.Right.Statements.Insert(0,new HAssign(new HLocal(f.From),new HLocal(f.Second))));
        Reject("different copy order",f=>
        {
            f.Left.Statements.Insert(1,new HAssign(new HLocal(f.Second),new HLocal(f.To)));
            f.Right.Statements.Insert(0,new HAssign(new HLocal(f.Second),new HLocal(f.To)));
        });
        Reject("authoritative copy type mismatch",f=>f.From.Type=f.F.Short);
        Reject("expression type mismatch",f=>f.RightCopy.Value.Type=f.F.Short);
        Reject("unregistered copy local",f=>f.Method.Locals.Remove(f.From));
        Reject("address-taken copy local",f=>f.From.AddressTaken=true);
        Reject("explicit escaping slot address",f=>f.AddBeforeReturn(new HAddressOf(new HLocal(f.From))));
        Reject("implicit byref call argument",f=>
        {
            var target=new MethodDef {Name="Alias",DeclaringType=f.F.Host,Flags=6|MethodDef.Static,ReturnType=f.F.Void,
                Parameters=[new ParamDef {Position=0,Type=f.F.Model.Sigs.ByRef(f.From.Type)}]};
            f.AddBeforeReturn(new HCall {Method=target,Arguments=[new HLocal(f.From)],Type=f.F.Void});
        });
        Reject("implicit constructor byref argument",f=>
        {
            var target=new MethodDef {Name=".ctor",DeclaringType=f.F.Host,Flags=6,ReturnType=f.F.Void,
                Parameters=[new ParamDef {Position=0,Type=f.F.Model.Sigs.ByRef(f.From.Type)}]};
            f.AddBeforeReturn(new HNewObject {Constructor=target,Arguments=[new HLocal(f.From)],Type=f.F.Host.Sig});
        });
        Reject("constrained reference receiver implicitly takes its slot address",f=>
            f.AddBeforeReturn(new HCall {Method=f.F.InterfaceResult,This=new HLocal(f.From),Constrained=f.F.Source.Sig,
                Arguments=[new HConst((short)1,f.F.Short)],Type=f.F.Void}),reference:true);
        Reject("external entry into copied edge",f=>f.Method.Blocks.Add(new HBlock {Id=8,Statements=[new HJump(f.Right)]}));
        Reject("an earlier control transfer cannot hide behind the terminal jump",f=>f.Left.Statements.Insert(0,new HReturn(new HConst(7,f.F.Integer))));
        Reject("wrong common join",f=>((HJump)f.Right.Statements[^1]).Target=f.Pending);
        Reject("cycle",f=>((HJump)f.Right.Statements[^1]).Target=f.Right);
        Reject("changed EH scope",f=>f.Right.Scope=0);
        Reject("missing enclosing EH contract",f=>{foreach(HBlock b in f.Method.Blocks)b.Scope=0;});
        Reject("handler entry is not a private Phi edge",f=>f.Method.TryRegions.Add(0,new HTryRegion {Index=0,Entry=f.Guard,HandlerEntry=f.Right,Exception=f.Method.NewLocal(f.F.Object.Sig)}));
        Reject("unknown expression cannot hide a local use",f=>f.AddBeforeReturn(new UnknownValue()));
        Reject("opaque alias operand is not a pure value permission",f=>f.AddBeforeReturn(new HOpaque("unknown",new HLocal(f.From))));
        Reject("private forwarder null trampoline cannot add an effect",f=>
            f.Left.Statements.Insert(0,new HEval(new HOpaque("original effect"))),copies:false);
        Reject("private forwarder trampoline cannot acquire an outside entry",f=>
            f.Method.Blocks.Add(new HBlock {Id=8,Statements=[new HJump(f.Right)]}),copies:false);

        void Stale(string name,Action<RouteCase> mutation,bool reference=false)
        {
            var f=new RouteCase(reference:reference);var proof=f.Capture();Check(proof!=null,name+": capture original proof");mutation(f);
            Check(!proof!.Current(),name+": original route evidence is no longer current");_current++;
        }
        Stale("same target expression object changes variable",f=>((HLocal)f.RightCopy.Target).Variable=f.Second);
        Stale("same value expression object changes variable",f=>((HLocal)f.RightCopy.Value).Variable=f.Second);
        Stale("equivalent cloned expression loses original identity",f=>f.RightCopy.Value=new HLocal(f.From));
        Stale("original copy PC changes",f=>f.RightCopy.Address+=4);
        Stale("original guarded source PC changes",f=>f.Guard.Statements[^2].Address+=4);
        Stale("original jump target changes",f=>((HJump)f.Right.Statements[^1]).Target=f.Pending);
        Stale("copy reordered behind terminator",f=>{f.Right.Statements.Remove(f.RightCopy);f.Right.Statements.Add(f.RightCopy);});
        Stale("new external incoming edge",f=>f.Method.Blocks.Add(new HBlock {Id=8,Statements=[new HJump(f.Left)]}));
        Stale("same branch gains a new condition object",f=>((HBranch)f.Guard.Statements[^1]).Condition=new HConst(true,f.F.Boolean));
        Stale("constrained call introduced after capture",f=>
            f.AddBeforeReturn(new HCall {Method=f.F.InterfaceResult,This=new HLocal(f.From),Constrained=f.F.Source.Sig,
                Arguments=[new HConst((short)1,f.F.Short)],Type=f.F.Void}),reference:true);
        Stale("value-owner invocation cannot trust a reference receiver annotation",f=>
            f.AddBeforeReturn(new HCall {Method=f.F.Result,This=new HLocal(f.From) {Type=f.F.Source.Sig},
                Arguments=[],Type=f.F.Void}),reference:true);
        var unchanged=new RouteCase();
        var unused=new HVar {Type=unchanged.F.Integer};unchanged.Method.Locals.Insert(0,unused);
        for(int i=0;i<unchanged.Method.Locals.Count;i++)unchanged.Method.Locals[i].Index=i;
        int oldIndex=unchanged.From.Index;var current=unchanged.Capture();Check(current!=null,"capture before unrelated cleanup");
        unchanged.Guard.Statements.Insert(0,new HEval(new HConst(19,unchanged.F.Integer)));
        Check(current!.Current(),"unrelated pure prefix insertion does not freeze the whole HIR");
        HirCleanup.Run(unchanged.Method);
        Check(!unchanged.Method.Locals.Contains(unused)&&unchanged.From.Index!=oldIndex&&current.Current(),
            "actual HIR cleanup may renumber the same owned local without changing its route proof");_positive++;
    }

    private sealed class UnknownValue:HExpr { }

    private sealed class SplitCase
    {
        internal readonly RouteCase R;
        internal readonly bool Status;
        internal readonly HVar Token;
        internal readonly HAssign TokenAssign;
        internal readonly HBlock CallBlock;
        internal readonly HCall Call;
        internal SplitCase(bool status=false)
        {
            Status=status;R=new(copies:status);
            Token=R.Method.NewLocal(R.F.Short);
            Call=status?(HCall)((HCompare)((HBranch)R.Used.Statements[0]).Condition).Left:
                (HCall)((HEval)R.Used.Statements[0]).Expression;
            TokenAssign=new HAssign(new HLocal(Token),Call.Arguments[0]) {Address=0x6008};
            Call.Arguments=[new HLocal(Token)];
            CallBlock=new HBlock {Id=8,Scope=R.Used.Scope,Statements=[..R.Used.Statements]};
            R.Used.Statements.Clear();
            R.Used.Statements.AddRange([TokenAssign,new HJump(CallBlock) {Address=0x600C}]);
            R.Method.Blocks.Add(CallBlock);
            // This shared continuation is observable and must never be included
            // in the prefix or redundant jump blocks.
            if(!status)R.Join.Statements.Insert(0,new HAssign(new HLocal(R.To),new HLocal(R.From)) {Address=0x6038});
        }
        internal ManagedValueReadSplitToken? Capture()=>ManagedValueReadSplitToken.Capture(R.F.Model,R.Method,
            R.Guard,R.Used,R.Left,R.Source,(HAssign)R.Guard.Statements[^2],(HBranch)R.Guard.Statements[^1],
            new HLocal(R.Wrapper),R.F.Task,R.F.TokenField,Status);
    }

    private static void SplitPrefixContracts()
    {
        foreach(bool reverse in new[]{false,true})
        {
            var f=new SplitCase();
            if(reverse){f.R.Method.Blocks.Remove(f.CallBlock);f.R.Method.Blocks.Insert(1,f.CallBlock);}
            string before=HirPrinter.Print(f.R.Method);var proof=f.Capture();
            Check(proof!=null&&proof.Current()&&ReferenceEquals(proof.Prefix.TokenAssign,f.TokenAssign)&&
                ReferenceEquals(proof.Prefix.CallBlock,f.CallBlock)&&ReferenceEquals(proof.Routes.Join,f.R.Join)&&
                proof.Routes.RedundantBlocks.SequenceEqual(new[]{f.R.Right})&&
                !proof.Routes.RedundantBlocks.Contains(f.R.Join)&&before==HirPrinter.Print(f.R.Method),
                "exact split token prefix composes with jump paths without consuming the observable common continuation");_positive++;
        }
        void Reject(string name,Action<SplitCase> mutation)
        {
            var f=new SplitCase();mutation(f);string before=HirPrinter.Print(f.R.Method);
            Check(f.Capture()==null&&HirPrinter.Print(f.R.Method)==before,name+": entire split graph remains held");_negative++;
        }
        Reject("extra effect in the token prefix",f=>f.R.Used.Statements.Insert(1,new HEval(new HOpaque("original effect"))));
        Reject("outside entry into the token prefix",f=>f.R.Method.Blocks.Add(new HBlock {Id=9,Statements=[new HJump(f.R.Used)]}));
        Reject("outside entry into the split invocation",f=>f.R.Method.Blocks.Add(new HBlock {Id=9,Statements=[new HJump(f.CallBlock)]}));
        Reject("split invocation crosses original EH scope",f=>f.CallBlock.Scope=0);
        Reject("different wrapper supplies the token",f=>((HField)((HField)f.TokenAssign.Value).Object!).Object=
            new HLocal(f.R.Method.NewLocal(f.R.F.Wrapper.Sig)));
        Reject("token has a live use after the common join",f=>f.R.Join.Statements.Insert(0,new HEval(new HLocal(f.Token))));
        Reject("token address escapes after the common join",f=>f.R.Join.Statements.Insert(0,new HEval(new HAddressOf(new HLocal(f.Token)))));
        Reject("split invocation reaches a different continuation",f=>((HJump)f.CallBlock.Statements[^1]).Target=f.R.Pending);
        Reject("unknown subtree cannot conceal a consumed token",f=>f.R.Join.Statements.Insert(0,new HEval(new UnknownValue())));

        void Stale(string name,Action<SplitCase> mutation)
        {
            var f=new SplitCase();var proof=f.Capture();Check(proof!=null,name+": capture exact original prefix");mutation(f);
            Check(!proof!.Current(),name+": same top-level objects cannot preserve changed permission dependencies");_current++;
        }
        Stale("field node changes selected field",f=>((HField)f.TokenAssign.Value).Field=f.R.F.SourceField);
        Stale("field metadata offset changes in place",f=>f.R.F.TokenField.Offset+=2);
        Stale("same nested field replaces its receiver object",f=>((HField)((HField)f.TokenAssign.Value).Object!).Object=new HLocal(f.R.Wrapper));
        Stale("call argument container is replaced",f=>f.Call.Arguments=[..f.Call.Arguments]);
        Stale("original token operation PC changes",f=>f.TokenAssign.Address+=4);
        Stale("private invocation acquires an outside entry",f=>f.R.Method.Blocks.Add(new HBlock {Id=9,Statements=[new HJump(f.CallBlock)]}));
        Stale("call receiver changes variable in place",f=>((HLocal)f.Call.This!).Variable=f.R.Method.NewLocal(f.R.F.Source.Sig));
        Stale("same branch changes its null operand",f=>((HConst)((HCompare)((HBranch)f.R.Guard.Statements[^1]).Condition).Right).Value=1);
        Stale("invocation moves across its token definition",f=>
        {HStmt token=f.R.Used.Statements[0];f.R.Used.Statements.RemoveAt(0);f.R.Used.Statements.Add(token);});

        foreach(bool equal in new[]{false,true})
        {
            var f=new SplitCase(status:true);var branch=(HBranch)f.CallBlock.Statements[0];
            if(equal)
            {((HCompare)branch.Condition).Op=HCompareOp.Eq;(branch.WhenTrue,branch.WhenFalse)=(branch.WhenFalse,branch.WhenTrue);}
            HStmt[] pending=[..f.R.Pending.Statements];var proof=f.Capture();
            Check(proof!=null&&proof.Current()&&ReferenceEquals(proof.Prefix.StatusBranch,branch)&&
                ReferenceEquals(proof.Prefix.Pending,f.R.Pending)&&ReferenceEquals(proof.Prefix.Completed,f.R.Right)&&
                proof.Routes.CopyCount==1&&proof.Routes.RedundantBlocks.SequenceEqual(new[]{f.R.Right})&&
                f.R.Pending.Statements.SequenceEqual(pending),
                "exact status token prefix preserves pending and the original equivalent local-copy route for Eq and Ne");_positive++;
        }
        void RejectStatus(string name,Action<SplitCase> mutation)
        {
            var f=new SplitCase(status:true);mutation(f);string before=HirPrinter.Print(f.R.Method);
            Check(f.Capture()==null&&before==HirPrinter.Print(f.R.Method),name+": split status graph remains held");_negative++;
        }
        RejectStatus("status test must compare its original call with zero",f=>
            ((HCompare)((HBranch)f.CallBlock.Statements[0]).Condition).Right=new HConst(1,f.R.F.Status.Sig));
        RejectStatus("completed copy must preserve the original source",f=>((HLocal)f.R.RightCopy.Value).Variable=f.R.Second);
        RejectStatus("pending cannot be the common completed continuation",f=>((HBranch)f.CallBlock.Statements[0]).WhenFalse=f.R.Join);
        RejectStatus("status invocation block cannot contain another effect",f=>f.CallBlock.Statements.Insert(0,new HEval(new HOpaque("effect"))));
        RejectStatus("status invocation cannot acquire another entry",f=>f.R.Method.Blocks.Add(new HBlock {Id=9,Statements=[new HJump(f.CallBlock)]}));
        RejectStatus("status token cannot cross EH scope",f=>f.R.Used.Scope=0);
        RejectStatus("status copied source cannot be passed by reference",f=>
        {
            var target=new MethodDef {Name="Alias",DeclaringType=f.R.F.Host,Flags=6|MethodDef.Static,ReturnType=f.R.F.Void,
                Parameters=[new ParamDef {Position=0,Type=f.R.F.Model.Sigs.ByRef(f.R.From.Type)}]};
            f.R.Join.Statements.Insert(0,new HEval(new HCall {Method=target,Arguments=[new HLocal(f.R.From)],Type=f.R.F.Void}));
        });
        void StaleStatus(string name,Action<SplitCase> mutation)
        {
            var f=new SplitCase(status:true);var proof=f.Capture();Check(proof!=null,name+": capture original status prefix");mutation(f);
            Check(!proof!.Current(),name+": changed status dependencies invalidate the composed proof");_current++;
        }
        StaleStatus("status zero changes in the same literal object",f=>
            ((HConst)((HCompare)((HBranch)f.CallBlock.Statements[0]).Condition).Right).Value=1);
        StaleStatus("status pending target changes",f=>((HBranch)f.CallBlock.Statements[0]).WhenFalse=f.R.Join);
        StaleStatus("status completed copy changes its original source",f=>((HLocal)f.R.RightCopy.Value).Variable=f.R.Second);
    }

    private static ManagedValueReadSplitToken? SplitNative(ManagedReadRouteFixture f,bool status=false)
    {
        var d=f.Diamond();
        HLocal wrapper=(HLocal)((HField)((HField)d.Assign.Value).Object!).Object!;
        return ManagedValueReadSplitToken.Capture(f.Model,f.Body,d.Guard,d.Used,d.Empty,
            ((HLocal)d.Assign.Target).Variable,d.Assign,d.Branch,wrapper,f.Task,f.TokenField,status);
    }

    private static void NativeForwarderContract()
    {
        // The saved original's native call is a public slot-2 BLR. Its final
        // HIR later names the private slot-5 bridge, but that intermediate
        // rewrite was not recorded. Prove the bridge separately with its real
        // CoreBody and complete existing contract; never manufacture a caller
        // HCall target or pretend this is the missing private-consumer chain.
        var f=new ManagedReadRouteFixture(false);
        object contract=f.CaptureContract();
        Func<bool> proof=(Func<bool>?)typeof(ManagedValueReadBoundary).GetMethod("FinalForwarder",ManagedReadRouteFixture.Hidden)!
            .Invoke(f.Boundary,[f.Forwarder,contract])??
            throw new InvalidOperationException("actual native private bridge failed the complete existing forwarder contract");
        Check(proof(),"actual native private bridge satisfies the complete existing forwarder contract");
        _forwarderContracts++;
        HCall dispatch=ProgramExpressions(f.ForwarderBody).OfType<HCall>()
            .Single(c=>ReferenceEquals(c.Method,f.InterfaceResult));
        string caller=HirPrinter.Print(f.Body);
        HExpr token=dispatch.Arguments[0];dispatch.Arguments[0]=new HConst((short)9,f.Short);
        Check(!proof(),"the same native-derived bridge cannot change its exact token");_forwarderCurrentRejections++;
        dispatch.Arguments[0]=token;Check(proof(),"restoring the original bridge token restores the original proof");
        HExpr? receiver=dispatch.This;dispatch.This=new HArg(0) {Type=f.Short};
        Check(!proof(),"the same native-derived bridge cannot change its exact this");_forwarderCurrentRejections++;
        dispatch.This=receiver;Check(proof(),"restoring the original bridge receiver restores the original proof");
        ushort flags=f.Forwarder.Flags;f.Forwarder.Flags=(ushort)(flags&~MethodDef.Final);
        Check(!proof(),"the private bridge's original final metadata is current evidence");_forwarderCurrentRejections++;
        f.Forwarder.Flags=flags;Check(proof(),"restoring the original bridge metadata restores the original proof");
        f.Native.Word(ManagedReadRouteElf.Forwarder+8,0xD503201F);
        Check(!proof()&&HirPrinter.Print(f.Body)==caller,
            "changing original private bridge native bytes invalidates the contract without rewriting the caller");
        _forwarderCurrentRejections++;
    }

    private static void JoinTokenReadRemainsHeld()
    {
        // Preserve the actual rejected R5 native instruction stream as a
        // separate prerequisite counterexample. Nothing in this test moves or
        // replaces its read, guesses a typed invocation, or relaxes a guard.
        var f=new ManagedReadRouteFixture(false,build:false,joinTokenRead:true);
        ulong tokenPc=f.Native.CompletedLabels.Single(p=>p.Key.EndsWith("token",StringComparison.Ordinal)).Value;
        ulong callPc=f.Native.CompletedLabels.Single(p=>p.Key.EndsWith("dispatch",StringComparison.Ordinal)).Value;
        var gates=new List<string>();Node? refusedCall=null,refusedLoad=null;
        int ownFailures=0,oldFailures=0,selectedEvents=0,cappedGates=0;
        bool hookChanged=false,ownedAtEnd=false,restored=false;
        Action<HirBuilder,Node,string>? old=HirBuilder.InterfaceDispatchDiagnosticSink;
        LiftedMethod lifted=f.Pipeline.Lift(f.Completed);
        var ownerField=typeof(HirBuilder).GetField("_fn",ManagedReadRouteFixture.Hidden);
        Check(ownerField!=null,"the passive native-refusal hook can bind its exact existing function owner");
        HMethod? held=null;
        Action<HirBuilder,Node,string>? observe=null;
        observe=(builder,call,gate)=>
        {
            // Preserve every prior observer event exactly once, including other
            // methods. Its exception propagates unchanged after finally restores
            // our hook; only this test's own bounded recording is caught.
            try { old?.Invoke(builder,call,gate); }
            catch { oldFailures++;throw; }
            try
            {
                if(!ReferenceEquals(HirBuilder.InterfaceDispatchDiagnosticSink,observe))hookChanged=true;
                if(!ReferenceEquals(ownerField!.GetValue(builder),lifted.Function)||call.Addr!=callPc)return;
                selectedEvents++;
                if(!gates.Contains(gate))
                {
                    if(gates.Count<32&&gate.Length<=128)gates.Add(gate);else cappedGates++;
                }
                if(gate=="join-loads")
                {
                    refusedCall=call;
                    refusedLoad=call.Block?.Nodes.FirstOrDefault(n=>n.Addr==tokenPc&&n.Op==Op.Load);
                }
            }
            catch { ownFailures++; }
        };
        HirBuilder.InterfaceDispatchDiagnosticSink=observe;
        try
        {
            held=(HMethod?)typeof(MethodPipeline).GetMethod("BuildCore",ManagedReadRouteFixture.Hidden)!
                .Invoke(f.Pipeline,[lifted]);
        }
        finally
        {
            ownedAtEnd=ReferenceEquals(HirBuilder.InterfaceDispatchDiagnosticSink,observe);
            if(ownedAtEnd)HirBuilder.InterfaceDispatchDiagnosticSink=old;
            restored=ReferenceEquals(HirBuilder.InterfaceDispatchDiagnosticSink,old);
        }
        Check(ownedAtEnd&&restored&&!hookChanged&&ownFailures==0&&oldFailures==0&&selectedEvents>0&&cappedGates==0,
            "join-read negative forwards the prior hook, records only its exact function/PC without loss, " +
            "and restores only its owned hook; a foreign replacement remains untouched");
        Node[] nodes=lifted.Function.Blocks.SelectMany(b=>b.Nodes).Where(n=>!n.Dead).ToArray();
        Node dispatch=nodes.Single(n=>n.Addr==callPc&&n.Op==Op.Call&&n.Aux is CallInfo {Indirect:true});
        Node token=nodes.Single(n=>n.Addr==tokenPc&&n.Op==Op.Load&&n.Type==VT.I16);
        var search=RetainedInterfaceSearchProof.Find(dispatch,f.Analysis.Klass,f.Analysis.Helpers.KindAt,lifted.Function);
        Check(search!=null&&ReferenceEquals(token.Block,dispatch.Block)&&
            token.Block!.Nodes.IndexOf(token)<token.Block.Nodes.IndexOf(dispatch)&&
            !ReferenceEquals(token,search.FunctionPointer)&&
            ReferenceEquals(refusedCall,dispatch)&&ReferenceEquals(refusedLoad,token),
            "original R5 join read reaches the actual join-loads refusal with the same live read/call; gates="+string.Join(',',gates));
        Check(held!=null&&held.Problems.Count>0&&
            nodes.Any(n=>n.Op==Op.Call&&n.Aux is CallInfo {Indirect:false,Target:ManagedReadRouteElf.Lookup})&&
            !ProgramExpressions(held).OfType<HCall>().Any(c=>ReferenceEquals(c.Method,f.InterfaceStatus)),
            "unproved post-lookup token read keeps the original helper, indirect invocation and diagnostic gap\n"+
            (held==null?"missing HIR":HirPrinter.Print(held)));
        _negative++;_joinReadHeld++;
    }

    private static IEnumerable<HExpr> ProgramExpressions(HMethod body)
    {
        var expressions=new List<HExpr>();
        Check(InlineProofTraversal.TryVisit(body,expressions.Add),"native held-body traversal is complete");
        return expressions;
    }

    private static void RecordNativeCase(ManagedReadRouteFixture? fixture,string id,string phase,
        bool wideCount,bool status,bool variant,string? initial,Exception? failure,int groups)
    {
        object? Hir(HMethod? body)
        {
            if(body==null)return null;
            string text=HirPrinter.Print(body);
            if(text.Length>131072)throw new InvalidOperationException("native case evidence HIR exceeds explicit 128 Ki-character bound");
            return new {text,sha256=Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(text))).ToLowerInvariant(),
                blocks=body.Blocks.Count,locals=body.Locals.Count,regions=body.TryRegions.Count};
        }
        if(initial!=null&&initial.Length>131072)throw new InvalidOperationException("native case initial HIR exceeds explicit bound");
        if(fixture!=null&&fixture.Native.OriginalNativePins.Length>131072)throw new InvalidOperationException("native pins exceed explicit bound");
        object? metadata=fixture==null?null:new {
            caller_token=$"0x{fixture.Caller.Token:X8}",caller_address=$"0x{fixture.Caller.Address:X}",
            caller_owner=fixture.Caller.DeclaringType.FullName,fixture.Caller.Flags,
            parameters=fixture.Caller.Parameters.Select(p=>new {p.Position,p.Index,type=p.Type.Key,p.Attrs}),
            wrapper_type=fixture.Wrapper.Sig.Key,wrapped_type=fixture.Value.Sig.Key,
            task_offset=fixture.Task.Offset,source_offset=fixture.SourceField.Offset,token_offset=fixture.TokenField.Offset,
            result_slot=fixture.InterfaceResult.Slot,bridge_slot=fixture.Forwarder.Slot};
        Console.Error.WriteLine("PUBLIC_READ_NATIVE_CASE "+JsonSerializer.Serialize(new {
            schema="rewind.public-read-native-case.v1",id,count_width=wideCount?64:32,
            consumer=status?"status":"result",source_register=variant?24:19,reverse=variant,
            phase,build_stage=fixture?.BuildStage,passed=failure==null,
            failure=failure==null?null:new {type=failure.GetType().FullName,message=failure.Message},
            fully_completed_variant_clr_groups=groups,partial_clr_groups_counted=false,expected_clr_comparison_groups=96,
            metadata,fixture_native=fixture==null?(JsonElement?)null:JsonSerializer.Deserialize<JsonElement>(fixture.Native.OriginalNativePins),
            initial_fresh_hir=initial,baseline=Hir(fixture?.Baseline),final=Hir(fixture?.Body),
            core_completed=Hir(fixture?.CompletedBody),core_result=Hir(fixture?.ResultBody),core_bridge=Hir(fixture?.ForwarderBody),
            diagnostic_rebuilds=0,original_methods=0}));
    }

    private static void CaseFailure(List<Exception> failures,string id,string phase,Exception failure)
    {
        failures.Add(new InvalidOperationException(id+" at "+phase+": "+failure.Message,failure));
        try
        {
            Console.Error.WriteLine("PUBLIC_READ_CASE_FAILURE "+JsonSerializer.Serialize(new {
                id,phase,type=failure.GetType().FullName,message=failure.Message}));
        }
        catch(Exception recording)
        { failures.Add(new InvalidOperationException(id+" failure evidence could not be written; original exception is retained",recording)); }
    }

    private static void NativeConsumer(List<Exception> failures)
    {
        foreach(bool wideCount in new[]{true,false})
        foreach(bool status in new[]{false,true})
        foreach(bool variant in new[]{false,true})
        {
            string id=(wideCount?"x-count":"w-count")+"/"+(status?"status":"result")+"/"+(variant?"reversed-x24":"forward-x19");
            string phase="construct";string? initial=null;Exception? failure=null;int groups=0;
            ManagedReadRouteFixture? captured=null;_nativeCases++;
            try
            {
                var f=new ManagedReadRouteFixture(status,build:false,sourceRegister:variant?24:19,reverse:variant,wideCount:wideCount);
                captured=f;
                phase="build";f.Build();initial=HirPrinter.Print(f.Body);phase="native-read-order";
                ulong Site(string suffix)=>f.Native.CompletedLabels.Single(p=>p.Key.EndsWith(suffix,StringComparison.Ordinal)).Value;
                Check(Site("klass")<Site("token")&&Site("token")<Site("count")&&
                    Site("count")<Site("helper")&&Site("helper")<Site("dispatch"),
                    "positive native reader keeps the verified original class/token/count/helper/dispatch order");
                phase="caller-diamond";
                HMethod before=f.Baseline;string baselineText=HirPrinter.Print(before);var original=f.Diamond();
                Check(!ReferenceEquals(original.Empty,original.Used),"actual Builder preserves the original guarded paths");
                ManagedValueReadRoutes? route;HBlock? pendingContinuation=null;HStmt[]? pendingStatements=null;
                if(status)
                {
                    phase="split-status-prefix";var split=SplitNative(f,status:true);
                    Check(split!=null&&split.Current()&&split.Prefix.StatusBranch is {Condition:HCompare}&&
                        !ReferenceEquals(split.Prefix.CallBlock,original.Used)&&split.Prefix.Pending!=null,
                        "actual Builder retains the exact token prefix, one status invocation and pending target\n"+HirPrinter.Print(f.Body));
                    route=split!.Routes;pendingContinuation=split.Prefix.Pending;pendingStatements=[..pendingContinuation!.Statements];
                    _splitStatusNative++;
                }
                else
                {
                    phase="split-result-prefix";
                    var split=SplitNative(f);
                    Check(split!=null&&split.Current()&&ReferenceEquals(split.Prefix.TokenAssign,original.Used.Statements[0])&&
                        !ReferenceEquals(split.Prefix.CallBlock,original.Used),
                        "actual Builder reaches the exact token-read prefix before the invocation and closed jump suffix\n"+HirPrinter.Print(f.Body));
                    route=split!.Routes;_splitNative++;
                }
                phase="closed-route";
                Check(route!=null&&route.CopyCount==(status?1:0),"actual Builder reaches the newly proved trampoline/copy gate\n"+HirPrinter.Print(f.Body));
                var copies=new List<HAssign>();
                for(HBlock at=original.Empty;!ReferenceEquals(at,route!.Join);at=((HJump)at.Statements[^1]).Target)
                    copies.AddRange(at.Statements.OfType<HAssign>());
                HBlock common=route!.Join;HStmt[] continuation=[..common.Statements];
                HCall[] old=f.Expressions().OfType<HCall>().Where(c=>ReferenceEquals(c.Method,status?f.InterfaceStatus:f.InterfaceResult)).ToArray();
                Check(old.Length==1,"the native caller reaches the exact original public interface declaration before folding\n"+HirPrinter.Print(f.Body));
                Check(f.Expressions().OfType<HCall>().Count(c=>ReferenceEquals(c.Method,f.Observe))==1,
                    "the actual shared seed producer is evaluated once before the caller diamond");
                phase="boundary-consumer";int changed=f.Fold();
                Check(changed==1,"actual Builder to FoldDiamonds consumes precisely one proved caller route\n"+HirPrinter.Print(f.Body));
                phase="final-private-reference-contract";
                Check(!f.Expressions().OfType<HField>().Any(x=>ReferenceEquals(x.Field,f.Task)||ReferenceEquals(x.Field,f.SourceField)||ReferenceEquals(x.Field,f.TokenField))&&
                    !f.Expressions().OfType<HCall>().Any(c=>ReferenceEquals(c.Method,status?f.InterfaceStatus:f.InterfaceResult)||ReferenceEquals(c.Method,f.Forwarder)),
                    "the complete caller source/task/token/interface boundary is replaced together");
                Check(f.Expressions().OfType<HCall>().Count(c=>ReferenceEquals(c.Method,status?f.Completed:f.Result))==1&&
                    f.Expressions().OfType<HCall>().Count(c=>ReferenceEquals(c.Method,f.Observe))==1&&
                    copies.All(c=>f.Body.Blocks.Any(b=>b.Statements.Contains(c))),
                    "one original public invocation and the original retained copy objects remain");
                Check(f.Body.Blocks.Contains(common)&&common.Statements.SequenceEqual(continuation),
                    "the observable common continuation retains its original statement identities and order");
                if(status)Check(f.Body.Blocks.Contains(pendingContinuation!)&&pendingContinuation!.Statements.SequenceEqual(pendingStatements!)&&
                    original.Guard.Statements[^1] is HBranch retained&&ReferenceEquals(retained.WhenFalse,pendingContinuation),
                    "the original pending assignment and target remain intact after the public bool boundary");
                Check(f.Fold()==0,"a consumed caller route cannot fold twice");
                Check(HirPrinter.Print(before)==baselineText,"folding the independent caller leaves the shared baseline unchanged");
                phase="clr-comparison";groups=ManagedReadRouteRuntime.Compare(f,before,f.Body);
                Check(groups==96,"every native variant completes all 96 CLR comparison groups");
                _runtime+=groups;_positive++;_nativePassed++;phase="complete";
            }
            catch(Exception error)
            { failure=error;CaseFailure(failures,id,phase,error); }
            try {RecordNativeCase(captured,id,phase,wideCount,status,variant,initial,failure,groups);}
            catch(Exception error) {CaseFailure(failures,id,"case-evidence",error);}
        }

        // All mutations happen after a real native/Normalizer/Builder body. The
        // existing callee, native/current, token and receiver gates are not mocked.
        void Reject(string name,bool status,Action<ManagedReadRouteFixture> mutation,bool contract=false)
        {
            try
            {
                var f=new ManagedReadRouteFixture(status);if(contract)f.CaptureContract();mutation(f);
                string before=HirPrinter.Print(f.Body);int changed=f.Fold();
                Check(changed==0&&before==HirPrinter.Print(f.Body),name+": actual consumer keeps the complete original graph\n"+HirPrinter.Print(f.Body));_negative++;
            }
            catch(Exception error){CaseFailure(failures,name,"native-refusal",error);}
        }
        Reject("extra null-arm effect",false,f=>f.Diamond().Empty.Statements.Insert(0,new HEval(new HOpaque("original effect"))));
        Reject("extra effect in actual token prefix",false,f=>f.Diamond().Used.Statements.Insert(1,new HEval(new HOpaque("original effect"))));
        Reject("outside entry into actual token prefix",false,f=>
        {var d=f.Diamond();f.Body.Blocks.Add(new HBlock {Id=100,Scope=d.Used.Scope,Statements=[new HJump(d.Used)]});});
        Reject("actual token prefix crosses EH scope",false,f=>f.Diamond().Used.Scope=0);
        Reject("extra entry into completed copy",true,f=>
        {
            var proof=SplitNative(f,status:true);Check(proof!=null,"actual status prefix exists before the external-entry mutation");
            HBlock target=proof!.Prefix.Completed!;
            f.Body.Blocks.Add(new HBlock {Id=100,Scope=target.Scope,Statements=[new HJump(target)]});
        });
        Reject("actual status comparison cannot substitute nonzero",true,f=>
        {
            var proof=SplitNative(f,status:true);Check(proof!=null,"actual status prefix exists before the comparison mutation");
            var test=(HCompare)proof!.Prefix.StatusBranch!.Condition;
            if(ManagedValueReadBoundaryProof.Zero(test.Right))test.Right=new HConst(1,test.Right.Type);
            else test.Left=new HConst(1,test.Left.Type);
        });
        Reject("wrong result token",false,f=>f.Expressions().OfType<HCall>().Single(c=>ReferenceEquals(c.Method,f.InterfaceResult)).Arguments[0]=new HConst((short)9,f.Short));
        Reject("wrong result receiver",false,f=>f.Expressions().OfType<HCall>().Single(c=>ReferenceEquals(c.Method,f.InterfaceResult)).This=new HConst(null,f.Source.Sig));
        Reject("native public reader bytes changed after capture",false,f=>f.Native.Word(ManagedReadRouteElf.Result+8,0xD503201F),contract:true);
        Reject("original public declaration changed after capture",true,f=>f.Completed.Flags^=MethodDef.Virtual,contract:true);
        Reject("caller guard moved before original source read",false,f=>
        {var d=f.Diamond();d.Guard.Statements.Remove(d.Branch);d.Guard.Statements.Insert(0,d.Branch);});
    }

    internal static void Run()
    {
        _checks=_positive=_negative=_current=_runtime=_joinReadHeld=_forwarderContracts=_forwarderCurrentRejections=_splitNative=_splitStatusNative=_nativeCases=_nativePassed=0;
        var failures=new List<Exception>();
        void Group(string id,Action action)
        {try{action();}catch(Exception error){CaseFailure(failures,id,"independent-group",error);}}
        Group("focused-routes",RouteContracts);Group("focused-split-prefix",SplitPrefixContracts);
        Group("native-matrix",()=>NativeConsumer(failures));
        Group("native-private-forwarder-contract",NativeForwarderContract);
        Group("native-join-read-held",JoinTokenReadRemainsHeld);
        if(_nativeCases!=8||_nativePassed!=8||_runtime!=768)
            failures.Add(new InvalidOperationException($"incomplete native matrix: attempted={_nativeCases}, passed={_nativePassed}, CLR={_runtime}; required=8/8/768"));
        if(failures.Count!=0)
        {
            try
            { Console.Error.WriteLine($"PUBLIC_READ_ROUTE_V17_FAILED failures={failures.Count} native_attempted={_nativeCases} native_passed={_nativePassed} CLR_fully_completed_variant_groups={_runtime} original_methods=0"); }
            catch(Exception recording)
            { failures.Add(new InvalidOperationException("final failure marker could not be written; original exceptions are retained",recording)); }
            throw new AggregateException("Public read route cases failed; no complete source-gate credit",failures);
        }
        Console.WriteLine($"PUBLIC_READ_ROUTE_V17_PASS positive={_positive} negative={_negative} current_rejections={_current} CLR={_runtime} checks={_checks}; native_count_widths=32,64 native_forwarder_contracts={_forwarderContracts} forwarder_current_rejections={_forwarderCurrentRejections} native_join_read_held={_joinReadHeld} native_split_result_prefixes={_splitNative} native_split_status_prefixes={_splitStatusNative} original_methods=0");
    }
}
