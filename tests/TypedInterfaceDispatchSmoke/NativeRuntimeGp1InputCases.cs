using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using static NativeRuntimeGp1ElfFixture;

internal static class NativeRuntimeGp1InputCases
{
    internal static void Run()
    {
        int first=Program.Checks,positive=0,negative=0;
        for(int profile=0;profile<Profiles.Length;profile++)
        foreach(var (stores,promoted) in new[]{(false,false),(false,true),(true,true)})
        {
            var c=new Case(profile,stores);if(promoted){c.PromoteStack();c.Reorder();}
            string context=$"profile={Profiles[profile].Name}, stores={stores}, stackPromoted={promoted}";
            void Require(bool ok,string message,HMethod body) =>
                Program.Check(ok,context+": "+message+(ok?"":"\n"+FailureState(c,body)));
            var (builder,before)=c.Build();
            if(stores)
                Require(!c.F.Second.Dead && c.Stores.Length==4 && c.Stores.All(n=>!n.Dead && c.Final.Nodes.Contains(n)) &&
                    c.Stores[1].In[1]==c.F.Second && c.Stores[3].In[1]==c.F.Second,
                    "all four observable aggregate stores and exact high lanes must exist before native Plan",before);
            Program.Check(before.UnidentifiedNativeCalls.Count(o=>o.TargetAddress==Root && o.NoReturn==c.Native.NoReturn)==1,
                Profiles[profile].Name+": actual builder retains original unknown native call and NoReturn identity");
            Node[] effects=Effects(c.F.Function),inputs=[..c.Cleanup.In];
            var info=(CallInfo)c.Cleanup.Aux!;ArgSlot[] slots=[..info.Slots];
            var origins=info.SpeculativeStackInputs!;var entries=origins.ToArray();
            Node terminator=c.Final.Terminator!;
            var proofs=builder.PlanUnusedNativeCleanupInputs();
            Require(proofs.Count==1,"actual builder captures complete native/PLT/FDE/LSDA closure",before);
            int gp1=Array.IndexOf(slots,new ArgSlot(ArgSlotKind.IntReg,1));
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).SequenceEqual(new[]{c.Cleanup.Addr}) &&
                c.Cleanup.In.SequenceEqual(inputs.Where((_,i)=>i!=gp1)) &&
                ((CallInfo)c.Cleanup.Aux!).Slots.SequenceEqual(slots.Where((_,i)=>i!=gp1)) &&
                ((CallInfo)c.Cleanup.Aux!).NoReturn==c.Native.NoReturn &&
                ReferenceEquals(((CallInfo)c.Cleanup.Aux!).SpeculativeStackInputs,origins) &&
                origins.Count==entries.Length && entries.All(p=>origins.TryGetValue(p.Key,out var value) && value==p.Value),
                "only r1 is removed; all other GP/FP/stack slots, values, NoReturn and historical origins remain");
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0,"proof is single-use");
            DeadCode.Run(c.F.Function);
            var (next,after)=c.Build();
            Require(Effects(c.F.Function).SequenceEqual(effects) && !c.Cleanup.Dead &&
                ReferenceEquals(c.Final.Terminator,terminator) && c.Outputs.All(n=>!n.Dead && n.In.Single()==c.Cleanup),
                "native effects, real stores, original control flow and observed non-x1 outputs survive DCE",after);
            Require(stores ? !c.F.Second.Dead && c.Stores.All(n=>!n.Dead && c.Final.Nodes.Contains(n)) &&
                    c.Stores[1].In[1]==c.F.Second && c.Stores[3].In[1]==c.F.Second :
                    c.F.Second.Dead && c.Metadata.Dead,
                "real aggregate high words keep their producer; only an unobserved pure capture chain retires",after);
            Program.Check(next.PlanUnusedNativeCleanupInputs().Count==0 &&
                after.UnidentifiedNativeCalls.Count(o=>o.TargetAddress==Root && o.NoReturn==c.Native.NoReturn)==1 &&
                Program.Expressions(after).OfType<HOpaque>().Count(o=>o.Text==$"native_0x{Root:X}")==1,
                "fresh actual HIR keeps exactly one original unknown cleanup without re-trimming");
            if(c.Native.NoReturn)
                Program.Check(c.Final.Terminator!.Op==Op.Unreachable &&
                    after.Blocks.SelectMany(b=>b.Statements).OfType<HThrow>().Count(s=>s.Address==c.Cleanup.Addr)==1,
                    "begin_catch/terminate wrapper keeps original unreachable terminator and HIR throw");
            positive++;
        }

        foreach(var (name,mutate) in ClassMutations())
        foreach(bool stale in new[]{false,true})
        {
            var c=new Case();if(!stale)mutate(c);
            var (builder,_)=c.Build();var proofs=builder.PlanUnusedNativeCleanupInputs();
            if(stale){Program.Check(proofs.Count==1,name+": valid baseline before stale change");mutate(c);}
            string graph=c.F.IrSnapshot();Node[] inputs=[..c.Cleanup.In];Node[] effects=Effects(c.F.Function);
            Program.Check((stale || proofs.Count==0) && UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0 &&
                c.F.IrSnapshot()==graph && c.Cleanup.In.SequenceEqual(inputs) && Effects(c.F.Function).SequenceEqual(effects),
                name+(stale?": stale proof refuses without mutation":": initial capture refuses without mutation"));
            negative++;
        }
        foreach(var (name,mutate) in TerminationMutations())
        foreach(bool stale in new[]{false,true})
        {
            var c=new Case(Profiles.Length-1);if(!stale)mutate(c);
            var (builder,_)=c.Build();var proofs=builder.PlanUnusedNativeCleanupInputs();
            if(stale){Program.Check(proofs.Count==1,name+": valid terminal baseline");mutate(c);}
            string graph=c.F.IrSnapshot();Node[] inputs=[..c.Cleanup.In];
            Program.Check((stale || proofs.Count==0) && UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0 &&
                c.F.IrSnapshot()==graph && c.Cleanup.In.SequenceEqual(inputs),name+": terminal proof refuses");
            negative++;
        }
        // ABI identity alone does not freeze later native changes. Defined API
        // bodies are preserved effects and are checked as stale epochs, not
        // classified as pure or recognized by fabricated test implementations.
        foreach(bool terminal in new[]{false,true})
        foreach(var (name,change) in new (string,Action<Case>)[]
        {
            ("defined runtime body epoch",c=>c.Native.Word(c.Native.NoReturn?BeginBody:AllocateBody,0xD503201F)),
            ("remaining native call target epoch",c=>c.Native.Word(c.Native.NoReturn?TerminateBody+8:ClassBody+44*4,
                Bl(c.Native.NoReturn?TerminateBody+8:ClassBody+44*4,ThrowBody))),
            ("retained provenance dictionary epoch",c=>((CallInfo)c.Cleanup.Aux!).SpeculativeStackInputs=
                ((CallInfo)c.Cleanup.Aux!).SpeculativeStackInputs!.ToDictionary(p=>p.Key,p=>p.Value)),
            ("retained provenance entry epoch",c=>((CallInfo)c.Cleanup.Aux!).SpeculativeStackInputs![c.Stack]=(1,c.Stack.In[0])),
            ("unknown native HIR witness epoch",c=>c.Body!.UnidentifiedNativeCalls.Clear()),
            ("function graph epoch",c=>{_ = c.F.Function.NewNode(Op.Const,VT.I64,null);})
        })
        {
            var c=new Case(terminal?Profiles.Length-1:0);var (builder,_)=c.Build();
            var proofs=builder.PlanUnusedNativeCleanupInputs();Program.Check(proofs.Count==1,name+": epoch baseline");
            change(c);Node[] inputs=[..c.Cleanup.In];
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0 && c.Cleanup.In.SequenceEqual(inputs),
                name+": changed epoch refuses");
            negative++;
        }
        Console.WriteLine($"native runtime GP x1: PASS ({positive} positive, {negative} negative, {Program.Checks-first} checks)");
    }

    private static IEnumerable<(string,Action<Case>)> ClassMutations()
    {
        yield return ("root reads incoming x1",c=>c.Native.Word(Root+12,0xAA0103E9));
        yield return ("class thunk redirected",c=>c.Native.Word(ClassThunk,B(ClassThunk,MethodBody)));
        yield return ("class reads incoming x1",c=>c.Native.Word(ClassBody+6*4,0xAA0103E9));
        yield return ("class first runtime call redirected",c=>c.Native.Word(ClassBody+15*4,Bl(ClassBody+15*4,MethodBody)));
        yield return ("class alias call redirected",c=>c.Native.Word(ClassBody+110*4,Bl(ClassBody+110*4,ThreadThunk)));
        yield return ("class second alias differs",c=>c.Native.Word(ClassBody+122*4,Bl(ClassBody+122*4,ThreadThunk)));
        yield return ("class method call redirected",c=>c.Native.Word(ClassBody+152*4,Bl(ClassBody+152*4,HandleBody)));
        yield return ("class handle call redirected",c=>c.Native.Word(ClassBody+218*4,Bl(ClassBody+218*4,MethodBody)));
        yield return ("thread tail bypasses PLT",c=>c.Native.Word(ThreadThunk,B(ThreadThunk,MethodBody)));
        yield return ("thread alias does not reach same thunk",c=>c.Native.Word(ThreadAlias,B(ThreadAlias,ThreadPlt)));
        yield return ("handle reads incoming x1",c=>c.Native.Word(HandleBody+5*4,0xAA0103E9));
        yield return ("handle thread call redirected",c=>c.Native.Word(HandleBody+13*4,Bl(HandleBody+13*4,ThreadAlias)));
        yield return ("method reads incoming x1",c=>c.Native.Word(MethodBody,0xF9400028));
        yield return ("class cleanup LSDA changed",c=>c.Native.Byte(Lsda+6,0xB4));
        yield return ("class FDE extent changed",c=>c.Native.Word(c.Native.Fdes[ClassBody]+12,1056));
        yield return ("root FDE extent changed",c=>c.Native.Word(c.Native.Fdes[Root]+12,c.Native.RootSize-4));
        yield return ("root claims LSDA",c=>c.Native.Byte(c.Native.Fdes[Root]+16,8));
        yield return ("raw unwind index duplicate",c=>c.Native.Word(Header+20,unchecked((uint)(Fixture.StageAddress-Header))));
        yield return ("pthread raw symbol renamed",c=>c.Native.Byte(c.Native.NameAddresses[ThreadName],(byte)'X'));
        yield return ("pthread raw symbol weak",c=>c.Native.Byte(c.Native.SymbolRows[ThreadName]+4,0x22));
        yield return ("pthread raw symbol defined",c=>c.Native.Byte(c.Native.SymbolRows[ThreadName]+6,1));
        yield return ("pthread undefined value nonzero",c=>c.Native.Quad(c.Native.SymbolRows[ThreadName]+8,MethodBody));
        yield return ("pthread undefined size nonzero",c=>c.Native.Quad(c.Native.SymbolRows[ThreadName]+16,4));
        yield return ("pthread JUMP_SLOT type changed",c=>c.Native.Word(Relocs+4*24+8,1025));
        yield return ("pthread PLT opcode changed",c=>c.Native.Word(ThreadPlt+12,0xD65F03C0));
        yield return ("pthread cached import removed",c=>c.Native.Image.ImportSlots.Remove(Got+4*8));
        yield return ("pthread cached export invented",c=>c.Native.Image.Exports[ThreadName]=MethodBody);
        yield return ("dynamic symbol stride changed",c=>c.Native.Quad(Dynamic+3*16+8,32));
        yield return ("pending wrapper reads x1",c=>c.Native.Word(Implementation+4,0xAA0103F3));
        yield return ("null helper takes x1",c=>c.F.Analysis.Helpers.Add(NullThrow,
            new(HelperKind.ThrowNullReference,2,true,false,"not argumentless")));
        yield return ("normal cleanup incorrectly marked noreturn",c=>((CallInfo)c.Cleanup.Aux!).NoReturn=true);
        yield return ("observed cleanup x1 output",c=>c.ObserveOutput(CallResult.IntReturn2));
        yield return ("actual memory input remains",c=>c.Cleanup.In[1]=c.Stack);
        yield return ("duplicate r1 slot",c=>((CallInfo)c.Cleanup.Aux!).Slots[2]=new(ArgSlotKind.IntReg,1));
    }

    private static IEnumerable<(string,Action<Case>)> TerminationMutations()
    {
        yield return ("terminal loses NoReturn",c=>((CallInfo)c.Cleanup.Aux!).NoReturn=false);
        yield return ("terminal saves x1",c=>c.Native.Word(Root,0xF81F0FE1));
        yield return ("terminal APIs swapped",c=>c.Native.Word(Root+4,Bl(Root+4,TerminatePlt)));
        yield return ("terminal second call is begin_catch",c=>c.Native.Word(Root+8,Bl(Root+8,BeginPlt)));
        yield return ("begin_catch raw symbol changed",c=>c.Native.Byte(c.Native.NameAddresses[BeginName],(byte)'X'));
        yield return ("terminate raw symbol changed",c=>c.Native.Byte(c.Native.NameAddresses[TerminateName],(byte)'X'));
        yield return ("begin_catch defined size changed",c=>c.Native.Quad(c.Native.SymbolRows[BeginName]+16,152));
        yield return ("terminate raw relocation changed",c=>c.Native.Word(Relocs+3*24+8,1025));
        yield return ("terminate FDE changed",c=>c.Native.Word(c.Native.Fdes[TerminateBody]+12,64));
        yield return ("terminal observed x1 output",c=>c.ObserveOutput(CallResult.IntReturn2));
        yield return ("terminal observed low output",c=>c.ObserveOutput(CallResult.IntReturn));
        yield return ("terminal observed FP output",c=>c.ObserveOutput(CallResult.FloatLane0));
        yield return ("terminal actual memory input remains",c=>c.Cleanup.In[1]=c.Stack);
    }

    private static Node[] Effects(Function function)=>function.Blocks.SelectMany(b=>b.Nodes)
        .Where(n=>!n.Dead && n.Op is Op.Call or Op.Store or Op.Return or Op.TailCall or Op.Unreachable).ToArray();

    private static string FailureState(Case c,HMethod body)
    {
        Node[] owned=c.F.Function.Blocks.SelectMany(b=>b.Phis.Concat(b.Nodes)).ToArray();
        string NodeState(Node n)=>$"%{n.Id}/{n.Op}/{n.Type} dead={n.Dead} owned={owned.Contains(n)} pc=0x{n.Addr:X} "+
            "in=["+string.Join(",",n.In.Select(v=>$"%{v.Id}:{v.Op}/{v.Type}/{v.Imm}"))+"]";
        string Users(Node n)=>string.Join("; ",owned.Where(u=>!u.Dead && u.In.Contains(n)).Select(NodeState));
        return "second="+NodeState(c.F.Second)+"\nsecond-users="+Users(c.F.Second)+
            "\nmetadata="+NodeState(c.Metadata)+"\nmetadata-users="+Users(c.Metadata)+
            "\ncleanup="+NodeState(c.Cleanup)+
            "\nstores="+string.Join("; ",c.Stores.Select(NodeState))+
            "\nHIR problems="+string.Join("; ",body.Problems.Take(24))+
            "\nHIR notes="+string.Join("; ",body.Notes.Take(24))+
            "\nHIR opaque="+string.Join("; ",Program.Expressions(body).OfType<HOpaque>()
                .GroupBy(o=>o.Text).Select(g=>$"{g.Key}={g.Count()}"));
    }

    private sealed class Case
    {
        internal readonly NativeRuntimeGp1ElfFixture Native;
        internal readonly Fixture F;
        internal readonly Node Cleanup,Metadata,Stack;
        internal readonly Node[] Stores,Outputs;
        internal readonly Block Final;
        internal HMethod? Body;
        internal Case(int profile=0,bool retainStores=false)
        {
            Native=new(profile);F=new Fixture(Result.Scalar,image:Native.Image);
            F.Caller.Parameters[0].Type=F.Interface.Sig;F.Host.Methods=[F.Caller,F.Stage];
            F.Analysis.Helpers.Add(NullThrow,new(HelperKind.ThrowNullReference,0,true,false,"argumentless null throw"));
            F.Analysis.Helpers.Add(Pending,new(HelperKind.Throw,2,true,false,"broad pending throw"));
            Node returned=F.Join.Terminator!;F.Join.Nodes.Remove(returned);
            Block take=Block(6),bypass=Block(7),merge=Block(8);Final=Block(9);
            Node condition=F.Add(F.Join,Op.CmpNe,VT.I1,F.Function.Params[1],F.Constant(F.Join,0));
            F.Add(F.Join,Op.Branch,VT.None,condition);Link(F.Join,take);Link(F.Join,bypass);
            F.Add(take,Op.Jump,VT.None);Link(take,merge);
            Node narrow=F.Add(bypass,Op.ZExt,VT.I64,F.Constant(bypass,7,VT.I32));
            F.Add(bypass,Op.Jump,VT.None);Link(bypass,merge);
            Node phi=F.Function.NewNode(Op.Phi,VT.I64,merge,F.Second,narrow);merge.Phis.Add(phi);
            F.Add(merge,Op.Jump,VT.None);Link(merge,Final);
            Metadata=F.Function.NewNode(Op.Phi,VT.I64,Final,phi);Final.Phis.Add(Metadata);
            Node sp=F.Function.NewNode(Op.Param,VT.I64,null);sp.Imm=31;F.Function.Params[31]=sp;
            Node Address(int offset)=>F.Add(Final,Op.Add,VT.I64,sp,F.Constant(Final,offset));
            Stores=retainStores?
            [
                F.Add(Final,Op.Store,VT.None,Address(-64),F.First),
                F.Add(Final,Op.Store,VT.None,Address(-56),F.Second),
                F.Add(Final,Op.Store,VT.None,Address(-48),F.PayloadNode),
                F.Add(Final,Op.Store,VT.None,Address(-40),F.Second)
            ]:[];
            Stack=F.Add(Final,Op.Load,VT.I64,Address(0));
            Node fp=F.Constant(Final,unchecked((int)0x80000000),VT.I32);
            // These pairs are real observable memory, not private spills. Their
            // original cleanup receives the base address as GP0; StackPromotion
            // must retain both pairs while independently promoting SP-96. No
            // extent permission or fabricated retention list is supplied.
            Node context=retainStores?Address(-64):F.PayloadNode;
            Cleanup=F.Add(Final,Op.Call,VT.None,context,Metadata,F.Argument,F.First,fp,Stack);
            Cleanup.Aux=new CallInfo{Target=Root,NoReturn=Native.NoReturn,
                Slots=[new(ArgSlotKind.IntReg,0),new(ArgSlotKind.IntReg,1),new(ArgSlotKind.IntReg,2),
                    new(ArgSlotKind.IntReg,3),new(ArgSlotKind.FloatReg,0),new(ArgSlotKind.Stack,0)],
                SpeculativeStackInputs=new(){[Stack]=(0,Stack.In[0])}};
            Native.Word(Cleanup.Addr,Bl(Cleanup.Addr,Root));
            if(Native.NoReturn)
            {
                Outputs=[];
                F.Add(Final,Op.Unreachable,VT.None);
            }
            else
            {
                Node low=F.Add(Final,Op.Proj,VT.I64,Cleanup);low.Imm=CallResult.IntReturn;low.Addr=Cleanup.Addr;
                Node fpReturn=F.Add(Final,Op.Proj,VT.I32,Cleanup);fpReturn.Imm=CallResult.FloatLane0;fpReturn.Addr=Cleanup.Addr;
                Outputs=[low,fpReturn];Node bits=F.Add(Final,Op.ZExt,VT.I64,fpReturn);
                returned.In=[F.Add(Final,Op.Add,VT.I64,returned.In[0],F.Add(Final,Op.Add,VT.I64,low,bits))];
                returned.Block=Final;returned.Addr=Final.End-4;Final.Nodes.Add(returned);
            }
            F.Function.End=Final.End;
        }
        internal void PromoteStack()
        {
            Node sp=F.Function.Params[31];Node address=F.Insert(Stack,Op.Add,VT.I64,sp,F.Constant(Final,-96));
            Stack.In[0]=address;var info=(CallInfo)Cleanup.Aux!;var origins=info.SpeculativeStackInputs!;
            origins[Stack]=(0,address);var entries=origins.ToArray();
            foreach(var (id,value) in new[]{(6,101L),(7,202L)})
            {
                Block block=F.Function.Blocks.Single(b=>b.Id==id);Node term=block.Terminator!;
                Node slot=F.Insert(term,Op.Add,VT.I64,sp,F.Constant(block,-96));
                F.Insert(term,Op.Store,VT.None,slot,F.Constant(block,value));
            }
            _=StackPromotion.Run(F.Function);
            int index=info.Slots.IndexOf(new ArgSlot(ArgSlotKind.Stack,0));
            Program.Check(index>=0 && Cleanup.In[index] is {Op:Op.Phi,Type:VT.I64,Dead:false} &&
                Cleanup.In[index]!=Stack && Stack.Dead && ReferenceEquals(info.SpeculativeStackInputs,origins) &&
                origins.Count==entries.Length && entries.All(p=>origins.TryGetValue(p.Key,out var value) && value==p.Value),
                "real StackPromotion keeps historical dead Load origin while the current stack argument becomes Phi");
        }
        internal void Reorder()
        {
            var info=(CallInfo)Cleanup.Aux!;
            (Cleanup.In[1],Cleanup.In[4])=(Cleanup.In[4],Cleanup.In[1]);
            (info.Slots[1],info.Slots[4])=(info.Slots[4],info.Slots[1]);
        }
        internal void ObserveOutput(int lane)
        {
            VT type=lane is CallResult.IntReturn or CallResult.IntReturn2?VT.I64:VT.I32;
            Node projection=F.Function.NewNode(Op.Proj,type,Final,Cleanup);projection.Imm=lane;projection.Addr=Cleanup.Addr;
            Final.Nodes.Insert(Final.Nodes.IndexOf(Cleanup)+1,projection);
            Node term=Final.Terminator!;
            Node value=type==VT.I64?projection:F.Insert(term,Op.ZExt,VT.I64,projection);
            if(Native.NoReturn)
            {
                Node address=F.Insert(term,Op.Add,VT.I64,F.Function.Params[31],F.Constant(Final,-80));
                F.Insert(term,Op.Store,VT.None,address,value);
            }
            else term.In=[F.Insert(term,Op.Add,VT.I64,term.In[0],value)];
        }
        internal (HirBuilder Builder,HMethod Body) Build()
        {
            var builder=new HirBuilder(F.Analysis,new LiftedMethod{Method=F.Caller,Function=F.Function,
                Abi=F.Analysis.Abi.For(F.Caller,[],[]),Normalization=new NormalizeResult()});
            HMethod body=builder.Build();Body=body;return(builder,body);
        }
        private Block Block(int id)
        {var b=new Block{Id=id,Start=(ulong)(0x10000+id*0x80),End=(ulong)(0x10080+id*0x80)};F.Function.Blocks.Add(b);return b;}
        private static void Link(Block from,Block to){from.Succs.Add(to);to.Preds.Add(from);}
    }
}
