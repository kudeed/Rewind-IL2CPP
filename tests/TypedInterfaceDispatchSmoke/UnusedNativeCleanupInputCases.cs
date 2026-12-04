using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using static CleanupGpInputElfFixture;

internal static class UnusedNativeCleanupInputCases
{
    internal static void Run()
    {
        int first=Program.Checks, positive=0, negative=0;
        foreach(var profile in new[]{CleanupGpInputProfile.Navigation,CleanupGpInputProfile.Jumble,CleanupGpInputProfile.DailyMission})
        foreach(var (cpp,stores,reorder,promoted) in new[]{
            (false,false,false,false),(true,false,false,false),(true,true,false,false),
            (true,false,true,false),(true,false,false,true)})
        {
            var c=new Case(cpp,stores,profile); if(reorder) c.Reorder(); if(promoted) c.PromoteStack();
            var (builder,before)=c.Build();
            Program.Check(before.UnidentifiedNativeCalls.Count(o=>o.TargetAddress==Root)==1 &&
                builder.TypedInterfaceSearchCollapses.Count==0,"original cleanup and live secondary-return gap are present");
            Node[] effects=Effects(c.F.Function), inputs=[..c.Cleanup.In], projections=[c.Low,c.Float];
            ArgSlot[] slots=[..((CallInfo)c.Cleanup.Aux!).Slots];
            var origins=((CallInfo)c.Cleanup.Aux!).SpeculativeStackInputs!;
            var originEntries=origins!.ToArray();
            var proofs=builder.PlanUnusedNativeCleanupInputs();
            Program.Check(proofs.Count==1,profile+": actual builder captures the independent cleanup/PLT/FDE/LSDA proof");
            int input=Array.IndexOf(slots,new ArgSlot(ArgSlotKind.IntReg,1));
            var removed=UnusedNativeCleanupInput.Trim(c.F.Function,proofs);
            Program.Check(removed.SequenceEqual(new[]{c.Cleanup.Addr}) &&
                c.Cleanup.In.SequenceEqual(inputs.Where((_,i)=>i!=input)) &&
                ((CallInfo)c.Cleanup.Aux!).Slots.SequenceEqual(slots.Where((_,i)=>i!=input)) &&
                ReferenceEquals(((CallInfo)c.Cleanup.Aux!).SpeculativeStackInputs,origins) &&
                origins.Count==originEntries.Length &&
                originEntries.All(p=>origins.TryGetValue(p.Key,out var value) && value==p.Value),
                "only the exact r1 edge is removed; every other GP/FP/stack input and provenance object/entry is retained");
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0,"proof cannot run twice");
            DeadCode.Run(c.F.Function);
            Program.Check(Effects(c.F.Function).SequenceEqual(effects) && !c.Cleanup.Dead &&
                projections.All(n=>!n.Dead && ReferenceEquals(n.In.Single(),c.Cleanup)),
                "ordinary DCE retains the original cleanup, producer calls, stores and all observed projections");
            var (next,body)=c.Build();
            Program.Check(next.PlanUnusedNativeCleanupInputs().Count==0 &&
                body.UnidentifiedNativeCalls.Count(o=>o.TargetAddress==Root)==1 &&
                Program.Expressions(body).OfType<HOpaque>().Count(o=>o.Text==$"native_0x{Root:X}")==1,
                "same original effectful native call remains after actual HIR rebuild; native identity stays unresolved");
            if(stores)
            {
                Program.Check(!c.F.Second.Dead && c.Stores.Length==4 && c.Stores.All(n=>!n.Dead) &&
                    c.Stores[1].In[1]==c.F.Second && c.Stores[3].In[1]==c.F.Second &&
                    next.TypedInterfaceSearchCollapses.Count==0,
                    "both complete original aggregate stores keep their real high lanes and strict return-lane refusal");
            }
            else
            {
                Program.Check(c.F.Second.Dead && next.TypedInterfaceSearchCollapses.Count==1,
                    "only unobserved secondary-return/Phi nodes retire; the existing interface proof now closes");
                Program.Check(TypedInterfaceSearchCollapse.Fold(c.F.Function,next.TypedInterfaceSearchCollapses,
                    c.F.Analysis.Klass,c.F.Analysis.Helpers.KindAt)==1,"existing interface collapse consumes its own proof");
                DeadCode.Run(c.F.Function);var (_,final)=c.Build();
                Program.Check(final.UnidentifiedNativeCalls.Count(o=>o.TargetAddress==Root)==1 &&
                    !c.Cleanup.Dead && !c.Low.Dead && !c.Float.Dead,
                    "typed recovery leaves the native cleanup and its used outputs intact");
            }
            positive++;
        }

        foreach(var (name,mutate) in Mutations())
        {
            var c=new Case(); mutate(c); var (builder,_)=c.Build();
            string before=c.F.IrSnapshot();Node[] inputs=[..c.Cleanup.In];
            var proofs=builder.PlanUnusedNativeCleanupInputs();
            Program.Check(proofs.Count==0 && UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0 &&
                c.F.IrSnapshot()==before && c.Cleanup.In.SequenceEqual(inputs),name+": reject at initial capture without graph mutation");
            negative++;
        }
        foreach(var (name,mutate) in Mutations())
        {
            var c=new Case();var (builder,_)=c.Build();var proofs=builder.PlanUnusedNativeCleanupInputs();
            Program.Check(proofs.Count==1,name+": baseline is accepted before stale mutation");
            mutate(c);string before=c.F.IrSnapshot();Node[] inputs=[..c.Cleanup.In];
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0 &&
                c.F.IrSnapshot()==before && c.Cleanup.In.SequenceEqual(inputs),name+": stale proof is refused");
            negative++;
        }
        foreach(var (name,change) in new (string,Action<CallInfo,Case>)[]{
            ("origin dictionary replacement",(info,c)=>info.SpeculativeStackInputs=info.SpeculativeStackInputs!.ToDictionary(p=>p.Key,p=>p.Value)),
            ("historical origin entry added",(info,c)=>info.SpeculativeStackInputs![c.Low]=(0,c.Stack.In[0])),
            ("historical origin entry removed",(info,c)=>info.SpeculativeStackInputs!.Remove(c.Stack)),
            ("historical origin slot changed",(info,c)=>info.SpeculativeStackInputs![c.Stack]=(1,c.Stack.In[0])),
            ("historical origin address changed",(info,c)=>info.SpeculativeStackInputs![c.Stack]=(0,c.F.PayloadNode))})
        {
            var c=new Case();c.PromoteStack();var (builder,_)=c.Build();
            var proofs=builder.PlanUnusedNativeCleanupInputs();Node[] inputs=[..c.Cleanup.In];
            Program.Check(proofs.Count==1,name+": promoted baseline accepted before mutation");
            change((CallInfo)c.Cleanup.Aux!,c);
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0 &&
                c.Cleanup.In.SequenceEqual(inputs),name+": retained provenance epoch rejects stale change");
            negative++;
        }
        {
            var c=new Case();var (builder,_)=c.Build();var proofs=builder.PlanUnusedNativeCleanupInputs();
            Program.Check(proofs.Count==1,"API body epoch baseline");
            c.Native.Word(AllocateBody,0xD503201F);
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0,
                "a changed API implementation invalidates its captured bytes; no API purity is inferred");
            negative++;
        }
        {
            var c=new Case();var (builder,body)=c.Build();var proofs=builder.PlanUnusedNativeCleanupInputs();
            Program.Check(proofs.Count==1,"HIR mutation baseline");
            Program.Expressions(body).OfType<HOpaque>().Single(o=>o.Text==$"native_0x{Root:X}").Remark=true;
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0,"changed emitted effect witness is refused");
            negative++;
        }
        {
            var c=new Case();var (builder,_)=c.Build();var proofs=builder.PlanUnusedNativeCleanupInputs();
            Program.Check(proofs.Count==1,"function epoch baseline");
            _=c.F.Function.NewNode(Op.Const,VT.I64,null);
            Program.Check(UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0,"detached NextId change invalidates graph epoch");
            negative++;
        }
        foreach(var profile in new[]{CleanupGpInputProfile.Jumble,CleanupGpInputProfile.DailyMission})
        foreach(var (name,mutate) in ProfileMutations(profile))
        foreach(bool stale in new[]{false,true})
        {
            var c=new Case(profile:profile);
            if(!stale) mutate(c);
            var (builder,_)=c.Build();var proofs=builder.PlanUnusedNativeCleanupInputs();
            if(stale)
            {
                Program.Check(proofs.Count==1,profile+" "+name+": unchanged production profile is accepted");
                mutate(c);
            }
            string before=c.F.IrSnapshot();Node[] inputs=[..c.Cleanup.In];
            Program.Check((stale || proofs.Count==0) && UnusedNativeCleanupInput.Trim(c.F.Function,proofs).Count==0 &&
                c.F.IrSnapshot()==before && c.Cleanup.In.SequenceEqual(inputs),
                profile+" "+name+(stale?": stale proof rejects":": initial capture rejects"));
            negative++;
        }
        var diagnostic=DiagnosticCases();positive+=diagnostic.Positive;negative+=diagnostic.Negative;
        Console.WriteLine($"unused native cleanup GP input: PASS ({positive} positive, {negative} negative, {Program.Checks-first} checks)");
    }

    private static IEnumerable<(string,Action<Case>)> ProfileMutations(CleanupGpInputProfile profile)
    {
        bool jumble=profile==CleanupGpInputProfile.Jumble;
        ulong kill=Root+(jumble?40UL:44UL),ret=Root+(jumble?176UL:144UL);
        yield return("root copies incoming x1",c=>c.Native.Word(Root+8,0xAA0103F3));
        yield return("GP overwrite targets x0",c=>c.Native.Word(kill,jumble?0xAA1F03E0u:0xF9401900u));
        yield return("overwrite reads old x1",c=>c.Native.Word(kill,jumble?0xAA0103E1u:0xF9401821u));
        yield return("FP overwrite is not GP kill",c=>c.Native.Word(kill,0x1E204021));
        yield return("branch bypasses first kill",c=>c.Native.Word(Root+(jumble?32UL:16UL),jumble?0x34000068u:0x36F80128u));
        yield return("ClassInit before first kill remains refused",c=>
        {
            c.F.Analysis.Helpers.Add(0x8D00,new(HelperKind.ClassInit,1,false,false,"unary class init is not input proof"));
            c.Native.Word(Root+12,Bl(Root+12,0x8D00));
        });
        yield return("observed GP x1 return",c=>c.ObserveHigh());
        yield return("effectful input source load",c=>c.Cleanup.In[1]=c.F.Insert(c.Cleanup,Op.Load,VT.I64,c.F.PayloadNode));
        yield return("root raw FDE extent changed",c=>c.Native.Word(c.Native.Fdes[Root]+12,c.Native.RootSize-4));
        yield return("early return observes x1 as branch target",c=>c.Native.Word(ret,0xD65F0020));
        if(jumble)
        {
            yield return("second branch no longer kills x1",c=>c.Native.Word(Root+64,0xAA1F03E0));
            yield return("store before second kill reads x1",c=>c.Native.Word(Root+60,0xF8020C01));
        }
    }

    private static (int Positive,int Negative) DiagnosticCases()
    {
        var priorSink=NativeCleanupInputDiagnostic.DiagnosticSink;
        var priorSelection=NativeCleanupInputDiagnostic.DiagnosticSelection;
        try
        {
            var c=new Case(profile:CleanupGpInputProfile.DailyMission);c.PromoteStack();
            var (builder,_)=c.Build();string before=c.F.IrSnapshot();
            int gpInput=((CallInfo)c.Cleanup.Aux!).Slots.IndexOf(new ArgSlot(ArgSlotKind.IntReg,1));
            Node currentGp=c.Cleanup.In[gpInput];
            var records=new List<string>();
            NativeCleanupInputDiagnostic.DiagnosticSelection=(function,pc)=>function==c.F.Function.Address && pc==c.Cleanup.Addr;
            NativeCleanupInputDiagnostic.DiagnosticSink=records.Add;
            var proofs=builder.PlanUnusedNativeCleanupInputs();
            using var snapshot=System.Text.Json.JsonDocument.Parse(records.Single(record=>
                record.Contains("\"stage\":\"capture-accepted\"",StringComparison.Ordinal)));
            var root=snapshot.RootElement;
            Program.Check(proofs.Count==1 && c.F.IrSnapshot()==before &&
                root.GetProperty("schema").GetString()=="rewind.native-cleanup-gp-input.plan.v1" &&
                root.GetProperty("function").GetString()==$"0x{c.F.Function.Address:X}" &&
                root.GetProperty("call_pc").GetString()==$"0x{c.Cleanup.Addr:X}" &&
                root.GetProperty("origins")[0].GetProperty("key").GetProperty("id").GetInt32()==c.Stack.Id &&
                root.GetProperty("origins")[0].GetProperty("key").GetProperty("dead").GetBoolean() &&
                root.GetProperty("use_edges").EnumerateArray().Any(edge=>
                    edge.GetProperty("from").GetInt32()==currentGp.Id && edge.GetProperty("to").GetInt32()==c.Cleanup.Id),
                "selected passive JSON freezes actual primary input/use edges and the dead historical stack key without graph mutation");
            int failures=NativeCleanupInputDiagnostic.DiagnosticFailures;records.Clear();
            NativeCleanupInputDiagnostic.DiagnosticSelection=(_,_)=>false;
            Program.Check(builder.PlanUnusedNativeCleanupInputs().Count==1 && records.Count==0 &&
                NativeCleanupInputDiagnostic.DiagnosticFailures==failures && c.F.IrSnapshot()==before,
                "selection rejects before snapshot/sink and cannot reject a valid native proof");
            NativeCleanupInputDiagnostic.DiagnosticSelection=(_,_)=>throw new InvalidOperationException("fixture selector");
            Program.Check(builder.PlanUnusedNativeCleanupInputs().Count==1 &&
                NativeCleanupInputDiagnostic.DiagnosticFailures>failures && c.F.IrSnapshot()==before,
                "throwing passive selector is isolated and counted");
            failures=NativeCleanupInputDiagnostic.DiagnosticFailures;
            NativeCleanupInputDiagnostic.DiagnosticSelection=(function,pc)=>function==c.F.Function.Address && pc==c.Cleanup.Addr;
            NativeCleanupInputDiagnostic.DiagnosticSink=_=>throw new InvalidOperationException("fixture sink");
            Program.Check(builder.PlanUnusedNativeCleanupInputs().Count==1 &&
                NativeCleanupInputDiagnostic.DiagnosticFailures>failures && c.F.IrSnapshot()==before,
                "throwing passive sink is isolated and counted without changing native acceptance");
            return(1,3);
        }
        finally
        {
            NativeCleanupInputDiagnostic.DiagnosticSink=priorSink;
            NativeCleanupInputDiagnostic.DiagnosticSelection=priorSelection;
        }
    }

    private static Node[] Effects(Function function)=>function.Blocks.SelectMany(b=>b.Nodes)
        .Where(n=>!n.Dead && n.Op is Op.Call or Op.Store).ToArray();

    private static IEnumerable<(string,Action<Case>)> Mutations()
    {
        yield return("root reads incoming x1",c=>c.Native.Word(Root+8,0xAA0103F3));
        yield return("root W overwrite targets x0",c=>c.Native.Word(Root+68,0x12800000));
        yield return("root RET transfers through x1",c=>c.Native.Word(Root+140,0xD65F0020));
        yield return("root effect after RET changed",c=>c.Native.Word(Root+148,Bl(Root+148,0x8700)));
        yield return("pending thunk reads x1",c=>c.Native.Word(Pending,0xAA0103E0));
        yield return("pending thunk unknown target",c=>c.Native.Word(Pending+4,Bl(Pending+4,0x8700)));
        yield return("pending implementation reads x1",c=>c.Native.Word(Implementation+8,0xAA0103E0));
        yield return("allocation call lacks exact PLT identity",c=>c.Native.Word(Implementation+12,Bl(Implementation+12,0x8700)));
        yield return("FP operation is not a GP kill",c=>c.Native.Word(Implementation+16,0x1E204021));
        yield return("unknown null throw",c=>c.F.Analysis.Helpers.Add(NullThrow,new(HelperKind.ThrowNullReference,1,true,false,"one argument")));
        yield return("PLT ADD disagrees with LDR slot",c=>c.Native.Word(AllocatePlt+8,0x91000210));
        yield return("PLT BR uses a different register",c=>c.Native.Word(AllocatePlt+12,0xD61F0200));
        yield return("cached import name changed",c=>c.Native.Image.ImportStubs[AllocatePlt]="malloc");
        yield return("cached GOT symbol changed",c=>c.Native.Image.SlotSymbols[Got]="malloc");
        yield return("cached API export changed",c=>c.Native.Image.Exports[AllocateName]=ThrowBody);
        yield return("API GOT value changed",c=>c.Native.Quad(Got,ThrowBody));
        yield return("raw symbol is not GLOBAL FUNC",c=>c.Native.Byte(Symbols+28,0x11));
        yield return("raw API symbol name changed",c=>c.Native.Byte(Strings+1,(byte)'X'));
        yield return("raw JUMP_SLOT symbol changed",c=>c.Native.Quad(Relocs+8,(2UL<<32)|1026));
        yield return("raw relocation is not JUMP_SLOT",c=>c.Native.Quad(Relocs+8,(1UL<<32)|1025));
        yield return("raw duplicate slot relocation",c=>c.Native.Quad(Relocs+24,Got));
        yield return("raw dynamic PLTREL is not RELA",c=>c.Native.Quad(Dynamic+6*16+8,17));
        yield return("ordinary relocation aliases API slot",c=>c.Native.Quad(OtherRelocs,Got));
        yield return("writable native code alias",c=>c.Native.Image.Sections.Add(new("alias",Root,152,SectionFlags.Read|SectionFlags.Write|SectionFlags.Execute)));
        yield return("writable symbol table alias",c=>c.Native.Image.Sections.Add(new("alias",Symbols,96,SectionFlags.Read|SectionFlags.Write)));
        yield return("native root raw FDE extent",c=>c.Native.Word(c.Native.Fdes[Root]+12,148));
        yield return("native root cached range",c=>{int i=c.Native.Image.FunctionTable.FindIndex(r=>r.Start==Root);c.Native.Image.FunctionTable[i]=new(Root,Root+148,0);});
        yield return("pending raw FDE extent",c=>c.Native.Word(c.Native.Fdes[Pending]+12,4));
        yield return("raw CIE profile",c=>c.Native.Byte(Frame+10,(byte)'P'));
        yield return("raw header duplicate start",c=>c.Native.Word(Header+12+2*8,unchecked((uint)(Root-Header))));
        yield return("allocator raw FDE extent",c=>c.Native.Word(c.Native.Fdes[AllocateBody]+12,12));
        yield return("allocator LSDA encoding changed",c=>c.Native.Byte(Lsda+1,0xFF));
        yield return("allocator personality changed",c=>c.Native.Image.SlotSymbols[Personality]="unknown_personality");
        yield return("caller native BL changed",c=>c.Native.Word(c.Cleanup.Addr,Bl(c.Cleanup.Addr,Pending)));
        yield return("duplicate GP x1 slot",c=>((CallInfo)c.Cleanup.Aux!).Slots[2]=new(ArgSlotKind.IntReg,1));
        yield return("missing GP x0 slot",c=>((CallInfo)c.Cleanup.Aux!).Slots[0]=new(ArgSlotKind.IntReg,8));
        yield return("nonreturning MIR call",c=>((CallInfo)c.Cleanup.Aux!).NoReturn=true);
        yield return("indirect MIR call",c=>((CallInfo)c.Cleanup.Aux!).Indirect=true);
        yield return("source deferred load",c=>c.Cleanup.In[1]=c.F.Insert(c.Cleanup,Op.Load,VT.I64,c.F.PayloadNode));
        yield return("source signed extension",c=>{c.Narrow.Op=Op.SExt;});
        yield return("observed GP x1 return",c=>c.ObserveHigh());
    }

    private sealed class Case
    {
        internal readonly CleanupGpInputElfFixture Native;
        internal readonly Fixture F;
        internal readonly Node Cleanup,Low,Float,Metadata,Narrow,Stack;
        internal readonly Node[] Stores;
        internal readonly Block Final;
        internal Case(bool cpp=true,bool retainStores=false,CleanupGpInputProfile profile=CleanupGpInputProfile.Navigation)
        {
            Native=new(cpp,profile);F=new Fixture(Result.Scalar,image:Native.Image);
            F.Caller.Parameters[0].Type=F.Interface.Sig;F.Host.Methods=[F.Caller,F.Stage];
            F.Analysis.Helpers.Add(NullThrow,new(HelperKind.ThrowNullReference,0,true,false,"argumentless null throw"));
            // Deliberately retain the broad registry signature: the new proof has
            // to follow the real thunk/implementation instead of trusting Throw(2).
            F.Analysis.Helpers.Add(Pending,new(HelperKind.Throw,2,true,false,"broad pending throw"));
            Node returned=F.Join.Terminator!;F.Join.Nodes.Remove(returned);
            Block take=Block(6),bypass=Block(7),merge=Block(8);Final=Block(9);
            Node condition=F.Add(F.Join,Op.CmpNe,VT.I1,F.Function.Params[1],F.Constant(F.Join,0));
            F.Add(F.Join,Op.Branch,VT.None,condition);Link(F.Join,take);Link(F.Join,bypass);
            F.Add(take,Op.Jump,VT.None);Link(take,merge);
            Narrow=F.Add(bypass,Op.ZExt,VT.I64,F.Constant(bypass,7,VT.I32));
            F.Add(bypass,Op.Jump,VT.None);Link(bypass,merge);
            Node firstPhi=F.Function.NewNode(Op.Phi,VT.I64,merge,F.Second,Narrow);merge.Phis.Add(firstPhi);
            F.Add(merge,Op.Jump,VT.None);Link(merge,Final);
            Metadata=F.Function.NewNode(Op.Phi,VT.I64,Final,firstPhi);Final.Phis.Add(Metadata);
            Node sp=F.Function.NewNode(Op.Param,VT.I64,null);sp.Imm=31;F.Function.Params[31]=sp;
            Node Address(int offset)=>F.Add(Final,Op.Add,VT.I64,sp,F.Constant(Final,offset));
            if(retainStores)
            {
                Stores=[
                    F.Add(Final,Op.Store,VT.None,Address(-64),F.First),
                    F.Add(Final,Op.Store,VT.None,Address(-56),F.Second),
                    F.Add(Final,Op.Store,VT.None,Address(-48),F.PayloadNode),
                    F.Add(Final,Op.Store,VT.None,Address(-40),F.Second)];
            }
            else Stores=[];
            Stack=F.Add(Final,Op.Load,VT.I64,Address(0));
            Node fp=F.Constant(Final,unchecked((int)0x80000000),VT.I32);
            Cleanup=F.Add(Final,Op.Call,VT.None,F.PayloadNode,Metadata,F.Argument,F.First,fp,Stack);
            Cleanup.Aux=new CallInfo{Target=Root,Slots=[new(ArgSlotKind.IntReg,0),new(ArgSlotKind.IntReg,1),
                new(ArgSlotKind.IntReg,2),new(ArgSlotKind.IntReg,3),new(ArgSlotKind.FloatReg,0),new(ArgSlotKind.Stack,0)],
                SpeculativeStackInputs=new(){[Stack]=(0,Stack.In[0])}};
            Native.Word(Cleanup.Addr,Bl(Cleanup.Addr,Root));
            Low=F.Add(Final,Op.Proj,VT.I64,Cleanup);Low.Imm=CallResult.IntReturn;Low.Addr=Cleanup.Addr;
            Float=F.Add(Final,Op.Proj,VT.I32,Cleanup);Float.Imm=CallResult.FloatLane0;Float.Addr=Cleanup.Addr;
            Node bits=F.Add(Final,Op.ZExt,VT.I64,Float);
            returned.In=[F.Add(Final,Op.Add,VT.I64,returned.In[0],F.Add(Final,Op.Add,VT.I64,Low,bits))];
            returned.Block=Final;returned.Addr=Final.End-4;Final.Nodes.Add(returned);F.Function.End=Final.End;
        }
        internal void PromoteStack()
        {
            // Exercise the production promotion pass, not a fabricated current
            // Phi/key match: two real incoming stores yield one SSA stack value,
            // while CallInfo keeps the original capture Load as historical key.
            Node sp=F.Function.Params[31];
            Node address=F.Insert(Stack,Op.Add,VT.I64,sp,F.Constant(Final,-96));
            Stack.In[0]=address;
            var info=(CallInfo)Cleanup.Aux!;
            var origins=info.SpeculativeStackInputs!;
            origins[Stack]=(0,address);
            foreach(var (id,value) in new[]{(6,101L),(7,202L)})
            {
                Block block=F.Function.Blocks.Single(b=>b.Id==id);Node term=block.Terminator!;
                Node slot=F.Insert(term,Op.Add,VT.I64,sp,F.Constant(block,-96));
                F.Insert(term,Op.Store,VT.None,slot,F.Constant(block,value));
            }
            var originalEntries=origins.ToArray();
            _=StackPromotion.Run(F.Function);
            int stackInput=info.Slots.IndexOf(new ArgSlot(ArgSlotKind.Stack,0));
            Program.Check(stackInput>=0 && Cleanup.In[stackInput] is {Op:Op.Phi,Type:VT.I64,Dead:false} &&
                !ReferenceEquals(Cleanup.In[stackInput],Stack) && Stack.Dead &&
                ReferenceEquals(info.SpeculativeStackInputs,origins) &&
                origins.Count==originalEntries.Length &&
                originalEntries.All(p=>origins.TryGetValue(p.Key,out var value) && value==p.Value),
                "production StackPromotion yields a current Phi and retains the distinct dead Load provenance key");
        }
        internal void Reorder()
        {
            var info=(CallInfo)Cleanup.Aux!;
            (Cleanup.In[1],Cleanup.In[4])=(Cleanup.In[4],Cleanup.In[1]);
            (info.Slots[1],info.Slots[4])=(info.Slots[4],info.Slots[1]);
        }
        internal void ObserveHigh()
        {
            Node high=F.Function.NewNode(Op.Proj,VT.I64,Final,Cleanup);high.Imm=CallResult.IntReturn2;high.Addr=Cleanup.Addr;
            Final.Nodes.Insert(Final.Nodes.IndexOf(Float)+1,high);
            Node ret=Final.Terminator!;ret.In=[F.Insert(ret,Op.Add,VT.I64,ret.In[0],high)];
        }
        internal (HirBuilder Builder,HMethod Body) Build()
        {
            var builder=new HirBuilder(F.Analysis,new LiftedMethod{Method=F.Caller,Function=F.Function,
                Abi=F.Analysis.Abi.For(F.Caller,[],[]),Normalization=new NormalizeResult()});
            return(builder,builder.Build());
        }
        private Block Block(int id)
        {var block=new Block{Id=id,Start=(ulong)(0x10000+id*0x80),End=(ulong)(0x10080+id*0x80)};F.Function.Blocks.Add(block);return block;}
        private static void Link(Block from,Block to){from.Succs.Add(to);to.Preds.Add(from);}
    }
}
