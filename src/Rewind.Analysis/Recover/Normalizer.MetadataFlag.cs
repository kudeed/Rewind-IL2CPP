using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // Native addresses can remain Add(Const page, Const offset) until late
    // SSA folding. Do not extend this to arbitrary pointer expressions.
    internal static bool FlagConstant(Node n, out ulong value,int depth=0)
    {
        int budget=256;
        return FlagConstantCore(n,out value,depth,ref budget);
    }

    private static bool FlagConstantCore(Node n,out ulong value,int depth,ref int budget)
    {
        value=0;
        if(depth>8||--budget<0)return false;
        if(n.IsConst){value=n.UImm;return true;}
        // Resolve only a finite connected graph of equal-width Phi copies.
        // The SCC may contain backedges to other Phis, but every reachable
        // component must reach a concrete anchor; a free, uninitialized
        // cycle must never inherit some unrelated component's constant.
        if(n.Op==Op.Phi)return FlagPhiConstant(n,out value,depth,ref budget);
        if(n.Op==Op.Add&&n.Type==VT.I64&&n.In.Length==2&&
           FlagConstantCore(n.In[0],out ulong a,depth+1,ref budget)&&FlagConstantCore(n.In[1],out ulong b,depth+1,ref budget))
        {value=unchecked(a+b);return true;}
        if(n.Op is Op.Trunc or Op.ZExt&&n.In.Length==1&&FlagConstantCore(n.In[0],out ulong v,depth+1,ref budget))
        {value=v&n.Type.Mask();return true;}
        return false;
    }

    private static bool FlagPhiConstant(Node root,out ulong value,int depth,ref int budget)
    {
        value=0;
        if(!root.Type.IsInt())return false;
        var members=new HashSet<Node>{root};
        var work=new Stack<Node>();work.Push(root);
        var predecessors=new Dictionary<Node,List<Node>>();
        var anchored=new HashSet<Node>();
        bool seen=false;
        while(work.Count!=0)
        {
            Node phi=work.Pop();
            if(--budget<0||phi is not {Op:Op.Phi,Dead:false,Block:{ } owner}||
               phi.Type!=root.Type||phi.In.Length is 0 or >32||
               phi.In.Length!=owner.Preds.Count||!owner.Phis.Contains(phi))return false;
            foreach(Node input in phi.In)
            {
                if(--budget<0||input.Dead||input.Type!=root.Type)return false;
                if(input.Op==Op.Phi)
                {
                    if(!predecessors.TryGetValue(input,out var users))predecessors[input]=users=[];
                    users.Add(phi);
                    if(members.Add(input))work.Push(input);
                    continue;
                }
                // Ordinary expressions are evaluated separately with the same
                // depth/work budget. No arithmetic is solved through a cycle.
                if(!FlagConstantCore(input,out ulong held,depth+1,ref budget)||
                   seen&&held!=value)return false;
                value=held;seen=true;anchored.Add(phi);
            }
        }
        if(!seen)return false;
        // Propagate reachability of a real anchor backwards along copy edges.
        // This also rejects an unanchored SCC feeding an otherwise anchored Phi.
        var propagation=new Queue<Node>(anchored);
        while(propagation.TryDequeue(out Node? current))
            if(predecessors.TryGetValue(current,out var users))
                foreach(Node user in users)
                    if(anchored.Add(user))propagation.Enqueue(user);
        return anchored.Count==members.Count;
    }

    internal static bool FlagCondition(Node cond,out Node load,out bool initializedTrue)
    {
        load=null!;initializedTrue=false;
        if(cond.Op is not(Op.CmpEq or Op.CmpNe)||cond.In.Length!=2)return false;
        var a=cond.In[0];var b=cond.In[1];
        if(a.IsConstValue(0))(a,b)=(b,a);
        if(!b.IsConstValue(0))return false;
        // TBZ/TBNZ on bit zero is lifted as ((byteLoad zext) & 1) ==/!= 0.
        // Admit only that exact low-bit test; other bit masks are payload tests.
        if(a.Op==Op.And&&a.In.Length==2)
        {
            if(a.In[0].IsConstValue(1)&&a.In[0].Type==a.Type)a=a.In[1];
            else if(a.In[1].IsConstValue(1)&&a.In[1].Type==a.Type)a=a.In[0];
            else return false;
        }
        if(a.Op==Op.ZExt&&a.In.Length==1)a=a.In[0];
        if(a is not{Op:Op.Load,Type:VT.I8,In.Length:1})return false;
        load=a;initializedTrue=cond.Op==Op.CmpNe;return true;
    }

    internal static bool FlagStore(Node n,ulong address)
        =>n is {Op:Op.Store,In.Length:2}&&n.In[1].Type==VT.I8&&
          FlagConstant(n.In[0],out ulong va)&&va==address&&
          FlagConstant(n.In[1],out ulong v)&&v==1;

    // A branch entirely within the same protected region can lose its
    // metadata-only cold arm without crossing, creating, or deleting a try
    // entry. Require the actual lifted gate and its protected/handler edges
    // for every enclosing scope. No handler or nested-handler case is admitted.
    internal static bool MetadataGuardScope(Function fn, Block guard, Block cold, Block warm)
    {
        int scope=guard.Scope;
        if(scope!=cold.Scope||scope!=warm.Scope)return false;
        if(scope==-1)return true;
        if(scope<0)return false;
        var seen=new HashSet<int>();
        for(int current=scope;current>=0;)
        {
            if((current&1)!=0||!seen.Add(current)||seen.Count>16||
               (current>>1)>=fn.TryRegions.Count)return false;
            TryRegionInfo region=fn.TryRegions[current>>1];
            if(region.Index!=(current>>1)||region.Funclet==0||region.Outer < -1)return false;
            Block[] gates=fn.TryGates().Where(x=>x.Region==region.Index).Select(x=>x.Gate).ToArray();
            if(gates.Length!=1)return false;
            Block gate=gates[0];
            if(gate.Scope!=region.Outer||gate.Succs.Count!=2||
               ReferenceEquals(gate.Succs[0],gate.Succs[1])||
               gate.Succs[0].Scope!=current+1||gate.Succs[1].Scope!=current||
               !gate.Succs[0].Preds.Contains(gate)||!gate.Succs[1].Preds.Contains(gate)||
               ReferenceEquals(gate,guard)||ReferenceEquals(gate,cold)||ReferenceEquals(gate,warm)||
               gate.Succs.Contains(cold)||gate.Succs.Contains(warm))return false;
            current=region.Outer;
        }
        return true;
    }

    // Validate the cold arm while its real metadata initializer still exists.
    // The generated code performs only metadata initialization and marks
    // its private byte. Managed metadata resolution owns these operations.
    private void FoldLateMetadataFlags()
    {
        if(Environment.GetEnvironmentVariable("REWIND_NO_PROVEN_LATE_METADATA_FLAGS")!=null||
           program.Model.Image.Arch!=CpuArch.Arm64||
           program.Model.Image.Format!=ImageFormat.Elf)return;
        // Never cross an EH boundary. A protected-code guard additionally needs
        // the exact original lifted try gate and identical scope on both arms.
        var image=program.Model.Image;
        int sites=0;
        foreach(var guard in _fn.Blocks.ToArray())
        {
            if(guard.Terminator is not{Op:Op.Branch,In.Length:1} term||guard.Succs.Count!=2||
               !FlagCondition(term.In[0],out var flag,out bool initializedTrue)||flag.Block!=guard||
               !FlagConstant(flag.In[0],out ulong address)||IsMetadataSlot(address)||
               image.SectionAt(address) is not{IsWritable:true,IsExecutable:false})continue;
            var warm=guard.Succs[initializedTrue?0:1];
            var cold=guard.Succs[initializedTrue?1:0];
            if(cold==warm||!MetadataGuardScope(_fn,guard,cold,warm))continue;

            // Native metadata initialization is sometimes split into a short
            // linear cold chain: helper call(s), then a separate byte-store
            // block, then the warm join. Follow only single-predecessor,
            // single-successor Jump blocks in the same EH scope. No branch,
            // side entry, loop, handler crossing, or unbounded chain.
            var coldChain=new List<Block>();
            Block current=cold,previous=guard;
            while(!ReferenceEquals(current,warm))
            {
                if(coldChain.Count>=8||ReferenceEquals(current,_fn.Entry)||
                   current.Scope!=guard.Scope||current.Preds.Count!=1||
                   !ReferenceEquals(current.Preds[0],previous)||current.Phis.Any(n=>!n.Dead)||
                   current.Succs.Count!=1||current.Terminator?.Op!=Op.Jump||
                   coldChain.Contains(current)) { coldChain.Clear();break; }
                coldChain.Add(current);
                previous=current;
                current=current.Succs[0];
            }
            if(coldChain.Count==0||!ReferenceEquals(current,warm)||
               warm.Preds.Count(p=>ReferenceEquals(p,guard))!=1||
               warm.Preds.Count(p=>ReferenceEquals(p,previous))!=1||
               warm.Phis.Any(p=>!p.Dead&&p.In.Length!=warm.Preds.Count))continue;
            var coldNodes=coldChain.SelectMany(b=>b.Nodes).Where(n=>!n.Dead).ToList();
            var stores=coldNodes.Where(n=>n.Op==Op.Store).ToArray();
            var calls=coldNodes.Where(n=>n.Op==Op.Call).ToArray();
            if(stores.Length!=1||calls.Length==0||!FlagStore(stores[0],address))continue;
            var store=stores[0];
            // This pass covers only cases missed by the earlier constant-byte
            // pattern; do not perturb existing simple proven outputs.
            if(flag.In[0].IsConst&&store.In[0].IsConst&&store.In[1].IsConst)continue;
            bool Slot(Node? n)
            {
                if(n==null)return false;
                if(FlagConstant(n,out ulong slot))return IsMetadataSlot(slot);
                return n is {Op:Op.Load,Type:VT.I64,In.Length:1}&&
                    FlagConstant(n.In[0],out ulong got)&&
                    MetadataGotLoad.TryResolve(image,got,IsMetadataSlot,out _);
            }
            // A cold arm may initialize several metadata slots before setting one
            // method-initialized byte. Every call must be the exact void one-slot
            // metadata helper, every argument a resolved metadata slot, and every
            // call must precede the single private flag store.
            bool Initializer(Node call)=>call is { Op:Op.Call,Type:VT.None,In.Length:1,
                    Aux:CallInfo { Indirect:false,NoReturn:false,Intrinsic:null,Slots.Count:1 } info }&&
                info.Slots[0] is { Kind:ArgSlotKind.IntReg,Index:0 }&&
                program.Helpers.At(info.Target) is { Kind:HelperKind.MetadataInit,IntArgs:1,
                    NoReturn:false,ReturnsValue:false }&&Slot(IntArg(call,0))&&
                coldNodes.IndexOf(call)<coldNodes.IndexOf(store);
            if(calls.Any(call=>!Initializer(call)))continue;
            // Extra IR loads at any metadata call address are the lifter's
            // speculative ABI argument reads, not native instructions. Any other
            // load must be a proven RELRO metadata pointer read.
            bool SafeRead(Node n)=>calls.Any(call=>n.Addr==call.Addr)||
                n.Type==VT.I64&&FlagConstant(n.In[0],out ulong got)&&
                MetadataGotLoad.TryResolve(image,got,IsMetadataSlot,out _);
            if(coldNodes.Any(n=>n.Op==Op.Load&&!SafeRead(n)))continue;
            // The only values allowed to leave the cold chain are edge-specific
            // inputs of phis in its immediate warm join. RemoveEdge will drop
            // precisely that input when the cold predecessor disappears.
            var coldValues=new HashSet<Node>(coldNodes);
            int coldInput=warm.Preds.IndexOf(previous);
            bool escapes=false;
            foreach(Block block in _fn.Blocks)
            {
                if(coldChain.Contains(block))continue;
                foreach(Node node in block.Phis.Concat(block.Nodes))
                {
                    if(node.Dead)continue;
                    for(int i=0;i<node.In.Length;i++)
                        if(coldValues.Contains(node.In[i])&&
                           !(ReferenceEquals(block,warm)&&node.Op==Op.Phi&&i==coldInput))
                            escapes=true;
                }
            }
            if(escapes)continue;
            if(!image.IsMapped(flag.Addr,4)||!image.IsMapped(store.Addr,4)||
               (image.U32(flag.Addr)&0xffc00000u)!=0x39400000u||
               (image.U32(store.Addr)&0xffc00000u)!=0x39000000u)continue;
            term.In[0]=_b.Const(VT.I1,initializedTrue?1:0);
            sites++;
        }
        if(sites>0)_result.ReceiverNotes.Add($"proven late metadata initialization guards: {sites} sites");
    }
}
