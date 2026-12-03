using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
void Check(bool ok,string message) { if(!ok) throw new InvalidDataException(message); }
Node C(long k)=>new(){Op=Op.Const,Type=VT.I64,Imm=k};
(Function Fn,Node Phi,Node Use,Node Sp) Make(long rightOffset=-384)
{
 var fn=new Function{Regs=RegisterModel.Arm64};
 var entry=new Block();var left=new Block();var right=new Block();var join=new Block();
 fn.Blocks=[entry,left,right,join]; entry.Succs=[left,right];left.Preds=[entry];right.Preds=[entry];
 left.Succs=[join];right.Succs=[join];join.Preds=[left,right];
 var sp=fn.NewNode(Op.Param,VT.I64,null);fn.Params[fn.Regs.StackPointer]=sp;
 var a=fn.NewNode(Op.Add,VT.I64,left,sp,C(-384));left.Nodes.Add(a);
 var b=fn.NewNode(Op.Add,VT.I64,right,sp,C(rightOffset));right.Nodes.Add(b);
 var phi=fn.NewNode(Op.Phi,VT.I64,join,a,b);join.Phis.Add(phi);
 var slot=fn.NewNode(Op.Add,VT.I64,join,phi,C(0xc8));
 var local=fn.NewNode(Op.Add,VT.I64,join,phi,C(0xd0));
 var save=fn.NewNode(Op.Store,VT.None,join,slot,local);
 var load=fn.NewNode(Op.Load,VT.I64,join,slot);
 var use=fn.NewNode(Op.Call,VT.None,join,load);use.Aux=new CallInfo();
 join.Nodes=[slot,local,save,load,use];return(fn,phi,use,sp);
}
var good=Make();Check(ParkedAddresses.Run(good.Fn),"Equal original SP arms must canonicalize and resolve parked receiver");
Check(good.Use.In[0].Op==Op.Add && good.Use.In[0].In[0]==good.Sp && good.Use.In[0].In[1].Imm==-176,"Timer receiver must be SP-384+208, not overlapping NativeArray payload");
var different=Make(-376);ParkedAddresses.Canonicalize(different.Fn);Check(!different.Phi.Dead,"Unequal stack arms cannot choose an offset");
var narrow=Make();narrow.Phi.In[1].Type=VT.I32;ParkedAddresses.Canonicalize(narrow.Fn);Check(!narrow.Phi.Dead,"Narrow incoming pointer is not full-width address");
var cycle=Make();cycle.Phi.In[1]=cycle.Phi;ParkedAddresses.Canonicalize(cycle.Fn);Check(!cycle.Phi.Dead,"Cyclic pointer requires separate proof");
var unknown=Make();unknown.Phi.In[1]=new Node{Op=Op.Param,Type=VT.I64};ParkedAddresses.Canonicalize(unknown.Fn);Check(!unknown.Phi.Dead,"Unknown source cannot become stack pointer");
Console.WriteLine("PARKED_PHI_PASS unanimous-stack-offset different-width cycle unknown");
