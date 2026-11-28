using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
void Check(bool value,string text){if(!value)throw new InvalidDataException(text);}
Node C(long x,VT type=VT.I64)=>new(){Op=Op.Const,Type=type,Imm=x};
Node N(Block b,Op op,VT t,params Node[] inputs){var n=new Node{Block=b,Op=op,Type=t,In=inputs};if(op==Op.Phi)b.Phis.Add(n);else b.Nodes.Add(n);return n;}
void Edge(Block a,Block b){a.Succs.Add(b);b.Preds.Add(a);}
void Cut(Block a,Block b){a.Succs.Remove(b);b.Preds.Remove(a);}
var first=new Block{Id=0};var firstCold=new Block{Id=1};var firstJoin=new Block{Id=2};
var later=new Block{Id=3};var laterCold=new Block{Id=4};var laterJoin=new Block{Id=5};var back=new Block{Id=6};
var fn=new Function{Blocks=[first,firstCold,firstJoin,later,laterCold,laterJoin,back]};
Edge(first,firstJoin);Edge(first,firstCold);Edge(firstCold,firstJoin);Edge(firstJoin,later);
Edge(later,laterJoin);Edge(later,laterCold);Edge(laterCold,laterJoin);Edge(laterJoin,back);Edge(back,later);
Node Class(Block b,Node slot)=>N(b,Op.Load,VT.I64,N(b,Op.Add,VT.I64,slot,C(32)));
var slot1=new Node{Op=Op.SlotValue,Type=VT.I64,Imm=0x534fbd0};
var slot2=new Node{Op=Op.SlotValue,Type=VT.I64,Imm=0x534fbd0};
var klass1=Class(first,slot1);var klass2=Class(later,slot2);
(Node Condition,Node Branch,Node FlagOffset) Guard(Block b,Node klass){
 var offset=C(0x135);var bits=N(b,Op.Load,VT.I16,N(b,Op.Add,VT.I64,klass,offset));
 var condition=N(b,Op.CmpNe,VT.I1,N(b,Op.And,VT.I32,N(b,Op.ZExt,VT.I32,bits),C(1,VT.I32)),C(0,VT.I32));
 return(condition,N(b,Op.Branch,VT.None,condition),offset);
}
var g1=Guard(first,klass1);var g2=Guard(later,klass2);
var slow1=N(firstCold,Op.Call,VT.None,klass1);slow1.Aux=new CallInfo{Target=0x237a7b4};N(firstCold,Op.Jump,VT.None);
var slow2=N(laterCold,Op.Call,VT.None,klass2);slow2.Aux=new CallInfo{Target=0x237a7b4};N(laterCold,Op.Jump,VT.None);
var source=new Node{Op=Op.Param,Type=VT.I64,Imm=0};var other=new Node{Op=Op.Param,Type=VT.I64,Imm=2};
var snapshot=N(firstJoin,Op.Load,VT.I16,source);var observedStore=N(firstJoin,Op.Store,VT.None,N(firstJoin,Op.Add,VT.I64,other,C(96)),N(firstJoin,Op.ZExt,VT.I32,snapshot));N(firstJoin,Op.Jump,VT.None);
var reload=N(laterCold,Op.Load,VT.I16,source);laterCold.Nodes.Remove(reload);laterCold.Nodes.Insert(1,reload);
var output=N(laterJoin,Op.Phi,VT.I16,snapshot,reload);N(laterJoin,Op.Jump,VT.None);N(back,Op.Jump,VT.None);
Func<Node,Node> resolve=n=>n;
Func<Node,bool> branches=n=>ReferenceEquals(n,g1.Branch)||ReferenceEquals(n,g2.Branch);
Func<Node,bool> services=n=>ReferenceEquals(n,slow1)||ReferenceEquals(n,slow2);
Func<Node,Node?> argument=n=>n.In.FirstOrDefault();
Func<Node,(ulong Slot,int Field)?> identity=n=>n is{Op:Op.Load,Type:VT.I64,In.Length:1}&&n.In[0] is{Op:Op.Add,In.Length:2}a&&a.In[0] is{Op:Op.SlotValue}slot&&a.In[1].IsConstValue(32)?(slot.UImm,32):null;
var match=typeof(Normalizer).GetMethod("DominatingClassInitCompletions",BindingFlags.Static|BindingFlags.NonPublic)!;
Dictionary<Block,Node> Match()=>(Dictionary<Block,Node>)match.Invoke(null,[fn,0x135,resolve,branches,services,argument,identity])!;
var plain=typeof(Normalizer).GetMethod("ClassInitDiamondProofWithFrame",BindingFlags.Static|BindingFlags.NonPublic)!;
object?[] plainArgs=[later,0x135,resolve,services,argument,true,null,null,0];
Check(plain.Invoke(null,plainArgs)==null,"Unknown byref store really prevents snapshot/reload equality; new proof must not silently equate them");
var original=fn.Blocks.SelectMany(b=>b.Nodes.Concat(b.Phis)).Select(n=>(n,n.In.ToArray(),n.Op,n.Aux)).ToArray();
Check(Match().TryGetValue(later,out Node? condition)&&ReferenceEquals(condition,g2.Condition),"Prior successful same-descriptor join dominates later guard across an ordinary loop");
Check(!Match().ContainsKey(first),"The first guard cannot certify its own original initialization");
Check(original.All(x=>x.n.In.SequenceEqual(x.Item2)&&x.n.Op==x.Item3&&ReferenceEquals(x.n.Aux,x.Item4))&&firstCold.Nodes.Contains(slow1)&&laterCold.Nodes.Contains(slow2)&&firstJoin.Nodes.Contains(observedStore)&&output.In[0]==snapshot&&output.In[1]==reload,"Read-only completion proof must preserve calls, user store, distinct phi values and every original input");
slot2.Imm+=8;Check(!Match().ContainsKey(later),"A different metadata slot cannot reuse another class initialization fact");slot2.Imm-=8;
g1.FlagOffset.Imm=0x134;Check(!Match().ContainsKey(later),"Wrong original class flag field cannot seed completion");g1.FlagOffset.Imm=0x135;
services=n=>ReferenceEquals(n,slow2);Check(!Match().ContainsKey(later),"Unidentified prior slow service cannot seed completion");services=n=>ReferenceEquals(n,slow1)||ReferenceEquals(n,slow2);
branches=n=>ReferenceEquals(n,g2.Branch);Check(!Match().ContainsKey(later),"Uncertified original prior branch cannot seed completion");branches=n=>ReferenceEquals(n,g1.Branch)||ReferenceEquals(n,g2.Branch);
identity=_=>null;Check(Match().Count==0,"Unknown descriptor identity must remain unresolved");identity=n=>n is{Op:Op.Load,Type:VT.I64,In.Length:1}&&n.In[0] is{Op:Op.Add,In.Length:2}a&&a.In[0] is{Op:Op.SlotValue}slot&&a.In[1].IsConstValue(32)?(slot.UImm,32):null;
((CallInfo)slow1.Aux!).NoReturn=true;Check(!Match().ContainsKey(later),"A nonreturning metadata service cannot certify a successful join");((CallInfo)slow1.Aux!).NoReturn=false;
slow1.In[0]=klass2;Check(!Match().ContainsKey(later),"Prior service must initialize the exact guarded class");slow1.In[0]=klass1;
var extra=N(firstCold,Op.Store,VT.None,other,C(0,VT.I32));Check(!Match().ContainsKey(later),"Extra original game write in seed cold body is outside narrow metadata diamond");firstCold.Nodes.Remove(extra);
var bypass=new Block{Id=7};fn.Blocks.Insert(0,bypass);Edge(bypass,first);Edge(bypass,later);N(bypass,Op.Branch,VT.None,C(1,VT.I1));Check(!Match().ContainsKey(later),"A reachable path bypassing prior completion must reject");Cut(bypass,first);Cut(bypass,later);fn.Blocks.Remove(bypass);
later.Scope=0;Check(Match().Count==0,"Exceptional/protected entries are outside this original-normal-CFG fact");later.Scope=-1;
fn.TryRegions.Add(new TryRegionInfo{Index=0,Outer=-1});Check(Match().Count==0,"Original EH regions cannot be silently modeled as normal CFG edges");fn.TryRegions.Clear();
// Metadata identity, native branch polarity, and path structure remain exact.
g2.Condition.Op=Op.CmpEq;(later.Succs[0],later.Succs[1])=(later.Succs[1],later.Succs[0]);Check(Match().ContainsKey(later),"Inverted original branch must still identify the same completed hot edge");(later.Succs[0],later.Succs[1])=(later.Succs[1],later.Succs[0]);g2.Condition.Op=Op.CmpNe;
fn.Blocks.Remove(later);fn.Blocks.Insert(0,later);Check(!Match().ContainsKey(later),"A loop with no prior completed initialization on its entry cannot borrow a later seed");fn.Blocks.Remove(later);fn.Blocks.Insert(3,later);
Check(Match().ContainsKey(later),"All restored exact original facts must prove without changing user data");
Console.WriteLine("CLASS_INIT_DOMINANCE_PASS stable-descriptor original-branch-service dominated-successful-join loop no-alias-assumption all-data-effects-preserved bypass-unknown-EH-uninitialized-rejected");
