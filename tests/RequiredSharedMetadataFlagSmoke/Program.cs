using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

void Check(bool value,string message) { if(!value)throw new InvalidDataException(message); }
Node C(long value)=>new(){Op=Op.Const,Type=VT.I64,Imm=value};
Node N(Block block,Op op,VT type,params Node[] inputs)
{
    var node=new Node{Op=op,Type=type,In=inputs,Block=block};
    if(op==Op.Phi)block.Phis.Add(node);else block.Nodes.Add(node);
    return node;
}
void Edge(Block from,Block to){from.Succs.Add(to);to.Preds.Add(from);}
var fn=new Function{Regs=RegisterModel.Arm64};
var first=new Block{Id=0};var second=new Block{Id=1};var jump=new Block{Id=2};
var cold=new Block{Id=3};var warm=new Block{Id=4};
Edge(first,warm);Edge(first,cold);Edge(second,warm);Edge(second,jump);Edge(jump,cold);
N(jump,Op.Jump,VT.None);
Node Guard(Block block,long address)
{
    var load=N(block,Op.Load,VT.I8,C(address));
    var extended=N(block,Op.ZExt,VT.I32,load);
    var test=N(block,Op.CmpNe,VT.I1,extended,C(0));
    N(block,Op.Branch,VT.None,test);return load;
}
var firstRead=Guard(first,0x5541493);var secondRead=Guard(second,0x5541493);
var carried=N(cold,Op.Phi,VT.I64,C(41),C(42));
N(cold,Op.Jump,VT.None);
var matcher=typeof(MetadataFlagRegionProof).GetMethod("SharedEntryGuards",BindingFlags.NonPublic|BindingFlags.Static)!;
Node[] Match()
{
    object?[] args=[fn,cold,warm,0x5541493UL,null];
    return (bool)matcher.Invoke(null,args)!?(Node[])args[4]!:[];
}
Check(Match().Length==2,"Both original shared-cold edges must test the same byte");
Check(carried.In[0].Imm==41&&carried.In[1].Imm==42,"Distinct gameplay phi inputs remain in original predecessor order");
secondRead.In[0]=C(0x5541494);Check(Match().Length==0,"An entry testing another private flag must reject");secondRead.In[0]=C(0x5541493);
var term=jump.Terminator!;jump.Nodes.Remove(term);
var effect=N(jump,Op.Store,VT.None,C(123),C(7));jump.Nodes.Add(term);
Check(Match().Length==0,"A game write cannot be treated as an empty incoming trampoline");jump.Nodes.Remove(effect);
int scope=second.Scope;second.Scope=scope+1;Check(Match().Length==0,"An exception-scope transition must reject");second.Scope=scope;
var unexpected=new Block{Id=5};Edge(unexpected,jump);Check(Match().Length==0,"An unguarded additional predecessor must reject");jump.Preds.Remove(unexpected);unexpected.Succs.Remove(jump);
second.Succs.Reverse();Check(Match().Length==0,"The set and unset edges cannot be swapped");second.Succs.Reverse();
var differentWarm=new Block{Id=6};second.Succs[0]=differentWarm;Check(Match().Length==0,"A different warm continuation must reject");second.Succs[0]=warm;
carried.In=[C(41)];Check(Match().Length==0,"Missing cold phi predecessor mapping must reject");carried.In=[C(41),C(42)];
jump.Preds[0]=jump;Check(Match().Length==0,"An incoming jump cycle must reject");jump.Preds[0]=second;
var unguarded=new Block{Id=7};Edge(unguarded,cold);carried.In=[C(41),C(42),C(43)];
Check(Match().Length==0,"Every cold predecessor must have a proven flag guard");cold.Preds.Remove(unguarded);unguarded.Succs.Remove(cold);carried.In=[C(41),C(42)];
Check(Match().Contains(firstRead)&&Match().Contains(secondRead),"Restored original guards must return both exact native read sites");
var secondTerm=second.Terminator!;var originalCondition=secondTerm.In[0];
secondTerm.In[0]=C(1);
Check(Match().Length==1&&Match().Contains(firstRead),"Literal selected warm edge makes the other structural cold edge impossible");
secondTerm.In[0]=C(0);Check(Match().Length==0,"Literal selected cold edge still requires a real metadata flag guard");
secondTerm.In[0]=originalCondition;
Console.WriteLine("SHARED_METADATA_FLAG_PASS all-entry-guards byte-address polarity warm-join phi-order trampoline scope effects cycle no-mutation");
