using Rewind.Analysis.Ir;
void Check(bool condition, string message) { if (!condition) throw new InvalidDataException(message); }
var guardFold=typeof(Rewind.Analysis.Arm64.A64Lifter).GetMethod("FoldResolvedStackGuardReads",System.Reflection.BindingFlags.Static|System.Reflection.BindingFlags.NonPublic)!;
(Function Fn,Node Load,Node Base,Node Offset) GuardFixture()
{
    var fn=new Function{Regs=RegisterModel.Arm64};var block=new Block{Id=0};fn.Blocks=[block];
    var pointer=fn.NewNode(Op.Param,VT.I64,null);pointer.Imm=33;
    var offset=fn.NewNode(Op.Const,VT.I64,null);offset.Imm=40;
    var address=fn.NewNode(Op.Add,VT.I64,block,pointer,offset);var load=fn.NewNode(Op.Load,VT.I64,block,address);
    block.Nodes=[address,load,fn.NewNode(Op.Return,VT.None,block,load)];return(fn,load,pointer,offset);
}
var guard=GuardFixture();Check((int)guardFold.Invoke(null,[guard.Fn])! ==1 && guard.Load.Op==Op.Const && guard.Load.Imm==0x5354414B47554152,"Resolved bionic TLS guard not folded");
var guardNegatives=new Action<(Function Fn,Node Load,Node Base,Node Offset)>[]{
    x=>x.Base.Imm=32,x=>x.Base.Op=Op.Undef,x=>x.Offset.Imm=39,x=>x.Offset.Imm=48,
    x=>x.Load.Type=VT.I32,x=>x.Load.Op=Op.Store,x=>x.Load.Dead=true,
    x=>x.Load.In[0].Op=Op.Sub,x=>x.Offset.Op=Op.Param,
};
foreach(var mutate in guardNegatives){var fixture=GuardFixture();mutate(fixture);var original=fixture.Load.Op;Check((int)guardFold.Invoke(null,[fixture.Fn])! ==0 && fixture.Load.Op==original,"Unsafe TLS load folded");}
Console.WriteLine("RESOLVED_STACK_GUARD_SMOKE_PASS positive1 negative9 exact-existing-guard-contract");
