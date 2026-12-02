using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Binary;
void Check(bool ok,string message) { if(!ok) throw new InvalidDataException(message); }
var run = typeof(ParkedAddresses).Assembly.GetType("Rewind.Analysis.Passes.NativeTryPrefix", true)!.GetMethod("Run", BindingFlags.Static|BindingFlags.NonPublic)!;
int Run(Function fn,List<CallSite> sites)=>(int)run.Invoke(null,[fn,sites])!;
static (Function Fn,Block Gate,Block Body,Node Call,Node Park,List<CallSite> Sites) TryPrefix23()
{
 var fn=new Function{Regs=RegisterModel.Arm64,Address=0x1000,End=0x1100};
 var sp=fn.NewNode(Op.Param,VT.I64,null);fn.Params[fn.Regs.StackPointer]=sp;
 var gate=new Block{Scope=-1};var handler=new Block{Scope=1};var body=new Block{Scope=0};
 fn.TryRegions.Add(new TryRegionInfo{Index=0,Outer=-1});
 gate.Succs=[handler,body];handler.Preds=[gate];body.Preds=[gate];fn.Blocks=[gate,body,handler];
 var raised=fn.NewNode(Op.Idiom,VT.I1,gate);raised.Imm=(long)IdiomKind.TryEntry;raised.Aux=0;
 gate.Nodes=[raised,fn.NewNode(Op.Branch,VT.None,gate,raised)];
 Node Const(long k){var n=fn.NewNode(Op.Const,VT.I64,null);n.Imm=k;return n;}
 Node At(int off)=>fn.NewNode(Op.Add,VT.I64,body,sp,Const(off));
 var call=fn.NewNode(Op.Call,VT.None,body);call.Aux=new CallInfo{Target=0x2000};call.Addr=0x1000;
 var proj=fn.NewNode(Op.Proj,VT.I64,body,call);proj.Imm=0;
 var local=At(-32);var slot=At(-48);
 var init=fn.NewNode(Op.Store,VT.None,body,local,proj);init.Addr=0x1004;
 var park=fn.NewNode(Op.Store,VT.None,body,slot,local);park.Addr=0x1008;
 var protectedCall=fn.NewNode(Op.Call,VT.None,body);protectedCall.Aux=new CallInfo{Target=0x3000};protectedCall.Addr=0x100c;
 var multiply=fn.NewNode(Op.Mul,VT.I64,body,Const(123),Const(0x55555556));
 var shift=fn.NewNode(Op.ShrU,VT.I64,body,multiply,Const(32));
 body.Nodes=[multiply,shift,call,proj,local,init,slot,park,protectedCall,fn.NewNode(Op.Return,VT.None,body)];
 handler.Nodes=[fn.NewNode(Op.Return,VT.None,handler)];
 return(fn,gate,body,call,park,[new CallSite(0x1000,0x100c,0,0),new CallSite(0x100c,0x1010,0x1080,1,1)]);
}

var good=TryPrefix23();
Check(Run(good.Fn,good.Sites)==8,"Signed division strength reduction must not prevent proven unprotected prefix movement");
Check(good.Park.Block==good.Gate && good.Body.Nodes[0].Addr==0x100c,"Parking store before gate, protected call inside");
var handler=good.Gate.Succs[0];
var read=good.Fn.NewNode(Op.Load,VT.I64,handler,good.Park.In[0]);
handler.Nodes.Insert(0,read);
var use=good.Fn.NewNode(Op.Call,VT.None,handler,read);use.Aux=new CallInfo();
handler.Nodes.Insert(1,use);
Check(ParkedAddresses.Run(good.Fn),"Handler parking reload must recover after exact gate correction");
Check(use.In[0].Op==Op.Add && use.In[0].In[1].Imm==-32,"Recovered receiver is original stack object address");
foreach(Op operation in new[]{Op.DivS,Op.DivU,Op.RemS,Op.RemU,Op.Idiom})
{
 var bad=TryPrefix23();bad.Body.Nodes[0].Op=operation;
 Check(Run(bad.Fn,bad.Sites)==0,"Potentially throwing or unknown prefix must remain inside: "+operation);
}
var missing=TryPrefix23();missing.Sites.RemoveAt(0);
Check(Run(missing.Fn,missing.Sites)==0,"Absent LSDA coverage is not no-throw evidence");
var protectedPrefix=TryPrefix23();protectedPrefix.Sites[0]=new CallSite(0x1000,0x100c,0x1080,1,1);
Check(Run(protectedPrefix.Fn,protectedPrefix.Sites)==0,"Protected constructor cannot be moved");
Console.WriteLine("NATIVE_TRY_PREFIX_PASS multiply parked-receiver exact-LSDA no-throw-boundary");

// Nested gates must move the same proven prefix from inner to outer without
// changing node order or moving the protected call out of its original scope.
var nested = TryPrefix23();
nested.Fn.TryRegions[0].Outer = 2;
nested.Gate.Scope = 2;
nested.Fn.TryRegions.Add(new TryRegionInfo { Index = 1, Outer = -1 });
var outerGate = new Block { Scope = -1 };
var outerHandler = new Block { Scope = 3 };
var outerRaised = nested.Fn.NewNode(Op.Idiom, VT.I1, outerGate);
outerRaised.Imm = (long)IdiomKind.TryEntry; outerRaised.Aux = 1;
outerGate.Nodes = [outerRaised, nested.Fn.NewNode(Op.Branch, VT.None, outerGate, outerRaised)];
outerGate.Succs = [outerHandler, nested.Gate];
outerHandler.Preds = [outerGate]; nested.Gate.Preds = [outerGate];
outerHandler.Nodes = [nested.Fn.NewNode(Op.Return, VT.None, outerHandler)];
nested.Fn.Blocks.Insert(0, outerGate); nested.Fn.Blocks.Add(outerHandler);
Check(Run(nested.Fn, nested.Sites) == 16, "Unprotected prefix must cross both enclosing gates");
Check(nested.Call.Block == outerGate && nested.Park.Block == outerGate,
    "Call and parking store must remain together outside both gates");
Check(outerGate.Nodes.IndexOf(nested.Call) < outerGate.Nodes.IndexOf(nested.Park) &&
    outerGate.Nodes.IndexOf(nested.Park) < outerGate.Nodes.IndexOf(outerRaised),
    "Original call/store order must precede the exceptional fork");
Check(nested.Body.Nodes[0].Addr == 0x100c, "Protected call remains in the inner body");
var ambiguous = TryPrefix23();
ambiguous.Sites.Add(new CallSite(0x1000, 0x100c, 0, 0));
Check(Run(ambiguous.Fn, ambiguous.Sites) == 0, "Overlapping LSDA entries cannot prove an unprotected prefix");
var cycle = TryPrefix23(); cycle.Fn.TryRegions[0].Outer = 0;
try { Run(cycle.Fn, cycle.Sites); throw new Exception("Cyclic scopes were accepted"); }
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException) { }
var noGateCycle = TryPrefix23(); noGateCycle.Fn.TryRegions[0].Outer = 1;
noGateCycle.Gate.Nodes.Clear();
try { Run(noGateCycle.Fn, noGateCycle.Sites); throw new Exception("Ungated cyclic scopes were accepted"); }
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException) { }
var badGate = TryPrefix23(); badGate.Gate.Nodes[0].Aux = 3;
try { Run(badGate.Fn, badGate.Sites); throw new Exception("Invalid gate index was accepted"); }
catch (TargetInvocationException error) when (error.InnerException is InvalidDataException) { }
Console.WriteLine("NESTED_TRY_PREFIX_PASS ordering protected-call overlap cycle-rejection");

var entryCopies = typeof(A64Lifter).GetMethod("EntryRegisterCopies", BindingFlags.Static | BindingFlags.NonPublic)!;
var entry = new Block { Start = 0x1000 };
var raw = new A64Block { Start = entry.Start };
raw.Instructions.Add(A64Decoder.Decode(0xaa0003f3, 0x1000)); // mov x19, x0
raw.Instructions.Add(A64Decoder.Decode(0xaa0103f4, 0x1004)); // mov x20, x1
raw.Instructions.Add(A64Decoder.Decode(0x94000400, 0x1008)); // bl
var bodySet = new HashSet<Block> { entry };
var rawOf = new Dictionary<Block, A64Block> { [entry] = raw };
List<A64Instruction> Copies() => (List<A64Instruction>)entryCopies.Invoke(null, [entry, bodySet, rawOf])!;
Check(Copies().Count == 2, "Capture incoming volatile values before the first protected call");
entry.Preds.Add(entry);
Check(Copies().Count == 0, "A backedge forbids capturing entry copies just once");
entry.Preds.Clear();
raw.Instructions[0] = A64Decoder.Decode(0xaa1503f3, 0x1000); // mov x19, x21
Check(Copies().Count == 0, "Saved-register sources are outside the entry capture proof");
raw.Instructions[0] = A64Decoder.Decode(0xb9400013, 0x1000); // ldr w19, [x0]
Check(Copies().Count == 0, "Memory reads cannot move before the exceptional fork");
Console.WriteLine("ENTRY_REGISTER_COPIES_PASS volatile-source backedge saved-source memory-rejection");
