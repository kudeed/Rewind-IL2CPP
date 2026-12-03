using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

void Check(bool condition,string message){if(!condition)throw new InvalidDataException(message);}
var guard=new Block{Id=0};var cold=new Block{Id=1};var warm=new Block{Id=2};
guard.Succs.AddRange([warm,cold]);cold.Preds.Add(guard);
Node C(long n)=>new(){Op=Op.Const,Type=VT.I64,Imm=n};
Node N(Block b,Op op,VT type,params Node[] input){var n=new Node{Op=op,Type=type,In=input,Block=b};b.Nodes.Add(n);return n;}
var receiver=new Node{Op=Op.Param,Type=VT.I64};
var address=N(guard,Op.Add,VT.I64,receiver,C(0x2c8));
var bits=N(guard,Op.Load,VT.I32,C(0x123000));
var store=N(guard,Op.Store,VT.None,address,bits);
var next=N(guard,Op.Add,VT.I64,receiver,C(0x2cc));
var nextBits=new Node{Op=Op.Const,Type=VT.I32,Imm=unchecked((int)0x7fc12345)};
var otherStore=N(guard,Op.Store,VT.None,next,nextBits);
N(guard,Op.Branch,VT.None,C(1));
var call=N(cold,Op.Call,VT.None);call.Aux=new CallInfo{Target=0x23419c0};
var readdress=N(cold,Op.Add,VT.I64,receiver,C(0x2c8));
var reload=N(cold,Op.Load,VT.I32,readdress);
bool Proof()=>MetadataGuardStoredReload.TryProve(bits,reload,guard,cold,call);
Check(Proof(),"Exact dominating original store plus metadata-only cold reload and adjacent store must prove");
Check(ReferenceEquals(store.In[1],bits)&&nextBits.Imm==unchecked((int)0x7fc12345),"Proof must not reinterpret or replace scalar bit patterns");
otherStore.In[0]=address;Check(!Proof(),"Overlapping store must reject");otherStore.In[0]=next;
otherStore.In[0]=C(0x999999);Check(!Proof(),"Unknown alias store must reject");otherStore.In[0]=next;
var unknown=new Node{Op=Op.Call,Type=VT.None,Block=cold,Aux=new CallInfo{Target=123}};cold.Nodes.Insert(1,unknown);
Check(!Proof(),"Unknown call after metadata service must reject");cold.Nodes.Remove(unknown);
reload.Type=VT.I64;Check(!Proof(),"Mixed-width load must reject");reload.Type=VT.I32;
var oldScope=cold.Scope;cold.Scope=oldScope+1;Check(!Proof(),"EH scope crossing must reject");cold.Scope=oldScope;
cold.Preds.Add(warm);Check(!Proof(),"A bypassing predecessor must reject");cold.Preds.Remove(warm);
store.In[1]=nextBits;Check(!Proof(),"Another original stored value cannot prove the warm value");store.In[1]=bits;
guard.Nodes.Remove(store);Check(!Proof(),"Uninitialized field cannot be assumed default");guard.Nodes.Insert(2,store);
Check(Proof(),"Restored exact original store must prove without mutating the graph");
Console.WriteLine("METADATA_STORED_RELOAD_PASS exact-store adjacent-fields bits-preserved overlap unknown-alias unknown-call width scope predecessor no-default");
