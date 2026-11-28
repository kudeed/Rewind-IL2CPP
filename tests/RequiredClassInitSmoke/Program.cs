using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
var matcher = typeof(Normalizer).GetMethod("ClassInitDiamond", BindingFlags.NonPublic | BindingFlags.Static)!;
Node C(long n) => new() { Op = Op.Const, Type = VT.I64, Imm = n };
Node N(Block b, Op op, VT type, params Node[] inputs)
{
    var n = new Node { Op = op, Type = type, In = inputs, Block = b };
    if (op == Op.Phi) b.Phis.Add(n); else b.Nodes.Add(n);
    return n;
}
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
var head = new Block { Id = 0 }; var cold = new Block { Id = 1 }; var hot = new Block { Id = 2 };
Edge(head, hot); Edge(head, cold); Edge(cold, hot);
var klass = N(head, Op.Param, VT.I64);
var address = N(head, Op.Add, VT.I64, klass, C(0x135));
var bits = N(head, Op.Load, VT.I16, address);
var ext = N(head, Op.ZExt, VT.I32, bits);
var mask = N(head, Op.And, VT.I32, ext, C(1));
var test = N(head, Op.CmpNe, VT.I1, mask, C(0));
N(head, Op.Branch, VT.None, test);
var call = N(cold, Op.Call, VT.None, klass); call.Aux = new CallInfo();
var result = N(cold, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn;
var jump = N(cold, Op.Jump, VT.None);
var phi = N(hot, Op.Phi, VT.I64, klass, result);
Func<Node, Node> resolve = n => n;
Func<Node, bool> slow = n => ReferenceEquals(n, call);
Func<Node, Node?> arg = n => n.In.FirstOrDefault();
bool Match() => matcher.Invoke(null, [head, 0x135, resolve, slow, arg]) is Node;
Check(Match(), "Original same-class metadata init accepts rgctx-derived class without guessing its type");
address.In[1] = C(0xe4); Check(!Match(), "Managed cctor flag must stay explicit"); address.In[1] = C(0x135);
mask.In[1] = C(2); Check(!Match(), "Other class bits must not fold"); mask.In[1] = C(1);
call.In[0] = C(123); Check(!Match(), "Different class call is not proof"); call.In[0] = klass;
slow = _ => false; Check(!Match(), "Unidentified helper is not metadata initialization"); slow = n => ReferenceEquals(n, call);
var effect = new Node { Op = Op.Store, Type = VT.None, In = [klass, C(0)], Block = cold };
cold.Nodes.Insert(cold.Nodes.Count - 1, effect); Check(!Match(), "Cold writes may not vanish"); cold.Nodes.Remove(effect);
var otherCall = new Node { Op = Op.Call, Type = VT.None, Aux = new CallInfo(), Block = cold };
cold.Nodes.Insert(cold.Nodes.Count - 1, otherCall); Check(!Match(), "An additional cctor or throw call must survive"); cold.Nodes.Remove(otherCall);
phi.In[1] = C(99); Check(!Match(), "Cold path distinct output must survive"); phi.In[1] = result;
((CallInfo)call.Aux!).NoReturn = true; Check(!Match(), "No-return exceptional helper must survive"); ((CallInfo)call.Aux!).NoReturn = false;
var entry = new Block { Id = 3 }; Edge(entry, cold); Check(!Match(), "Shared cold block cannot be deleted"); cold.Preds.Remove(entry);
Check(Match(), "All restored original proofs accept");
Console.WriteLine("CLASS_INIT_PASS metadata-identity cctor wrong-bit wrong-class helper effects output exception shared-cold");
