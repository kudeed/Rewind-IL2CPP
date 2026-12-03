using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
Node C(long value, VT type = VT.I64) => new() { Op = Op.Const, Type = type, Imm = value };
Node N(Block block, Op op, VT type, params Node[] inputs)
{
    var node = new Node { Op = op, Type = type, In = inputs, Block = block };
    if (op == Op.Phi) block.Phis.Add(node); else block.Nodes.Add(node);
    return node;
}
void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
Node BeforeTerm(Block block, Op op, VT type, params Node[] inputs)
{
    var term = block.Terminator!; var node = N(block, op, type, inputs);
    block.Nodes.Remove(node); block.Nodes.Insert(block.Nodes.IndexOf(term), node); return node;
}
var entry = new Block { Id = 0 }; var head = new Block { Id = 1 };
var cold = new Block { Id = 2 }; var hot = new Block { Id = 3 };
var loop = new Block { Id = 4 };
Edge(entry, head); Edge(loop, head); Edge(head, hot); Edge(head, cold); Edge(cold, hot);
var stack = new Node { Op = Op.Param, Type = VT.I64, Imm = 31 };
var other = new Node { Op = Op.Param, Type = VT.I64, Imm = 0 };
var klass = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x5340000 };
N(entry, Op.Jump, VT.None); N(loop, Op.Jump, VT.None);
// Actual 29691: the loop phi is spilled on every guard execution, then the
// same scalar is reloaded on the cold metadata-only edge.
var increment = new Node { Op = Op.Add, Type = VT.I32, In = [C(17, VT.I32), C(1, VT.I32)] };
var snapshot = N(head, Op.Phi, VT.I32, C(0, VT.I32), increment);
var spill = N(head, Op.Add, VT.I64, stack, C(-64));
var store = N(head, Op.Store, VT.None, spill, snapshot);
var address = N(head, Op.Add, VT.I64, klass, C(0x135));
var flags = N(head, Op.Load, VT.I16, address);
var extension = N(head, Op.ZExt, VT.I32, flags);
var mask = N(head, Op.And, VT.I32, extension, C(1));
var condition = N(head, Op.CmpNe, VT.I1, mask, C(0)); N(head, Op.Branch, VT.None, condition);
var helper = N(cold, Op.Call, VT.None, klass); helper.Aux = new CallInfo();
var reloadAddress = N(cold, Op.Add, VT.I64, stack, C(-64));
var reload = N(cold, Op.Load, VT.I32, reloadAddress); N(cold, Op.Jump, VT.None);
var output = N(hot, Op.Phi, VT.I32, snapshot, reload);
var matcher = typeof(Normalizer).GetMethod("ClassInitDiamondProofWithFrame", BindingFlags.Static | BindingFlags.NonPublic)!;
Func<Node, Node> resolve = n => n;
Func<Node, bool> service = n => ReferenceEquals(n, helper);
Func<Node, Node?> arg = n => n.In.FirstOrDefault();
bool Match() => matcher.Invoke(null, [head, 0x135, resolve, service, arg, true, null, stack, 416]) is Node;
Check(Match(), "The exact reaching loop-phi spill must equal its cold reload");
Check(head.Nodes.Contains(store) && cold.Nodes.Contains(reload) && ReferenceEquals(output.In[0], snapshot), "Proof must not edit original effects or CFG");
store.In[1] = C(0, VT.I32); Check(!Match(), "A different reaching value must reject"); store.In[1] = snapshot;
reloadAddress.In[1] = C(-60); Check(!Match(), "A different stack slot must reject"); reloadAddress.In[1] = C(-64);
store.In[1] = C(0, VT.I16); Check(!Match(), "A partial reaching store must reject"); store.In[1] = snapshot;
var conflict = BeforeTerm(head, Op.Store, VT.None, spill, C(9, VT.I32));
Check(!Match(), "A later overlapping store must reject"); head.Nodes.Remove(conflict);
var shifted = BeforeTerm(head, Op.Add, VT.I64, stack, C(-62));
conflict = BeforeTerm(head, Op.Store, VT.None, shifted, C(9, VT.I16));
Check(!Match(), "A later partial overlap must reject"); head.Nodes.Remove(conflict); head.Nodes.Remove(shifted);
conflict = BeforeTerm(head, Op.Store, VT.None, other, C(9, VT.I32));
Check(!Match(), "An unknown aliasing address must reject"); head.Nodes.Remove(conflict);
var call = BeforeTerm(head, Op.Call, VT.None, spill); call.Aux = new CallInfo();
Check(!Match(), "An unknown intervening call must reject"); head.Nodes.Remove(call);
var disjointAddress = BeforeTerm(head, Op.Add, VT.I64, stack, C(-56));
conflict = BeforeTerm(head, Op.Store, VT.None, disjointAddress, C(9, VT.I32));
Check(Match(), "A proven nonoverlapping local write preserves the exact scalar spill"); head.Nodes.Remove(conflict); head.Nodes.Remove(disjointAddress);
store.In[0] = other; Check(!Match(), "A general parameter is not this function's stack pointer"); store.In[0] = spill;
int scope = head.Scope; head.Scope = scope + 1; Check(!Match(), "Exception-scope transitions must reject"); head.Scope = scope;
head.Nodes.Remove(store); Check(!Match(), "An uninitialized path with a cycle cannot supply a spill"); head.Nodes.Insert(head.Nodes.IndexOf(spill) + 1, store);
conflict = BeforeTerm(cold, Op.Store, VT.None, disjointAddress, C(9, VT.I32));
Check(!Match(), "Even a disjoint cold game write must remain explicit"); cold.Nodes.Remove(conflict);
Check(Match(), "Restored exact spill proof must accept");

// Actual 29252: metadata static-fields pointer loaded before local stores,
// then reloaded after the original metadata helper. Native frame writes
// cannot alias a fixed field of the original metadata descriptor.
var metadataAddress = N(head, Op.Add, VT.I64, klass, C(0xb8));
var original = N(head, Op.Load, VT.I64, metadataAddress);
head.Nodes.Remove(metadataAddress); head.Nodes.Remove(original);
head.Nodes.Insert(0, metadataAddress); head.Nodes.Insert(1, original);
reload.Type = VT.I64; reload.In[0] = metadataAddress;
output.Type = VT.I64; output.In[0] = original;
Check(Match(), "Exact metadata descriptor reload is unchanged by native frame stores");
spill.In[1] = C(64); Check(!Match(), "A positive stack offset is not an allocated native local"); spill.In[1] = C(-64);
spill.In[1] = C(0x7ffffff0); Check(!Match(), "A distant SP-derived address is not a native frame local"); spill.In[1] = C(-64);
spill.In[1] = C(-0x7ffffff0); Check(!Match(), "A distant negative SP offset exceeds the proved frame"); spill.In[1] = C(-64);
spill.In[1] = C(-1); Check(!Match(), "A write crossing the entry SP is outside the allocated frame"); spill.In[1] = C(-64);
var frameProof = typeof(Normalizer).GetMethod("ClassInitPrologueFrameSize", BindingFlags.Static | BindingFlags.NonPublic)!;
Check((int)frameProof.Invoke(null, [0xd10683ffu])! == 416, "Decode exact original sub sp,sp,#0x1a0 allocation");
Check((int)frameProof.Invoke(null, [0xd503201fu])! == 0, "Unknown/nonallocating prologue must never invent a frame extent");

store.In[0] = metadataAddress; Check(!Match(), "An actual metadata write invalidates its previous load"); store.In[0] = spill;
store.In[0] = other; Check(!Match(), "Unknown writes cannot be declared disjoint from metadata"); store.In[0] = spill;
metadataAddress.In[1] = C(0x1234); Check(!Match(), "Arbitrary slot-pointer arithmetic is outside the descriptor proof"); metadataAddress.In[1] = C(0xb8);
metadataAddress.In[0] = other; Check(!Match(), "An arbitrary managed pointer is not an initialized metadata slot"); metadataAddress.In[0] = klass;
call = BeforeTerm(head, Op.Call, VT.None, klass); call.Aux = new CallInfo();
Check(!Match(), "Unknown calls cannot be treated as metadata-only"); head.Nodes.Remove(call);
Check(Match(), "Restored exact descriptor and frame separation accepts");
Console.WriteLine("CLASS_INIT_SPILL_PASS loop-phi reaching-store exact-width alias partial-overlap call scope entry cycle metadata-slot frame-effects-preserved");
