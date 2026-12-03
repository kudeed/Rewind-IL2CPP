using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
Node N(Block block, Op op, VT type, params Node[] inputs)
{
    var n = new Node { Op = op, Type = type, In = inputs, Block = block };
    if (op == Op.Phi) block.Phis.Add(n); else block.Nodes.Add(n);
    return n;
}
void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
Node BeforeTerm(Block block, Op op, VT type, params Node[] inputs)
{
    Node term = block.Terminator!;
    Node n = N(block, op, type, inputs);
    block.Nodes.Remove(n); block.Nodes.Insert(block.Nodes.IndexOf(term), n);
    return n;
}

// Original 29715: a successful load before one incoming edge and a later
// successful load on the other edge merge before a metadata-only diamond.
// The first extension is in the successor of its load's block.
var entry = new Block { Id = 0 }; var left = new Block { Id = 1 };
var right = new Block { Id = 2 }; var head = new Block { Id = 3 };
var cold = new Block { Id = 4 }; var hot = new Block { Id = 5 };
Edge(entry, left); Edge(entry, right); Edge(left, head); Edge(right, head);
Edge(head, hot); Edge(head, cold); Edge(cold, hot);
var location = N(entry, Op.Param, VT.I64);
var klass = N(entry, Op.Param, VT.I64);
var first = N(entry, Op.Load, VT.I16, location);
N(entry, Op.Branch, VT.None, C(1));
var firstExtended = N(left, Op.ZExt, VT.I64, first); N(left, Op.Jump, VT.None);
var second = N(right, Op.Load, VT.I16, location);
var secondExtended = N(right, Op.ZExt, VT.I64, second); N(right, Op.Jump, VT.None);
var selected = N(head, Op.Phi, VT.I64, firstExtended, secondExtended);
var flagsAddress = N(head, Op.Add, VT.I64, klass, C(0x135));
var flags = N(head, Op.Load, VT.I16, flagsAddress);
var flagExtended = N(head, Op.ZExt, VT.I32, flags);
var mask = N(head, Op.And, VT.I32, flagExtended, C(1));
var condition = N(head, Op.CmpNe, VT.I1, mask, C(0)); N(head, Op.Branch, VT.None, condition);
var helper = N(cold, Op.Call, VT.None, klass); helper.Aux = new CallInfo();
var reread = N(cold, Op.Load, VT.I16, location);
var extended = N(cold, Op.ZExt, VT.I64, reread); N(cold, Op.Jump, VT.None);
var output = N(hot, Op.Phi, VT.I64, selected, extended);
var matcher = typeof(Normalizer).GetMethod("ClassInitDiamond", BindingFlags.NonPublic | BindingFlags.Static)!;
Func<Node, Node> resolve = n => n;
Func<Node, bool> service = n => ReferenceEquals(n, helper);
Func<Node, Node?> arg = n => n.In.FirstOrDefault();
bool Match() => matcher.Invoke(null, [head, 0x135, resolve, service, arg]) is Node;
Check(Match(), "Edge-correlated successful loads and exact extensions must match");
Check(output.In[0] == selected && cold.Nodes.Contains(helper), "Proof must not mutate the original CFG or values");

var write = BeforeTerm(left, Op.Store, VT.None, location, C(9));
Check(!Match(), "A stale snapshot on even one predecessor must reject"); left.Nodes.Remove(write);
write = BeforeTerm(head, Op.Store, VT.None, location, C(9));
Check(!Match(), "Writes after the merge invalidate both snapshots"); head.Nodes.Remove(write);
var unknown = BeforeTerm(right, Op.Call, VT.None, location); unknown.Aux = new CallInfo();
Check(!Match(), "An unknown call on one predecessor must remain explicit"); right.Nodes.Remove(unknown);
second.In[0] = klass; Check(!Match(), "Every original load must use the exact reloaded address"); second.In[0] = location;
second.Type = VT.I32; Check(!Match(), "Every original load must use the exact reload width"); second.Type = VT.I16;
secondExtended.Op = Op.SExt; Check(!Match(), "Different extension signs must not be merged"); secondExtended.Op = Op.ZExt;
selected.In[0] = C(9); Check(!Match(), "An arbitrary scalar phi input is not a successful read"); selected.In[0] = firstExtended;
selected.In = [firstExtended]; Check(!Match(), "Incomplete predecessor mapping must reject"); selected.In = [firstExtended, secondExtended];
int scope = left.Scope; left.Scope = scope + 1; Check(!Match(), "Exception-scope transitions must reject"); left.Scope = scope;
var unknownEntry = new Block { Id = 6 }; Edge(unknownEntry, left);
Check(!Match(), "A path that never reached its successful read must reject"); left.Preds.Remove(unknownEntry); unknownEntry.Succs.Remove(left);
Edge(left, left); Check(!Match(), "A snapshot path with a cycle must reject"); left.Preds.Remove(left); left.Succs.Remove(left);
write = BeforeTerm(cold, Op.Store, VT.None, location, C(9));
Check(!Match(), "Cold gameplay writes cannot disappear"); cold.Nodes.Remove(write);
Check(Match(), "Restoring all original edge, memory, width and scope conditions must match");
Console.WriteLine("PHI_METADATA_RELOAD_PASS exact-edge-correlation successful-loads conversion-width sign scope write call entry cycle no-mutation");
