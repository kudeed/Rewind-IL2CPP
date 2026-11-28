using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
Node C(long value, VT type = VT.I64) => new() { Op = Op.Const, Type = type, Imm = value };
Node N(Block block, Op op, VT type, params Node[] inputs)
{
    var n = new Node { Op = op, Type = type, In = inputs, Block = block };
    if (op == Op.Phi) block.Phis.Add(n); else block.Nodes.Add(n); return n;
}
void Edge(Block from, Block to) { from.Succs.Add(to); to.Preds.Add(from); }
Node BeforeTerm(Block block, Op op, VT type, params Node[] inputs)
{
    var term = block.Terminator!; var n = N(block, op, type, inputs);
    block.Nodes.Remove(n); block.Nodes.Insert(block.Nodes.IndexOf(term), n); return n;
}
var entry = new Block { Id = 0 }; var loop = new Block { Id = 1 }; var head = new Block { Id = 2 };
var gate = new Block { Id = 3 }; var body = new Block { Id = 4, Scope = 0 };
var handler = new Block { Id = 5, Scope = 1 }; var reloads = new Block { Id = 6 }; var hot = new Block { Id = 7 };
var fn = new Function { Blocks = [entry, loop, head, gate, body, handler, reloads, hot], TryRegions = [new TryRegionInfo { Index = 0, Outer = -1 }] };
Edge(entry, head); Edge(loop, head); Edge(head, hot); Edge(head, gate);
Edge(gate, handler); Edge(gate, body); Edge(body, reloads); Edge(reloads, hot);
Edge(hot, loop);
var stack = new Node { Op = Op.Param, Type = VT.I64, Imm = 31 };
var klass = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x5340000 };
var unknownPointer = new Node { Op = Op.Param, Type = VT.I64, Imm = 1 };
var slot = N(entry, Op.Add, VT.I64, stack, C(-48));
var initial = C(0, VT.I32); var increment = N(loop, Op.Add, VT.I32, initial, C(1, VT.I32));
N(entry, Op.Store, VT.None, slot, initial); N(entry, Op.Jump, VT.None);
N(loop, Op.Store, VT.None, slot, increment); N(loop, Op.Jump, VT.None);
var snapshot = N(head, Op.Phi, VT.I32, initial, increment);
var flagAddress = N(head, Op.Add, VT.I64, klass, C(0x135));
var bits = N(head, Op.Load, VT.I16, flagAddress); var ext = N(head, Op.ZExt, VT.I32, bits);
var mask = N(head, Op.And, VT.I32, ext, C(1)); var test = N(head, Op.CmpNe, VT.I1, mask, C(0)); N(head, Op.Branch, VT.None, test);
var tryEntry = N(gate, Op.Idiom, VT.I1); tryEntry.Imm = (long)IdiomKind.TryEntry; tryEntry.Aux = 0;
N(gate, Op.Branch, VT.None, tryEntry);
var helper = N(body, Op.Call, VT.None, klass); helper.Aux = new CallInfo(); N(body, Op.Jump, VT.None);
var value = N(reloads, Op.Load, VT.I32, slot); N(reloads, Op.Jump, VT.None);
var output = N(hot, Op.Phi, VT.I32, snapshot, value);
var dispose = N(handler, Op.Call, VT.None, unknownPointer); dispose.Aux = new CallInfo { Target = 0x1234 };
var resume = N(handler, Op.Call, VT.None, unknownPointer); resume.Aux = new CallInfo { Target = 0x5678, NoReturn = true };
N(handler, Op.Unreachable, VT.None);
Func<Node, Node> resolve = n => n;
Func<Node, bool> service = n => ReferenceEquals(n, helper);
Func<Node, Node?> arg = n => n.In.FirstOrDefault();
var method = typeof(Normalizer).GetMethod("ClassInitTryGateProof", BindingFlags.Static | BindingFlags.NonPublic)!;
bool Match(bool outputs = true)
{
    object?[] args = [fn, head, 0x135, resolve, service, arg, stack, 416, outputs, null, null, null];
    bool result = (bool)method.Invoke(null, args)!;
    return result && ReferenceEquals(args[9], test) && ReferenceEquals(args[10], helper) && ReferenceEquals(args[11], klass);
}
var originalBlocks = fn.Blocks.ToArray(); var originalEdges = fn.Blocks.Select(b => (b, b.Preds.ToArray(), b.Succs.ToArray())).ToArray();
Check(Match(), "Original metadata-only try body with edge-correlated loop spills must prove");
Check(fn.Blocks.SequenceEqual(originalBlocks) && originalEdges.All(x => x.b.Preds.SequenceEqual(x.Item2) && x.b.Succs.SequenceEqual(x.Item3)) &&
    handler.Nodes.Contains(dispose) && handler.Nodes.Contains(resume) && body.Nodes.Contains(helper), "Proof must not alter gate, handler, Dispose, Resume, or any edge");
fn.TryRegions[0].Outer = 0; Check(!Match(), "Wrong original EH parent must reject"); fn.TryRegions[0].Outer = -1;
tryEntry.Aux = 1; Check(!Match(), "Unknown original try region must reject"); tryEntry.Aux = 0;
handler.Scope = -1; Check(!Match(), "Handler must belong to this original region"); handler.Scope = 1;
body.Scope = 2; Check(!Match(), "A different protected region must reject"); body.Scope = 0;
var effect = BeforeTerm(body, Op.Store, VT.None, slot, initial);
Check(!Match() && !Match(false), "A game write inside the protected body must never disappear"); body.Nodes.Remove(effect);
var extraCall = BeforeTerm(body, Op.Call, VT.None, klass); extraCall.Aux = new CallInfo();
Check(!Match() && !Match(false), "An extra original call is outside the metadata-only proof"); body.Nodes.Remove(extraCall);
extraCall = BeforeTerm(reloads, Op.Call, VT.None, klass); extraCall.Aux = new CallInfo();
Check(!Match(), "An outer reload block with a game call must reject"); reloads.Nodes.Remove(extraCall);
helper.In[0] = unknownPointer; Check(!Match(), "A different initialized class cannot be substituted"); helper.In[0] = klass;
service = _ => false; Check(!Match(), "Unidentified native helper must remain explicit"); service = n => ReferenceEquals(n, helper);
var bypass = new Block { Id = 8 }; Edge(bypass, body);
Check(!Match(), "A path bypassing the original EH gate must reject"); body.Preds.Remove(bypass); bypass.Succs.Remove(body);
snapshot.In[1] = initial; Check(!Match() && Match(false), "Different loop-edge data blocks folding but retains exact native helper evidence"); snapshot.In[1] = increment;
value.Type = VT.I16; Check(!Match(), "Reload width must equal the complete spilled scalar"); value.Type = VT.I32;
var collision = BeforeTerm(head, Op.Store, VT.None, slot, C(7, VT.I32));
Check(!Match(), "A changed reaching stack value must reject"); head.Nodes.Remove(collision);
collision = BeforeTerm(head, Op.Store, VT.None, unknownPointer, C(7, VT.I32));
Check(!Match(), "An unbounded aliasing write must reject"); head.Nodes.Remove(collision);
extraCall = BeforeTerm(head, Op.Call, VT.None, klass); extraCall.Aux = new CallInfo();
Check(!Match(), "An intervening unknown call invalidates the spilled snapshots"); head.Nodes.Remove(extraCall);
var extraOutput = N(hot, Op.Phi, VT.I32, initial, increment);
Check(!Match() && Match(false), "Distinct live cold output must never be erased"); hot.Phis.Remove(extraOutput);
var clobber = BeforeTerm(handler, Op.Proj, VT.I64, helper); clobber.Imm = CallResult.IntReturn2;
Check(!Match() && Match(false), "A live handler call-clobber projection is not the initialized klass"); handler.Nodes.Remove(clobber);
clobber = BeforeTerm(handler, Op.Proj, VT.F32, helper); clobber.Imm = CallResult.IntReturn;
Check(!Match(), "Even the return slot must have exact pointer-sized integer type"); handler.Nodes.Remove(clobber);
var externalProjection = new Node { Op = Op.Proj, Type = VT.I64, Imm = CallResult.IntReturn2, In = [helper] };
dispose.In = [externalProjection];
Check(!Match(), "A globally referenced projection outside block node lists must also reject"); dispose.In = [unknownPointer];
Check(Match() && output.In[0] == snapshot, "All restored original effects and exact path values must prove");
// The actual 26345/29905 invariant is a second scalar whose hot Phi returns
// through the loop without another store. Its original entry load anchors
// the value, while both hot and cold back edges preserve it.
var invariantSlot = BeforeTerm(entry, Op.Add, VT.I64, stack, C(-56));
var initialInvariant = BeforeTerm(entry, Op.Load, VT.I32, invariantSlot);
var loopInvariant = N(head, Op.Phi, VT.I32, initialInvariant, initialInvariant);
var invariantReload = BeforeTerm(reloads, Op.Load, VT.I32, invariantSlot);
var invariantOutput = N(hot, Op.Phi, VT.I32, loopInvariant, invariantReload);
loopInvariant.In[1] = invariantOutput;
Check(Match(), "Original entry load anchors a genuinely cyclic invariant Phi across both metadata guard edges");
var changeInvariant = BeforeTerm(loop, Op.Store, VT.None, invariantSlot, C(7, VT.I32));
Check(!Match(), "A changed invariant on the loop edge must reject"); loop.Nodes.Remove(changeInvariant);
changeInvariant = BeforeTerm(loop, Op.Store, VT.None, invariantSlot, C(7, VT.I16));
Check(!Match(), "A partial invariant overwrite must reject even in an anchored loop"); loop.Nodes.Remove(changeInvariant);
changeInvariant = BeforeTerm(loop, Op.Store, VT.None, unknownPointer, C(7, VT.I32));
Check(!Match(), "An unknown alias on a cyclic edge must reject"); loop.Nodes.Remove(changeInvariant);
extraCall = BeforeTerm(loop, Op.Call, VT.None, klass); extraCall.Aux = new CallInfo();
Check(!Match(), "An unknown call on a cyclic edge must reject"); loop.Nodes.Remove(extraCall);
loopInvariant.In[0] = C(3, VT.I32);
Check(!Match(), "An entry value different from the actual invariant load cannot anchor a cycle"); loopInvariant.In[0] = initialInvariant;
head.Preds.Remove(entry); entry.Succs.Remove(head); snapshot.In = [increment]; loopInvariant.In = [invariantOutput];
Check(!Match(), "A closed invariant cycle with no original entry anchor must reject");
head.Preds.Insert(0, entry); entry.Succs.Add(head); snapshot.In = [initial, increment]; loopInvariant.In = [initialInvariant, invariantOutput];
Check(Match(), "Restored anchored cyclic invariants preserve all original values and effects");
Console.WriteLine("CLASS_INIT_TRY_GATE_PASS original-EH-parent preserved-handler Dispose Resume scalar-phi edges width alias call outputs deferred-proof anchored-cycles uninitialized-cycle-rejected no-CFG-mutation");
