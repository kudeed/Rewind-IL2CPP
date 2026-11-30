using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

// Extends the existing RequiredClassInitDominanceSmoke contract with the
// original 29520/30044 metadata-phi and bit-zero carriage shapes. Existing
// tests remain unchanged; this fixture has no model, Lift or Recover.
int checks = 0;
void Check(bool value, string reason) { if (!value) throw new InvalidDataException(reason); checks++; }
Node C(long value, VT type = VT.I64) => new() { Op = Op.Const, Type = type, Imm = value };
Node N(Block block, Op op, VT type, params Node[] inputs)
{
    var node = new Node { Op = op, Type = type, In = inputs, Block = block };
    (op == Op.Phi ? block.Phis : block.Nodes).Add(node); return node;
}
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
void Cut(Block a, Block b) { a.Succs.Remove(b); b.Preds.Remove(a); }
var first = new Block { Id = 0 }; var firstCold = new Block { Id = 1 }; var firstJoin = new Block { Id = 2 };
var later = new Block { Id = 3 }; var laterCold = new Block { Id = 4 }; var laterJoin = new Block { Id = 5 };
var fn = new Function { Blocks = [first, firstCold, firstJoin, later, laterCold, laterJoin] };
Edge(first, firstJoin); Edge(first, firstCold); Edge(firstCold, firstJoin); Edge(firstJoin, later);
Edge(later, laterJoin); Edge(later, laterCold); Edge(laterCold, laterJoin);
Node Class(Block b, Node slot) => N(b, Op.Load, VT.I64, N(b, Op.Add, VT.I64, slot, C(32)));
var slot = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x534fbd0 };
var reloadSlot = new Node { Op = Op.SlotValue, Type = VT.I64, Imm = 0x534fbd0 };
var klass = Class(first, slot);
(Node Test, Node Branch, Node Read, Node Offset, Node Mask) Guard(Block block, Node guarded)
{
    var offset = C(0x135); var read = N(block, Op.Load, VT.I16, N(block, Op.Add, VT.I64, guarded, offset));
    var mask = N(block, Op.And, VT.I32, N(block, Op.ZExt, VT.I32, read), C(1, VT.I32));
    var test = N(block, Op.CmpNe, VT.I1, mask, C(0, VT.I32));
    return (test, N(block, Op.Branch, VT.None, test), read, offset, mask);
}
var firstGuard = Guard(first, klass);
var firstSlow = N(firstCold, Op.Call, VT.None, klass); firstSlow.Aux = new CallInfo { Target = 0x237a7b4 };
var rereadKlass = Class(firstCold, reloadSlot);
var rereadOffset = C(0x135);
var rereadFlag = N(firstCold, Op.Load, VT.I16, N(firstCold, Op.Add, VT.I64, rereadKlass, rereadOffset));
var coldExtended = N(firstCold, Op.ZExt, VT.I32, rereadFlag);
N(firstCold, Op.Jump, VT.None);
var mergedKlass = N(firstJoin, Op.Phi, VT.I64, klass, rereadKlass);
var mergedFlags = N(firstJoin, Op.Phi, VT.I32, firstGuard.Mask.In[0], coldExtended);
var source = new Node { Op = Op.Param, Type = VT.I64, Imm = 10 };
var maybeAliased = new Node { Op = Op.Param, Type = VT.I64, Imm = 11 };
var snapshot = N(firstJoin, Op.Load, VT.I16, source);
var gameStore = N(firstJoin, Op.Store, VT.None, N(firstJoin, Op.Add, VT.I64, maybeAliased, C(96)),
    N(firstJoin, Op.ZExt, VT.I32, snapshot));
N(firstJoin, Op.Jump, VT.None);
var laterGuard = Guard(later, mergedKlass);
var laterSlow = N(laterCold, Op.Call, VT.None, mergedKlass); laterSlow.Aux = new CallInfo { Target = 0x237a7b4 };
var userReload = N(laterCold, Op.Load, VT.I16, source); N(laterCold, Op.Jump, VT.None);
var userOutput = N(laterJoin, Op.Phi, VT.I16, snapshot, userReload); N(laterJoin, Op.Return, VT.None);
Func<Node, Node> resolve = n => n;
Func<Node, bool> branches = n => ReferenceEquals(n, firstGuard.Branch) || ReferenceEquals(n, laterGuard.Branch);
Func<Node, bool> services = n => ReferenceEquals(n, firstSlow) || ReferenceEquals(n, laterSlow);
Func<Node, Node?> argument = n => n.In.FirstOrDefault();
Func<Node, (ulong Slot, int Field)?> leaf = n =>
    n is { Op: Op.Load, Type: VT.I64, In.Length: 1 } && n.In[0] is { Op: Op.Add, In.Length: 2 } address &&
    address.In[0] is { Op: Op.SlotValue } metadata && address.In[1].IsConstValue(32) ? (metadata.UImm, 32) : null;
const BindingFlags hidden = BindingFlags.Static | BindingFlags.NonPublic;
var identities = typeof(Normalizer).GetMethod("StableClassInitMetadataIdentity", hidden)!;
(ulong Slot, int Field)? Identity(Node node) =>
    ((ulong Slot, int Field)?)identities.Invoke(null, [node, resolve, leaf]);
Func<Node, (ulong Slot, int Field)?> identity = Identity;
var match = typeof(Normalizer).GetMethod("DominatingClassInitCompletions", hidden)!;
bool Matched()
{
    var nodes = fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).ToArray();
    var saved = nodes.Select(n => (n.Op, n.Type, n.Dead, n.Aux, Inputs: n.In.ToArray())).ToArray();
    var found = (Dictionary<Block, Node>)match.Invoke(null, [fn, 0x135, resolve, branches, services, argument, identity])!;
    Check(nodes.Select((n, i) => n.Op == saved[i].Op && n.Type == saved[i].Type && n.Dead == saved[i].Dead &&
        ReferenceEquals(n.Aux, saved[i].Aux) && n.In.SequenceEqual(saved[i].Inputs)).All(x => x), "Proof must be read-only");
    Check(firstJoin.Nodes.Contains(gameStore) && userOutput.In[0] == snapshot && userOutput.In[1] == userReload,
        "Unknown-alias game store and unequal hot/cold output values remain original");
    return found.TryGetValue(later, out Node? condition) && ReferenceEquals(condition, laterGuard.Test);
}
Check(Identity(mergedKlass) == (0x534fbd0UL, 32), "Same exact descriptor survives pointer-width phi");
Check(Matched(), "30044: completed class through descriptor phi preserves the later hot game value");
Node directBits = laterGuard.Mask.In[0];
var lowByte = N(later, Op.Trunc, VT.I8, mergedFlags);
var carriedBits = N(later, Op.ZExt, VT.I32, lowByte);
// Keep normal statement order for these pure native conversions.
later.Nodes.Remove(lowByte); later.Nodes.Remove(carriedBits);
later.Nodes.Insert(0, lowByte); later.Nodes.Insert(1, carriedBits);
laterGuard.Mask.In[0] = carriedBits;
Check(Matched(), "29520: guarded hot bit and completed cold reload remain set through phi/trunc/zext");
reloadSlot.Imm += 8; Check(!Matched(), "Different class on one descriptor edge rejects"); reloadSlot.Imm -= 8;
(mergedFlags.In[0], mergedFlags.In[1]) = (mergedFlags.In[1], mergedFlags.In[0]);
Check(!Matched(), "Flag phi predecessor correlation is mandatory");
(mergedFlags.In[0], mergedFlags.In[1]) = (mergedFlags.In[1], mergedFlags.In[0]);
int reloadPosition = firstCold.Nodes.IndexOf(rereadFlag);
firstCold.Nodes.Remove(rereadFlag); firstCold.Nodes.Insert(0, rereadFlag);
Check(!Matched(), "Cold flag read before helper completion is stale");
firstCold.Nodes.Remove(rereadFlag); firstCold.Nodes.Insert(reloadPosition, rereadFlag);
mergedFlags.In[1] = firstGuard.Mask.In[0]; Check(!Matched(), "Stale pre-init flag cannot stand for the cold edge"); mergedFlags.In[1] = coldExtended;
mergedFlags.In[1] = C(0, VT.I32); Check(!Matched(), "Unknown/unset incoming bit rejects"); mergedFlags.In[1] = coldExtended;
rereadOffset.Imm--; Check(!Matched(), "Adjacent class byte is not the initialization flag"); rereadOffset.Imm++;
laterGuard.Mask.In[1].Imm = 2; Check(!Matched(), "Another flag bit must remain original"); laterGuard.Mask.In[1].Imm = 1;
lowByte.Type = VT.I64; Check(!Matched(), "Illegal widening truncation cannot prove bit preservation"); lowByte.Type = VT.I8;
Node[] originalInputs = mergedFlags.In; mergedFlags.In = [originalInputs[0]];
Check(!Matched(), "Flag phi must retain every predecessor"); mergedFlags.In = originalInputs;
// These descriptor negatives must corrupt the actual flag-load source.
laterGuard.Mask.In[0] = directBits;
Node[] classInputs = mergedKlass.In; mergedKlass.In = [classInputs[0], mergedKlass];
Check(Identity(mergedKlass) == null && !Matched(), "Cyclic descriptor has no unique initialization proof"); mergedKlass.In = classInputs;
mergedKlass.Type = VT.I32; Check(Identity(mergedKlass) == null && !Matched(), "Partial class pointer cannot name metadata"); mergedKlass.Type = VT.I64;
laterGuard.Mask.In[0] = carriedBits;
services = n => ReferenceEquals(n, laterSlow); Check(!Matched(), "Unknown prior helper cannot seed a completion");
services = n => ReferenceEquals(n, firstSlow) || ReferenceEquals(n, laterSlow);
branches = n => ReferenceEquals(n, laterGuard.Branch); Check(!Matched(), "Original prior flag instruction must be certified");
branches = n => ReferenceEquals(n, firstGuard.Branch) || ReferenceEquals(n, laterGuard.Branch);
var extra = N(firstCold, Op.Store, VT.None, maybeAliased, C(1)); Check(!Matched(), "Seed cold game effect is outside metadata-only proof"); firstCold.Nodes.Remove(extra);
extra = N(laterCold, Op.Store, VT.None, maybeAliased, C(1));
laterCold.Nodes.Remove(extra); laterCold.Nodes.Insert(laterCold.Nodes.Count - 1, extra);
Check(Matched(), "29660: already-set exact class bit proves cold-only spill edge unreachable without equating data");
laterCold.Nodes.Remove(extra);
var hotWork = new Block { Id = 7 };
fn.Blocks.Add(hotWork); later.Succs[0] = hotWork; hotWork.Preds.Add(later);
hotWork.Succs.Add(laterJoin); laterJoin.Preds[0] = hotWork;
var hotEffect = N(hotWork, Op.Store, VT.None, maybeAliased, C(7)); N(hotWork, Op.Jump, VT.None);
Check(Matched() && hotWork.Nodes.Contains(hotEffect), "29706: completed flag proves original hot path with real work remains selected");
later.Succs[0] = laterJoin; laterJoin.Preds[0] = later; fn.Blocks.Remove(hotWork);
var bypass = new Block { Id = 6 }; fn.Blocks.Insert(0, bypass); Edge(bypass, first); Edge(bypass, later);
N(bypass, Op.Branch, VT.None, C(1, VT.I1)); Check(!Matched(), "Entry path bypassing completion must reject");
Cut(bypass, first); Cut(bypass, later); fn.Blocks.Remove(bypass);
fn.TryRegions.Add(new TryRegionInfo { Index = 0, Outer = -1 }); Check(!Matched(), "Exceptional entries cannot borrow ordinary CFG facts"); fn.TryRegions.Clear();
laterGuard.Test.Op = Op.CmpEq; (later.Succs[0], later.Succs[1]) = (later.Succs[1], later.Succs[0]);
Check(Matched(), "Inverted original bit-zero branch keeps exact hot-edge polarity");
(later.Succs[0], later.Succs[1]) = (later.Succs[1], later.Succs[0]); laterGuard.Test.Op = Op.CmpNe;
Check(Matched(), "All restored original metadata and edge facts prove without changing game data");
laterGuard.Mask.In[0] = directBits;
Check(Matched(), "Existing direct later flag load remains supported");
Console.WriteLine($"CLASS_INIT_FLAG_FACTS_PASS {checks} same-descriptor-phi bit0-hot-cold-edges low-bit-conversions dominance original-data-preserved Lift=0 Recover=0");
