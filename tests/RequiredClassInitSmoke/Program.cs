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

// The first normalization sees ABI-clobber phis that TrimCallArguments and
// real dead-code cleanup later remove. Preserve evidence without folding.
var delayedProof = typeof(Normalizer).GetMethod("ClassInitDiamondProof", BindingFlags.NonPublic | BindingFlags.Static)!;
bool Preserve()
{
    object?[] arguments = [head, 0x135, resolve, slow, arg, false, null];
    bool proved = delayedProof.Invoke(null, arguments) is Node;
    return proved && ReferenceEquals(arguments[6], call);
}
var delayedOutput = N(hot, Op.Phi, VT.I64, C(11), C(22));
Check(!Match() && Preserve(), "Live unequal ABI outputs must retain the original helper evidence without folding the guard");
hot.Phis.Remove(delayedOutput);
Check(Match(), "After actual dead-output cleanup the original full output proof can succeed");
var retainedRead = new Node { Op = Op.Load, Type = VT.I64, In = [C(123)], Block = cold };
cold.Nodes.Insert(cold.Nodes.Count - 1, retainedRead);
Check(!Match() && Preserve(), "Unproven reloads may keep evidence but can never authorize folding");
cold.Nodes.Remove(retainedRead);
cold.Nodes.Insert(cold.Nodes.Count - 1, effect);
Check(!Preserve(), "A cold game write cannot qualify as the metadata-only shape"); cold.Nodes.Remove(effect);
cold.Nodes.Insert(cold.Nodes.Count - 1, otherCall);
Check(!Preserve(), "An extra game call cannot qualify as the metadata-only shape"); cold.Nodes.Remove(otherCall);
Check(Match() && Preserve(), "Restored exact single-cold helper supports delayed proof");
Console.WriteLine("DELAYED_CLASS_INIT_PASS preserve-before-trim prove-after-dead-phi no-early-fold reload writes calls");

// Original 29637: heap length is reloaded after the metadata-only helper,
// and both incoming phi values are zero-extended halfwords.
Node BeforeTerm(Block block, Op op, VT type, params Node[] inputs)
{
    Node term = block.Terminator!;
    Node n = N(block, op, type, inputs);
    block.Nodes.Remove(n); block.Nodes.Insert(block.Nodes.IndexOf(term), n);
    return n;
}
var oldLength = BeforeTerm(head, Op.Load, VT.I16, klass);
var oldExtended = BeforeTerm(head, Op.ZExt, VT.I64, oldLength);
var newLength = BeforeTerm(cold, Op.Load, VT.I16, klass);
var newExtended = BeforeTerm(cold, Op.ZExt, VT.I64, newLength);
phi.In = [oldExtended, newExtended];
Check(Match(), "Same-width length reload plus extension across only metadata initialization");
var write = BeforeTerm(head, Op.Store, VT.None, klass, C(7));
Check(!Match(), "Intervening write makes the earlier value stale"); head.Nodes.Remove(write);
var unknown = BeforeTerm(head, Op.Call, VT.None, klass); unknown.Aux = new CallInfo();
Check(!Match(), "Unknown intervening call may mutate length"); head.Nodes.Remove(unknown);
newLength.Type = VT.I32; Check(!Match(), "Different reload widths cannot be equated"); newLength.Type = VT.I16;
newLength.In = [C(123)]; Check(!Match(), "Distinct load addresses remain distinct"); newLength.In = [klass];
newExtended.Op = Op.SExt; Check(!Match(), "Signed and unsigned extensions are not interchangeable"); newExtended.Op = Op.ZExt;
Check(Match(), "All exact reload constraints restored");
Console.WriteLine("CLASS_INIT_PASS metadata-identity cctor wrong-bit wrong-class helper effects output exception shared-cold exact-reload casts write-barrier call-barrier width address signedness");

var rgctxMatcher = typeof(Normalizer).GetMethod("RgctxInitializationRegion", BindingFlags.NonPublic | BindingFlags.Static)!;
var rh = new Block { Id = 10 }; var rc = new Block { Id = 11 }; var rw = new Block { Id = 12 };
Edge(rh, rw); Edge(rh, rc); Edge(rc, rw);
var info = N(rh, Op.Param, VT.I64);
var contextAddress = N(rh, Op.Add, VT.I64, info, C(0x38));
var context = N(rh, Op.Load, VT.I64, contextAddress);
var contextTest = N(rh, Op.CmpNe, VT.I1, context, C(0));
N(rh, Op.Branch, VT.None, contextTest);
var init = N(rc, Op.Call, VT.None, info); init.Aux = new CallInfo();
var reread = N(rc, Op.Load, VT.I64, contextAddress);
N(rc, Op.Jump, VT.None);
var rphi = N(rw, Op.Phi, VT.I64, context, reread);
Func<Node, bool> rgctxService = n => ReferenceEquals(n, init);
bool RMatch() => (bool)rgctxMatcher.Invoke(null, [rh, 0x38, resolve, rgctxService, arg, null, false])!;
Check(RMatch(), "Exact original context/helper diamond");
var clobber = N(rw, Op.Phi, VT.I64, C(11), C(22));
Check(!RMatch(), "Live differing output cannot be ignored as ABI trash"); rw.Phis.Remove(clobber);
Check(RMatch(), "After real dead-phi cleanup the same region is accepted");
init.In[0] = C(999); Check(!RMatch(), "A different MethodInfo initializer is not evidence"); init.In[0] = info;
var rwStore = BeforeTerm(rc, Op.Store, VT.None, info, C(1));
Check(!RMatch(), "Cold gameplay writes cannot disappear"); rc.Nodes.Remove(rwStore);
((CallInfo)init.Aux!).NoReturn = true; Check(!RMatch(), "Exceptional helper cannot be removed"); ((CallInfo)init.Aux!).NoReturn = false;
// Original 28177 family after ordinary MetadataInit removal: another exact
// context-null guard precedes the service; each exit returns the same context.
rc.Nodes.Remove(init); rc.Nodes.Remove(rc.Terminator!);
var again = N(rc, Op.CmpNe, VT.I1, reread, C(0)); N(rc, Op.Branch, VT.None, again);
var inner = new Block { Id = 13 }; Edge(rc, inner); Edge(inner, rw);
init.Block = inner; inner.Nodes.Add(init);
var initialized = N(inner, Op.Load, VT.I64, contextAddress); N(inner, Op.Jump, VT.None);
rphi.In = [context, reread, initialized];
Check(RMatch(), "Repeated context test and exact same initializer form one region");
var badCall = BeforeTerm(rc, Op.Call, VT.None, info); badCall.Aux = new CallInfo();
Check(!RMatch(), "Metadata-looking prefix with an unknown call stays explicit"); rc.Nodes.Remove(badCall);
// Original 28311: the cold helper and warm arm then execute equivalent
// signed index tests, with opposite successor ordering.
var mh = new Block { Id = 20 }; var mc = new Block { Id = 21 }; var mw = new Block { Id = 22 };
var positive = new Block { Id = 23 }; var negative = new Block { Id = 24 };
Edge(mh, mw); Edge(mh, mc); Edge(mw, negative); Edge(mw, positive); Edge(mc, positive); Edge(mc, negative);
var mi = N(mh, Op.Param, VT.I64); var index = N(mh, Op.Param, VT.I32);
var ma = N(mh, Op.Add, VT.I64, mi, C(0x38)); var mv = N(mh, Op.Load, VT.I64, ma);
var mt = N(mh, Op.CmpNe, VT.I1, mv, C(0)); N(mh, Op.Branch, VT.None, mt);
var zero = new Node { Op = Op.Const, Type = VT.I32, Imm = 0 };
var negativeIndex = N(mw, Op.CmpLtS, VT.I1, index, zero); N(mw, Op.Branch, VT.None, negativeIndex);
var minit = N(mc, Op.Call, VT.None, mi); minit.Aux = new CallInfo();
var positiveIndex = N(mc, Op.CmpLeS, VT.I1, zero, index); N(mc, Op.Branch, VT.None, positiveIndex);
Func<Node, bool> mservice = n => ReferenceEquals(n, minit);
bool MMatch() => (bool)rgctxMatcher.Invoke(null, [mh, 0x38, resolve, mservice, arg, null, false])!;
Check(MMatch(), "Complementary signed comparisons retain both original gameplay exits");
positiveIndex.Op = Op.CmpLtS; Check(!MMatch(), "Strictness at zero must not change"); positiveIndex.Op = Op.CmpLeS;
positiveIndex.Op = Op.CmpLeU; Check(!MMatch(), "Signedness must not change"); positiveIndex.Op = Op.CmpLeS;
var output = N(positive, Op.Phi, VT.I64, C(1), C(2));
Check(!MMatch(), "Every retained game exit checks its distinct outputs"); positive.Phis.Remove(output);
Check(MMatch(), "Restored original mirrored comparison proof");
Console.WriteLine("RGCTX_INIT_PASS same-method deferred-clobber repeated-guard unknown-call effects exceptional signed-complement boundary outputs");

var joinedMatcher = typeof(Normalizer).GetMethod("JoinedClassInitDiamond", BindingFlags.NonPublic | BindingFlags.Static)!;
var firstHead = new Block { Id = 30 }; var secondHead = new Block { Id = 31 };
var sharedCold = new Block { Id = 32 }; var hotJump = new Block { Id = 33 }; var continuation = new Block { Id = 34 };
Edge(firstHead, hotJump); Edge(firstHead, sharedCold); Edge(secondHead, continuation); Edge(secondHead, sharedCold);
Edge(hotJump, continuation); Edge(sharedCold, continuation); N(hotJump, Op.Jump, VT.None);
Node Guard(Block h)
{
    var k = N(h, Op.Param, VT.I64); var a = N(h, Op.Add, VT.I64, k, C(0x135));
    var b = N(h, Op.Load, VT.I16, a); var e = N(h, Op.ZExt, VT.I32, b);
    var m = N(h, Op.And, VT.I32, e, C(1)); var t = N(h, Op.CmpNe, VT.I1, m, C(0));
    N(h, Op.Branch, VT.None, t); return k;
}
var kFirst = Guard(firstHead); var kSecond = Guard(secondHead);
var mergedClass = N(sharedCold, Op.Phi, VT.I64, kFirst, kSecond);
var mergedOther = N(sharedCold, Op.Phi, VT.I64, C(41), C(42));
var joinedCall = N(sharedCold, Op.Call, VT.None, mergedClass); joinedCall.Aux = new CallInfo();
var joinedResult = N(sharedCold, Op.Proj, VT.I64, joinedCall); joinedResult.Imm = CallResult.IntReturn;
N(sharedCold, Op.Jump, VT.None);
var joinedClass = N(continuation, Op.Phi, VT.I64, kSecond, kFirst, joinedResult);
var joinedOther = N(continuation, Op.Phi, VT.I64, C(42), C(41), mergedOther);
Func<Node, bool> joinedService = n => ReferenceEquals(n, joinedCall);
bool JMatch(Block h, bool outputs = true) => joinedMatcher.Invoke(null, [h, 0x135, resolve, joinedService, arg, outputs, null]) is Node;
Check(JMatch(firstHead) && JMatch(secondHead), "Each shared-cold predecessor selects its own exact klass and values");
Check(sharedCold.Preds.Count == 2 && sharedCold.Nodes.Contains(joinedCall), "Proof must not mutate the other cold predecessor or call");
joinedOther.In[2] = C(99); Check(!JMatch(firstHead), "Different real cold output remains explicit");
Check(JMatch(firstHead, false), "Structurally proven metadata call may be retained for later output proof, never folded yet");
joinedOther.In[2] = mergedOther;
mergedClass.In[0] = kSecond; Check(!JMatch(firstHead) && JMatch(secondHead), "Wrong klass on only one shared edge must reject only that edge"); mergedClass.In[0] = kFirst;
var extraStore = BeforeTerm(sharedCold, Op.Store, VT.None, kFirst, C(7));
Check(!JMatch(firstHead) && !JMatch(firstHead, false), "Cold gameplay store cannot vanish or become a retained metadata-only candidate"); sharedCold.Nodes.Remove(extraStore);
int savedScope = sharedCold.Scope; sharedCold.Scope = savedScope + 1;
Check(!JMatch(firstHead), "Cross-EH metadata region is not this same-scope proof"); sharedCold.Scope = savedScope;
joinedResult.Imm = CallResult.IntReturn + 1; Check(!JMatch(firstHead), "ABI clobber projection is not a class return"); joinedResult.Imm = CallResult.IntReturn;
var liveClobber = N(continuation, Op.Phi, VT.I64, C(1), C(1), C(2));
Check(!JMatch(firstHead) && JMatch(firstHead, false), "Live clobber phi blocks folding but retains exact native proof"); continuation.Phis.Remove(liveClobber);
Check(JMatch(firstHead) && JMatch(secondHead), "All restored exact shared-path constraints accept");
Console.WriteLine("JOINED_CLASS_INIT_PASS per-edge-class hot-trampoline outputs effects scopes clobber deferred-proof");
