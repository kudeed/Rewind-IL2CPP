using System.Reflection;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
var helper = typeof(StackPromotion).Assembly.GetType("Rewind.Analysis.Passes.BoundedStackEscapes", true)!;
Func<Node, int, int?> Analyze(Function fn) => (Func<Node, int, int?>)helper.GetMethod("Analyze", BindingFlags.NonPublic | BindingFlags.Static)!.Invoke(null, [fn])!;
Node C(long n) => new() { Op = Op.Const, Type = VT.I64, Imm = n };
Node N(Block b, Op op, VT type, params Node[] inputs)
{
    var n = new Node { Op = op, Type = type, In = inputs, Block = b };
    if (op == Op.Phi) b.Phis.Add(n); else b.Nodes.Add(n);
    return n;
}
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
var entry = new Block { Id = 0 }; var body = new Block { Id = 1 }; var fail = new Block { Id = 2 };
Edge(entry, fail); Edge(entry, body);
var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [entry, body, fail] };
var sp = N(entry, Op.Param, VT.I64); fn.Params[fn.Regs.StackPointer] = sp;
var baseAddress = N(entry, Op.Add, VT.I64, sp, C(-1040));
var index = N(entry, Op.Param, VT.I64);
var guard = N(entry, Op.CmpLeU, VT.I1, C(12), index);
N(entry, Op.Branch, VT.None, guard);
var bytes = N(body, Op.Mul, VT.I64, index, C(56));
var address = N(body, Op.Add, VT.I64, baseAddress, bytes);
var field = N(body, Op.Add, VT.I64, address, C(52));
N(body, Op.Store, VT.None, field, new Node { Op = Op.Const, Type = VT.I32, Imm = 0 });
Check(Analyze(fn)(address, 0) == 672, "Unsigned dominating 12-element guard must bound 56-byte entries");
var escape = N(body, Op.Store, VT.None, sp, address);
Check(Analyze(fn)(address, 0) == null, "Escaped pointer may not acquire a guessed extent");
escape.Dead = true;
var bypass = new Block { Id = 3 }; fn.Blocks.Insert(0, bypass); Edge(bypass, entry); Edge(bypass, body);
Check(Analyze(fn)(address, 0) == null, "A path around the guard invalidates the range proof");
fn.Blocks.Remove(bypass); body.Preds.Remove(bypass); entry.Preds.Remove(bypass);
var loopEntry = new Block { Id = 0 }; var loop = new Block { Id = 1 }; var stepBlock = new Block { Id = 2 }; var exit = new Block { Id = 3 };
Edge(loopEntry, loop); Edge(loop, exit); Edge(loop, stepBlock); Edge(stepBlock, loop);
var cursorFn = new Function { Regs = RegisterModel.Arm64, Blocks = [loopEntry, loop, stepBlock, exit] };
var cursorBase = N(loopEntry, Op.Param, VT.I64);
var cursor = N(loop, Op.Phi, VT.I64, C(0), C(0));
var limit = N(loop, Op.CmpEq, VT.I1, cursor, C(672)); N(loop, Op.Branch, VT.None, limit);
var advanced = N(stepBlock, Op.Add, VT.I64, cursor, C(56)); cursor.In[1] = advanced;
var cursorAddress = N(stepBlock, Op.Add, VT.I64, cursorBase, cursor);
var tail = N(stepBlock, Op.Add, VT.I64, cursorAddress, C(52));
N(stepBlock, Op.Load, VT.I32, tail);
Check(Analyze(cursorFn)(cursorAddress, 0) == 672, "Guarded zero-seeded stride loop must prove last safe cursor 616");
advanced.In[1] = C(55);
Check(Analyze(cursorFn)(cursorAddress, 0) == null, "Non-dividing step can skip the equality limit");
advanced.In[1] = C(56); cursor.In[0] = C(1);
Check(Analyze(cursorFn)(cursorAddress, 0) == null, "Unproven cursor seed cannot be replaced by zero");
Console.WriteLine("STACK_BOUNDS_PASS unsigned-range cursor-induction escape bypass step seed");

void NestedParkCase(string interruption, bool resolves)
{
    var block = new Block { Id = 0 };
    var function = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    var stack = N(block, Op.Param, VT.I64); function.Params[function.Regs.StackPointer] = stack;
    Node At(long offset) => N(block, Op.Add, VT.I64, stack, C(offset));
    var original = At(-1840);
    var firstSlot = At(-1848);
    N(block, Op.Store, VT.None, firstSlot, original);
    var firstRead = N(block, Op.Load, VT.I64, firstSlot);
    var secondSlot = At(-1864);
    N(block, Op.Store, VT.None, secondSlot, firstRead);
    if (interruption == "partial-write")
        N(block, Op.Store, VT.None, secondSlot, new Node { Op = Op.Const, Type = VT.I32, Imm = 7 });
    if (interruption == "unknown-call")
        N(block, Op.Call, VT.None, secondSlot).Aux = new CallInfo { Target = 0x100 };
    if (interruption == "different-value")
        N(block, Op.Store, VT.None, secondSlot, N(block, Op.Param, VT.I64));
    var secondRead = N(block, Op.Load, VT.I64, secondSlot);
    var result = N(block, Op.Return, VT.None, secondRead);
    Check(ParkedAddresses.Run(function, (_, _) => -1), "Initial proven parked pointer was not recovered");
    bool exact = result.In[0] is { Op: Op.Add, In.Length: 2 } address &&
        ReferenceEquals(address.In[0], stack) && address.In[1].IsConstValue(-1840);
    Check(exact == resolves, "Nested parked pointer contract failed: " + interruption);
    Check(!ParkedAddresses.Run(function, (_, _) => -1), "Parked-address fixed point was not stable");
    if (!resolves) Check(!secondRead.Dead && ReferenceEquals(result.In[0], secondRead),
        "Ambiguous reload was silently replaced");
}
NestedParkCase("none", true);
NestedParkCase("partial-write", false);
NestedParkCase("unknown-call", false);
NestedParkCase("different-value", false);
Console.WriteLine("NESTED_PARK_PASS original-two-level-save partial-write unknown-call differing-store fixed-point");
