using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;

if (args.Length != 0) throw new ArgumentException("This entry runs only the mark-only stack-lifetime cases.");
int positive = 0, negative = 0, checks = 0;
void Require(bool condition, string text)
{
    checks++;
    if (!condition) throw new Exception(text);
}
HelperInfo Exact() => new(HelperKind.WriteBarrier, 1, false, false, "fixture")
{
    ManagedStoreBarrierOnly = true,
    Arm64Clobbers = Arm64MarkOnlyWriteBarrierShape.Clobbers
};
Node Call()
{
    var fn = new Function { Address = 0x1000, Regs = RegisterModel.Arm64 };
    var block = new Block { Id = 0 };
    fn.Blocks.Add(block);
    Node address = fn.NewNode(Op.Param, VT.I64, null);
    Node call = fn.NewNode(Op.Call, VT.None, block, address);
    call.Addr = 0x1010;
    call.Aux = new CallInfo { Target = 3, Slots = [new(ArgSlotKind.IntReg, 0)] };
    block.Nodes.Add(call);
    return call;
}

Node exact = Call();
Require(MarkOnlyBarrierStackRead.Of(exact, 0, Exact(), RegisterModel.Arm64) == 8, "Exact mark-only helper must keep one pointer-slot dependency.");
positive++;
void Reject(string name, Action<Node>? change = null, HelperInfo? helper = null, int input = 0, RegisterModel? registers = null)
{
    Node call = Call();
    change?.Invoke(call);
    Require(MarkOnlyBarrierStackRead.Of(call, input, helper ?? Exact(), registers ?? RegisterModel.Arm64) == -1,
        "Unproved stack access accepted: " + name);
    negative++;
}
Reject("other ABI", registers: RegisterModel.Win64);
Reject("wrong input", input: 1);
Reject("negative input", input: -1);
Reject("dead call", n => n.Dead = true);
Reject("tail call", n => n.Op = Op.TailCall);
Reject("result-producing call", n => n.Type = VT.I64);
Reject("no native PC", n => n.Addr = 0);
Reject("zero target", n => ((CallInfo)n.Aux!).Target = 0);
Reject("indirect", n => ((CallInfo)n.Aux!).Indirect = true);
Reject("no-return call", n => ((CallInfo)n.Aux!).NoReturn = true);
Reject("intrinsic", n => ((CallInfo)n.Aux!).Intrinsic = "atomic");
Reject("extra input", n => n.In = [n.In[0], n.In[0]]);
Reject("missing input", n => n.In = []);
Reject("wrong width", n => n.In[0].Type = VT.I32);
foreach (ArgSlot slot in new ArgSlot[] { new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.Stack, 0), new(ArgSlotKind.Target, 0) })
    Reject("wrong slot " + slot, n => ((CallInfo)n.Aux!).Slots = [slot]);
Reject("extra slot", n => ((CallInfo)n.Aux!).Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)]);
Reject("missing slot", n => ((CallInfo)n.Aux!).Slots = []);
Reject("store wrapper", helper: Exact() with { IntArgs = 2, ManagedStoreBarrierOnly = false });
Reject("signature-only barrier", helper: Exact() with { ManagedStoreBarrierOnly = false });
Reject("wrong helper", helper: Exact() with { Kind = HelperKind.WriteBarrierForClass });
Reject("extra helper argument", helper: Exact() with { IntArgs = 2 });
Reject("floating helper argument", helper: Exact() with { FloatArgs = 1 });
Reject("helper returns", helper: Exact() with { ReturnsValue = true });
Reject("helper no-return", helper: Exact() with { NoReturn = true });
Reject("missing physical proof", helper: Exact() with { Arm64Clobbers = null });
Reject("different clobber proof", helper: Exact() with { Arm64Clobbers = new A64CallClobbers(0, 0, false) });
Require(MarkOnlyBarrierStackRead.Of(Call(), 0, null, RegisterModel.Arm64) == -1, "Missing helper registration accepted.");
negative++;

var unknown = Fixture();
var precise = Fixture();
var unproved = Fixture();
int oldMoved = Split(unknown.Function, null);
int moved = Split(precise.Function, Exact());
int rejectedMoved = Split(unproved.Function, Exact() with { ManagedStoreBarrierOnly = false });
Require(oldMoved == 0, "Unbounded barrier baseline must still join the old and new lifetimes.");
Require(rejectedMoved == oldMoved, "Unproved helper changed stack splitting.");
Require(moved > 0, "Exact bounded dependency did not separate the reused frame slot.");
positive++;
foreach (var fixture in new[] { unknown, precise, unproved })
{
    Require(fixture.Calls.All(n => !n.Dead && n.Block!.Nodes.Contains(n)), "A native call was removed.");
    Require(fixture.Stores.All(n => !n.Dead && n.Block!.Nodes.Contains(n)), "A live native store was removed.");
    Require(fixture.Calls.All(n => n.Addr != 0) && fixture.Stores.All(n => n.Addr != 0), "Original effect PCs changed.");
}
int BeforeOffset(Node node, int input) => Offset(precise.Function, node.In[input]);
int oldOwner = BeforeOffset(precise.Calls[0], 0);
int newOwner = BeforeOffset(precise.Stores[0], 0);
Require(oldOwner != newOwner, "The incompatible 32-byte and 16-byte values still share a lifetime.");
Require(BeforeOffset(precise.Calls[1], 0) == oldOwner, "The old value lost its original read.");
Require(BeforeOffset(precise.Stores[1], 0) == newOwner + 8, "Paired return words were separated.");
Require(BeforeOffset(precise.Calls[2], 0) == newOwner, "Barrier was not kept with the preceding reference store.");
Require(BeforeOffset(precise.Calls[3], 0) == newOwner, "The new complete aggregate read moved away from its stores.");

// An unknown escape is still a hard stop even with a proved barrier.
var escaped = Fixture(escape: true);
Require(Split(escaped.Function, Exact()) == 0, "A retained unknown address escape was relaxed.");
negative++;
// Read-before-overwrite requires the old and new definitions to remain joined.
var dependent = Fixture(readOldTail: true);
Require(Split(dependent.Function, Exact()) == 0, "A real old-tail dependency was split.");
negative++;
Console.WriteLine($"MARK_ONLY_BARRIER_STACK_SMOKE_PASS positive={positive} negative={negative} checks={checks} runtime=0 baseline_moved={oldMoved} precise_moved={moved} calls_preserved={precise.Calls.Length} stores_preserved={precise.Stores.Length}");

ExactMarkedAggregateCopyCases.Run();
int frameBarrierChecks = ManagedStackFrameBarrierCases.Run();
Console.WriteLine($"STACK_FRAME_BARRIER_PROOF checks={frameBarrierChecks}");

static int Split(Function fn, HelperInfo? barrier)
{
    // Like the production helper registry, only the mark call's exact target has this proof.
    int MarkOnlyRead(Node call, int input) => MarkOnlyBarrierStackRead.Of(call, input,
        call.Aux is CallInfo { Target: 3 } ? barrier : null, fn.Regs);
    int Extent(Node call, int input)
    {
        var info = (CallInfo)call.Aux!;
        if (info.Target is 1 or 2) return 32;
        if (info.Target == 4) return 16;
        if (info.Target == 5) return 32;
        return MarkOnlyRead(call, input);
    }
    bool Writes(Node call, int _) => ((CallInfo)call.Aux!).Target == 1;
    bool Reads(Node call, int input) =>
        ((CallInfo)call.Aux!).Target is 2 or 4 or 5 ||
        MarkOnlyRead(call, input) > 0;
    return StackSplitting.Run(fn, [-64], Extent, Writes, Reads);
}

static int Offset(Function fn, Node address)
{
    if (address.Op != Op.Add || !ReferenceEquals(address.In[0], fn.Params[fn.Regs.StackPointer]) || !address.In[1].IsConst)
        throw new Exception("Expected a direct frame address.");
    return checked((int)address.In[1].Imm);
}

static (Function Function, Node[] Calls, Node[] Stores) Fixture(bool escape = false, bool readOldTail = false)
{
    var fn = new Function { Address = 0x2000, Regs = RegisterModel.Arm64 };
    Block block = new() { Id = 0 };
    fn.Blocks.Add(block);
    Node sp = fn.NewNode(Op.Param, VT.I64, null);
    sp.Imm = fn.Regs.StackPointer;
    fn.Params[fn.Regs.StackPointer] = sp;
    Node N(Op op, VT type, params Node[] inputs)
    {
        Node n = fn.NewNode(op, type, block, inputs);
        n.Addr = 0x2000UL + (ulong)block.Nodes.Count * 4;
        block.Nodes.Add(n);
        return n;
    }
    Node C(long value) { Node n = N(Op.Const, VT.I64); n.Imm = value; return n; }
    Node A(int offset) => N(Op.Add, VT.I64, sp, C(offset));
    Node Call(ulong target, int offset)
    {
        Node call = N(Op.Call, VT.None, A(offset));
        call.Aux = new CallInfo { Target = target, Slots = [new(ArgSlotKind.IntReg, 0)] };
        return call;
    }
    Node oldWrite = Call(1, -64);
    Node oldRead = Call(2, -64);
    Node low = N(Op.Store, VT.None, A(-64), C(0x12345678));
    Node high = N(Op.Store, VT.None, A(-56), C(0x1234));
    Node mark = Call(3, -64);
    Node nextRead = Call(readOldTail ? 5UL : 4UL, -64);
    if (escape) N(Op.Store, VT.None, N(Op.Param, VT.I64), A(-64));
    N(Op.Return, VT.None);
    return (fn, [oldWrite, oldRead, mark, nextRead], [low, high]);
}
