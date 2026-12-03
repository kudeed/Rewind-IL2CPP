using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;

void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
Node C(long value, VT type = VT.I64) => new() { Op = Op.Const, Type = type, Imm = value };
Node N(Block b, Op op, VT type, params Node[] inputs)
{
    var n = new Node { Op = op, Type = type, In = inputs, Block = b };
    if (op == Op.Phi) b.Phis.Add(n); else b.Nodes.Add(n);
    return n;
}
void Edge(Block a, Block b) { a.Succs.Add(b); b.Preds.Add(a); }
AbiParam GP(ParamRole role, int position) => new(role, role == ParamRole.Argument ? position : -1, null, PassKind.Integer, position, false, 8);
var head = new Block { Id = 0 }; var cold = new Block { Id = 1 }; var hot = new Block { Id = 2 };
var function = new Function { Regs = RegisterModel.Arm64, Blocks = [head, cold, hot] };
Edge(head, hot); Edge(head, cold); Edge(cold, hot);
var method = N(head, Op.Param, VT.I64);
var address = N(head, Op.Add, VT.I64, method, C(0x38));
var context = N(head, Op.Load, VT.I64, address);
var test = N(head, Op.CmpNe, VT.I1, context, C(0)); N(head, Op.Branch, VT.None, test);
var initializer = N(cold, Op.Call, VT.None, method); initializer.Aux = new CallInfo();
var clobber = N(cold, Op.Proj, VT.I64, initializer); clobber.Imm = 5;
var reread = N(cold, Op.Load, VT.I64, address); N(cold, Op.Jump, VT.None);
var contexts = N(hot, Op.Phi, VT.I64, context, reread);
var stale = N(hot, Op.Phi, VT.I64, C(11), clobber);
var realInputs = Enumerable.Range(0, 5).Select(i => C(i + 100)).ToArray();
var target = N(hot, Op.Load, VT.I64, contexts);
var indirect = N(hot, Op.Call, VT.None, [target, .. realInputs, stale]);
indirect.Aux = new CallInfo { Indirect = true, Slots = [new(ArgSlotKind.Target, 0), .. Enumerable.Range(0, 6).Select(i => new ArgSlot(ArgSlotKind.IntReg, i))] };
N(hot, Op.Return, VT.None);
var abi = new MethodAbi { Params = [.. Enumerable.Range(0, 4).Select(i => GP(ParamRole.Argument, i)), GP(ParamRole.MethodInfo, 4)] };
var proofs = new Dictionary<Node, MethodAbi> { [indirect] = abi };
var matcher = typeof(Normalizer).GetMethod("RgctxInitializationRegion", BindingFlags.Static | BindingFlags.NonPublic)!;
Func<Node, Node> resolve = n => n;
Func<Node, bool> originalInitializer = n => ReferenceEquals(n, initializer);
Func<Node, Node?> first = n => n.In.FirstOrDefault();
bool Match() => (bool)matcher.Invoke(null, [head, 0x38, resolve, originalInitializer, first, null, false])!;
Check(!Match(), "A genuinely live differing clobber phi must block the original context proof");
Check(OriginalMethodCodeInputs.Trim(function, new Dictionary<Node, MethodAbi>()) == 0, "No typed original MethodInfo code-pointer certificate means no pruning");
Check(OriginalMethodCodeInputs.Trim(function, proofs) == 1, "Original NativeArray-style indirect signature prunes only extra x5");
Check(indirect.In.Length == 6 && ReferenceEquals(indirect.In[0], target) && realInputs.Select((n, i) => ReferenceEquals(indirect.In[i + 1], n)).All(b => b), "Target, all real arguments and hidden MethodInfo preserve exact node identity");
DeadCode.Run(function);
Check(Match(), "After real dead-code cleanup, unchanged original region proof accepts; no phi is ignored");
Check(!stale.Block!.Phis.Contains(stale), "Dead ABI clobber phi actually disappears from SSA");

void SlotCase(MethodAbi signature, ArgSlot[] captured, ArgSlot[] kept, string name)
{
    var block = new Block { Id = 10 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    var values = captured.Select((_, i) => C(i + 200)).ToArray();
    var call = N(block, Op.Call, VT.None, values); call.Aux = new CallInfo { Indirect = true, Slots = captured.ToList() };
    var original = captured.Zip(values).ToDictionary(p => p.First, p => p.Second);
    var cert = new Dictionary<Node, MethodAbi> { [call] = signature };
    Check(OriginalMethodCodeInputs.Trim(fn, cert) == captured.Length - kept.Length, name + " exact removed slot count");
    Check(((CallInfo)call.Aux!).Slots.SequenceEqual(kept) && call.In.Select((n, i) => ReferenceEquals(n, original[kept[i]])).All(b => b), name + " original retained slot/value identity");
    Check(OriginalMethodCodeInputs.Trim(fn, cert) == 0, name + " reaches a fixed point without changing a real slot");
}
var t = new ArgSlot(ArgSlotKind.Target, 0);
SlotCase(new MethodAbi { Params = [GP(ParamRole.ReturnBuffer, 8), GP(ParamRole.Argument, 0), GP(ParamRole.MethodInfo, 1)] },
    [t, new(ArgSlotKind.IntReg, 8), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)],
    [t, new(ArgSlotKind.IntReg, 8), new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1)], "AAPCS64 independent x8 return buffer");
SlotCase(new MethodAbi { Params = [new(ParamRole.Argument, 0, null, PassKind.IntegerPair, 0, false, 16, 2), GP(ParamRole.MethodInfo, 2)] },
    [t, new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 3)],
    [t, new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2)], "Complete integer pair");
SlotCase(new MethodAbi { Params = [new(ParamRole.Argument, 0, null, PassKind.FloatAggregate, RegisterModel.Arm64.FirstFloatPosition, true, 16, 2), GP(ParamRole.MethodInfo, 0)] },
    [t, new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.FloatReg, 1), new(ArgSlotKind.FloatReg, 4), new(ArgSlotKind.FloatReg, 5), new(ArgSlotKind.FloatReg, 8), new(ArgSlotKind.IntReg, 0)],
    [t, new(ArgSlotKind.FloatReg, 0), new(ArgSlotKind.FloatReg, 1), new(ArgSlotKind.FloatReg, 4), new(ArgSlotKind.FloatReg, 5), new(ArgSlotKind.IntReg, 0)], "Every double HFA lane");
abi.Known = false; Check(OriginalMethodCodeInputs.Trim(function, proofs) == 0, "Unknown ABI remains unchanged"); abi.Known = true;
((CallInfo)indirect.Aux!).Slots.RemoveAt(5); indirect.In = indirect.In[..5];
Check(OriginalMethodCodeInputs.Trim(function, proofs) == 0, "Incomplete original MethodInfo call does not authorize deleting any other input");
Console.WriteLine("TYPED_CALL_INPUTS_PASS actual-dead-phi original-context-proof retained-target explicit-arguments hidden-MethodInfo x8 integer-pair double-HFA no-certificate unknown-ABI incomplete-call fixed-point");
