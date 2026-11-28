using Rewind.Analysis;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;
using Rewind.Runtime;

void Check(bool value, string message) { if (!value) throw new InvalidDataException(message); }
if (args.Length != 2 || !UnityVersion.TryParse("6000.3.11f1", out var unity)) throw new ArgumentException("Original native and metadata required");
var model = Il2CppModel.Load(NativeImage.Load(File.ReadAllBytes(args[0]), "original-direct-hidden-input"), File.ReadAllBytes(args[1]), unity);
var discovered = HelperDiscovery.Discover(model, Directory.GetFiles("/var/tmp/cars-work/final-shared-sdk1/signatures", "*.sig"), Console.Error.WriteLine);
var program = new ProgramAnalysis(model, discovered.Helpers, discovered.Context);
var method = model.Methods.Single(m => m.Index == 25586);
Check(method.FullName == "GameManager::LocalizeUI", "Original direct callee identity changed");
var resolved = program.Resolve(method.Address);
Check(!resolved.Forwarded && resolved.Methods.Count == 1 && ReferenceEquals(resolved.Methods[0], method) && resolved.Insts.Count == 0,
    "Original direct LocalizeUI target must bind uniquely without argument scoring");
Check(new NativeMethodInfoReadProof(program).TryProve(method, program.Abi.For(method, [], [])) != null,
    "Original transitive twelve-callee hidden input proof failed");
(Function Fn, Node Call, CallInfo Info, Node Effect) Make(Op op)
{
    var block = new Block { Id = 0 };
    var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [block] };
    Node Value(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value, Block = block };
    var key = Value(1); var format = Value(2); var extra = Value(4);
    var effect = new Node { Op = Op.Call, Type = VT.I64, Block = block, Aux = new CallInfo { Target = 0 } };
    var info = new CallInfo { Target = method.Address, Slots = [new(ArgSlotKind.IntReg, 0), new(ArgSlotKind.IntReg, 1), new(ArgSlotKind.IntReg, 2), new(ArgSlotKind.IntReg, 7)] };
    var call = new Node { Op = op, Block = block, In = [key, format, effect, extra], Aux = info };
    block.Nodes.AddRange([key, format, effect, extra, call]);
    return (fn, call, info, effect);
}
foreach (Op op in new[] { Op.Call, Op.TailCall })
{
    var t = Make(op); var inputs = t.Call.In.ToArray();
    Check(DirectMethodInfoInputs.Trim(program, t.Fn) == 1, "Direct call and tailcall must reach exact hidden-input removal");
    Check(t.Call.In.SequenceEqual(new[] { inputs[0], inputs[1], inputs[3] }), "Actual managed inputs and unrelated captured input identity/order must remain");
    Check(t.Info.Target == method.Address && !t.Info.Indirect && t.Call.Op == op, "Original target and call kind must remain");
    Check(DirectMethodInfoInputs.Trim(program, t.Fn) == 0, "Direct hidden input pruning must reach fixedpoint");
    DeadCode.Run(t.Fn);
    Check(!t.Effect.Dead && t.Fn.Blocks[0].Nodes.Contains(t.Effect), "Discarded input's original producing call effect must remain");
}
void Refuses(Action<Node, CallInfo> change, string reason)
{
    var t = Make(Op.TailCall); change(t.Call, t.Info); var inputs = t.Call.In.ToArray(); var slots = t.Info.Slots.ToArray();
    Check(DirectMethodInfoInputs.Trim(program, t.Fn) == 0 && t.Call.In.SequenceEqual(inputs) && t.Info.Slots.SequenceEqual(slots), reason);
}
Refuses((n, i) => { n.In = [n.In[0], n.In[2], n.In[3]]; i.Slots.RemoveAt(1); }, "Missing actual managed argument must retain hidden input");
Refuses((_, i) => i.Target = 0, "Unknown address is not an original callee certificate");
Refuses((_, i) => i.Target = method.Address + 4, "Interior address is not the exact original entry");
Refuses((_, i) => i.Indirect = true, "Indirect call must use its independent existing proof path");
Refuses((_, i) => i.Intrinsic = "unproved", "Intrinsic is not a managed direct target");
Refuses((_, i) => i.Slots[3] = new(ArgSlotKind.IntReg, 2), "Ambiguous duplicated captured slot must remain");
Refuses((_, i) => i.Slots[3] = new(ArgSlotKind.Target, 0), "Direct call cannot carry an indirect target slot");
Refuses((n, _) => n.Op = Op.Add, "Non-call must not be transformed");
Refuses((n, _) => n.Dead = true, "Dead call is outside the rewrite");
Console.WriteLine("DIRECT_METHODINFO_PASS original-address original-ABI transitive-proof call tailcall only-hidden identity-order extra-slots producer-effects incomplete indirect interior duplicate intrinsic fixedpoint");
