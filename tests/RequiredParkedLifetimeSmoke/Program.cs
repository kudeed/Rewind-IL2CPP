using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
Node C(long value) => new() { Op = Op.Const, Type = VT.I64, Imm = value };
(Function Fn, Node Save, Node Before, Node After, Node Load) Make(bool afterCall, bool scalarOverwrite = false, bool alias = false)
{
    var fn = new Function { Regs = RegisterModel.Arm64 };
    var b = new Block(); fn.Blocks = [b];
    var sp = fn.NewNode(Op.Param, VT.I64, null); fn.Params[fn.Regs.StackPointer] = sp;
    var slot = fn.NewNode(Op.Add, VT.I64, b, sp, C(-232));
    var owner = fn.NewNode(Op.Add, VT.I64, b, sp, C(-240));
    var target = fn.NewNode(Op.Add, VT.I64, b, sp, C(-320));
    var before = fn.NewNode(Op.Call, VT.None, b, owner); before.Aux = new CallInfo();
    var save = fn.NewNode(Op.Store, VT.None, b, slot, target);
    var after = fn.NewNode(Op.Call, VT.None, b, alias ? [owner, slot] : [owner]); after.Aux = new CallInfo();
    var load = fn.NewNode(Op.Load, VT.I64, b, slot);
    var use = fn.NewNode(Op.Load, VT.I64, b, load);
    b.Nodes = [slot, owner, target, before, save];
    if (scalarOverwrite) b.Nodes.Add(fn.NewNode(Op.Store, VT.None, b, slot, C(42)));
    if (afterCall) b.Nodes.Add(after);
    b.Nodes.Add(load); b.Nodes.Add(use);
    return (fn, save, before, after, load);
}
var earlier = Make(false);
Check(ParkedAddresses.Run(earlier.Fn, (_, _) => 16), "Earlier known call must not keep later private parking write alive");
Check(earlier.Save.Dead && earlier.Load.Dead, "Independent later parking lifetime should fully resolve");
var observed = Make(true);
ParkedAddresses.Run(observed.Fn, (_, _) => 16);
Check(!observed.Save.Dead && !observed.Load.Dead, "A call which may read current pointer must retain it");
var overwritten = Make(true);
ParkedAddresses.Run(overwritten.Fn, (_, _) => 16, (call, _) => call == overwritten.After);
Check(overwritten.Save.Dead && !overwritten.Load.Dead, "Complete return-buffer overwrite starts a new lifetime; its result remains a load");
var partial = Make(true);
ParkedAddresses.Run(partial.Fn, (_, _) => 12, (call, _) => call == partial.After);
Check(!partial.Save.Dead && !partial.Load.Dead, "Partial output cannot kill the untouched pointer bytes");
var aliasing = Make(true, alias: true);
ParkedAddresses.Run(aliasing.Fn, (_, input) => input == 0 ? 16 : 8, (call, input) => call == aliasing.After && input == 0);
Check(!aliasing.Save.Dead, "Second aliasing argument reads old pointer before first argument overwrites it");
var opaque = Make(false);
ParkedAddresses.Run(opaque.Fn, (_, _) => -1);
Check(!opaque.Save.Dead, "Unknown callee may retain an earlier slot address");
var replaced = Make(true, scalarOverwrite: true);
ParkedAddresses.Run(replaced.Fn, (_, _) => 16);
Check(replaced.Save.Dead && !replaced.Load.Dead, "Observer after full scalar overwrite cannot see the prior parked pointer");
Console.WriteLine("Required parked lifetime fixtures passed");
