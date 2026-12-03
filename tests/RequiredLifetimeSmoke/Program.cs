using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

void Check(bool ok, string message) { if (!ok) throw new InvalidDataException(message); }
var first = new Block { Id = 0 }; var left = new Block { Id = 1 }; var right = new Block { Id = 2 };
first.Succs.AddRange([left, right]); left.Preds.Add(first); right.Preds.Add(first);
var fn = new Function { Regs = RegisterModel.Arm64, Blocks = [first, left, right] };
var sp = fn.NewNode(Op.Param, VT.I64, first); fn.Params[fn.Regs.StackPointer] = sp;
Node Address(Block block, int offset)
{
    var c = fn.NewNode(Op.Const, VT.I64, block); c.Imm = offset;
    var p = fn.NewNode(Op.Add, VT.I64, block, sp, c); block.Nodes.AddRange([c, p]); return p;
}
Node Call(Block b, ulong target, params Node[] inputs)
{
    var n = fn.NewNode(Op.Call, VT.None, b, inputs);
    n.Aux = new CallInfo { Target = target, Slots = Enumerable.Range(0, inputs.Length).Select(i => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
    b.Nodes.Add(n); return n;
}
var identifier = Call(first, 1, Address(first, -480)); // exact 40-byte returned value
Call(first, 2, Address(first, -480)); // read it into the original array
Node Construct(Block b)
{
    for (int offset = 0; offset < 80; offset += 8)
    {
        var zero = fn.NewNode(Op.Const, VT.I64, b); zero.Imm = 0;
        var store = fn.NewNode(Op.Store, VT.None, b, Address(b, -480 + offset), zero); b.Nodes.Add(store);
    }
    return Call(b, 3, Address(b, -480)); // receiver may read zeroed bytes as well as write
}
var constructorA = Construct(left); var copyA = Call(left, 4, Address(left, -800), Address(left, -480));
var constructorB = Construct(right); var copyB = Call(right, 4, Address(right, -608), Address(right, -480));
int Extent(Node n, int input) => ((CallInfo)n.Aux!).Target is 1 or 2 ? 40 : 80;
bool WritesOnly(Node n, int input) => ((CallInfo)n.Aux!).Target == 1 || ((CallInfo)n.Aux!).Target == 4 && input == 0;
bool ReadsOnly(Node n, int input) => ((CallInfo)n.Aux!).Target == 2 || ((CallInfo)n.Aux!).Target == 4 && input == 1;
int moved = StackSplitting.Run(fn, [-480], Extent, WritesOnly, ReadsOnly);
long Offset(Node pointer) => pointer.In[1].Imm;
Check(moved > 0, "Fully overwritten frame lifetimes must separate");
Check(Offset(constructorA.In[0]) == Offset(copyA.In[1]) && Offset(constructorB.In[0]) == Offset(copyB.In[1]), "Constructor and copied result must remain the same lifetime");
Check(Offset(identifier.In[0]) != Offset(constructorA.In[0]) && Offset(identifier.In[0]) != Offset(constructorB.In[0]), "Identifier and binding cannot retain one typed stack owner");
Console.WriteLine("FRAME_LIFETIME_PASS return-buffer full-zero constructor-readwrite whole-copy");
