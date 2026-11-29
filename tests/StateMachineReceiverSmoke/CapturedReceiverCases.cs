using System.Reflection;
using Rewind.Analysis;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal enum SnapshotShape
{
    Captured, NoWitness, WitnessOnOneBranch, ReadsReceiver, WrongTransfer,
    AmbiguousTarget, TwoCaptures, VirtualTarget, EffectfulStale
}

// A call returns the owner, an intervening callback replaces its source field,
// an ordinary instance call checks the captured reference, then either arm calls
// a native receiver-independent method with stale x0. Both arms must use the
// original captured local; re-reading the field is observably different.
internal sealed class CapturedReceiverFixture
{
    internal readonly ReceiverFixture Base = new(Shape.NoGuard);
    internal readonly Function Function;
    internal readonly MethodDef Acquire, Witness;
    internal readonly Node Capture, LeftCall, RightCall;
    internal HirBuilder Builder = null!;
    internal HMethod Body = null!;

    internal CapturedReceiverFixture(SnapshotShape shape)
    {
        var f = Base;
        Acquire = Method(6, f.StateMachine, "Acquire", 0x1800, f.Owner.Sig, true, f.StateMachine.Sig);
        Witness = Method(7, f.Owner, "Witness", 0x1A00, f.StateMachine.Sig);
        f.StateMachine.Methods = [.. f.StateMachine.Methods, Acquire];
        f.Owner.Methods = [.. f.Owner.Methods, Witness];
        f.Model.Methods = [.. f.Model.Methods, Acquire, Witness];
        f.Model.MethodsByAddress[Acquire.Address] = [Acquire];
        f.Model.MethodsByAddress[Witness.Address] = [Witness];
        f.After.Parameters = [
            new ParamDef { Position = 0, Name = "state", Type = f.StateMachine.Sig },
            new ParamDef { Position = 1, Name = "captured", Type = f.Owner.Sig }
        ];
        if (shape == SnapshotShape.AmbiguousTarget)
            f.Model.MethodsByAddress[f.Callee.Address].Add(Method(8, f.Owner, "OtherConsume", f.Callee.Address, f.Callee.ReturnType));
        if (shape == SnapshotShape.VirtualTarget) f.Callee.Flags |= MethodDef.Virtual;
        Function = new Function { Address = ReceiverFixture.Start, End = ReceiverFixture.Start + 0x100, Regs = RegisterModel.Arm64 };
        Block entry = Block(0, 0x1000, 0x1080), left = Block(1, 0x1080, 0x10A0), right = Block(2, 0x10A0, 0x10C0);
        Node self = Function.NewNode(Op.Param, VT.I64, null); self.Imm = 0; Function.Params[0] = self;
        Node acquire = Call(entry, Acquire, 0x1010, self);
        Capture = Result(entry, acquire);
        Node? second = null;
        if (shape == SnapshotShape.TwoCaptures) second = Result(entry, Call(entry, Acquire, 0x1018, self));
        Node stale = Result(entry, Call(entry, f.Before, 0x1020, self));
        if (shape is not (SnapshotShape.NoWitness or SnapshotShape.WitnessOnOneBranch))
            Call(entry, Witness, 0x1040, Capture);
        if (second != null) Call(entry, Witness, 0x1048, second);
        Node address = Add(entry, Op.Add, VT.I64, self, Constant(entry, 16));
        Node state = Add(entry, Op.Load, VT.I32, address); state.Addr = 0x1050;
        Node condition = Add(entry, Op.CmpEq, VT.I1, state, Constant(entry, 0, VT.I32));
        Add(entry, Op.Branch, VT.None, condition).Addr = 0x1060; Link(entry, left, right);
        if (shape == SnapshotShape.WitnessOnOneBranch) Call(left, Witness, 0x107C, Capture);
        Node leftStale = stale, rightStale = stale;
        if (shape == SnapshotShape.EffectfulStale)
        {
            // Each producer has exactly one immediate receiver use. Refusing
            // this shape must not erase either effectful producer.
            leftStale = Result(left, Call(left, f.Before, 0x1078, self));
            rightStale = Result(right, Call(right, f.Before, 0x1098, self));
        }
        LeftCall = Call(left, f.Callee, 0x1080, leftStale);
        Call(left, f.After, 0x1084, self, Capture);
        if (second != null) Call(left, f.After, 0x1088, self, second);
        Add(left, Op.Return, VT.None);
        RightCall = Call(right, f.Callee, 0x10A0, rightStale);
        Call(right, f.After, 0x10A4, self, Capture);
        if (second != null) Call(right, f.After, 0x10A8, self, second);
        Add(right, Op.Return, VT.None);
        foreach (Block block in Function.Blocks)
        foreach (Node node in block.Nodes)
            if (node.Op == Op.Call && node.Aux is CallInfo info && f.Image.IsMapped(node.Addr, 4))
                Put(node.Addr, Branch(node.Addr, info.Target));
        // A real receiver read in the witness and a mapped ordinary return.
        Put(Witness.Address, 0xF9400001u); Put(Witness.Address + 4, 0xD65F03C0u);
        Put(Acquire.Address, 0xD65F03C0u);
        if (shape == SnapshotShape.ReadsReceiver) Put(ReceiverFixture.Target + 4, 0xAA0003E1u);
        if (shape == SnapshotShape.WrongTransfer) Put(LeftCall.Addr, Branch(LeftCall.Addr, f.Callee.Address + 4));
    }

    internal HMethod Build()
    {
        NormalizeResult normalization = new Normalizer(Base.Analysis).Run(Function);
        Builder = new HirBuilder(Base.Analysis, new LiftedMethod
        { Method = Base.Caller, Abi = Base.Analysis.Abi.For(Base.Caller, [], []), Function = Function, Normalization = normalization });
        return Body = Builder.Build();
    }

    private static MethodDef Method(int index, TypeDef owner, string name, ulong address, TypeSig result,
        bool isStatic = false, params TypeSig[] args) => new()
    {
        Index = index, DeclaringType = owner, Name = name, Address = address, ReturnType = result,
        Flags = (ushort)(6 | (isStatic ? MethodDef.Static : 0)),
        Parameters = args.Select((type, i) => new ParamDef { Position = i, Name = "arg" + i, Type = type }).ToArray()
    };
    private Block Block(int id, ulong start, ulong end)
    { var block = new Block { Id = id, Start = start, End = end }; Function.Blocks.Add(block); return block; }
    private Node Add(Block block, Op op, VT type, params Node[] inputs)
    { Node node = Function.NewNode(op, type, block, inputs); node.Addr = block.Start; block.Nodes.Add(node); return node; }
    private Node Constant(Block block, long value, VT type = VT.I64)
    { Node node = Add(block, Op.Const, type); node.Imm = value; return node; }
    private Node Call(Block block, MethodDef method, ulong at, params Node[] inputs)
    {
        Node node = Add(block, Op.Call, VT.None, inputs); node.Addr = at;
        node.Aux = new CallInfo { Target = method.Address, Slots = inputs.Select((_, i) => new ArgSlot(ArgSlotKind.IntReg, i)).ToList() };
        return node;
    }
    private Node Result(Block block, Node call)
    { Node result = Add(block, Op.Proj, VT.I64, call); result.Imm = CallResult.IntReturn; result.Addr = call.Addr; return result; }
    private static void Link(Block from, params Block[] targets)
    { foreach (Block to in targets) { from.Succs.Add(to); to.Preds.Add(from); } }
    private static uint Branch(ulong at, ulong target) => 0x94000000u | ((uint)((long)target - (long)at) >> 2 & 0x03FFFFFFu);
    private void Put(ulong at, uint word) =>
        typeof(ReceiverImage).GetMethod("Put", ReceiverFixture.Private)!.Invoke(Base.Image, [at, word]);
}

internal static class CapturedReceiverCases
{
    internal static int Run()
    {
        int runtime = 0;
        foreach (SnapshotShape shape in Enum.GetValues<SnapshotShape>())
        {
            var fixture = new CapturedReceiverFixture(shape);
            HMethod body = fixture.Build();
            List<HExpr> expressions = Program.Expressions(body);
            HCall[] targets = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, fixture.Base.Callee)).ToArray();
            int expected = shape switch
            {
                SnapshotShape.Captured => 2,
                SnapshotShape.WitnessOnOneBranch or SnapshotShape.WrongTransfer => 1,
                _ => 0
            };
            Program.Check(targets.Length == 2, shape + ": both native targets survive once on their original branch");
            Program.Check(body.Notes.Count(n => n.StartsWith("captured receiver snapshot at ", StringComparison.Ordinal)) == expected,
                shape + ": only proven capture/witness/target paths restore");
            Program.Check(targets.Count(c => c.This is HLocal l && ReferenceEquals(l.Variable.Type.Definition, fixture.Base.Owner)) == expected,
                shape + ": exact typed local is used only on accepted branches");
            Program.Check(targets.All(c => c.ReceiverIndependentTarget == null),
                shape + ": native x0 independence does not remove callvirt checks");
            Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Acquire)) ==
                (shape == SnapshotShape.TwoCaptures ? 2 : 1), shape + ": capture producers are never repeated or dropped");
            Program.Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Base.Before)) ==
                (shape == SnapshotShape.EffectfulStale ? 3 : 1), shape + ": stale producers retain their original execution count");
            if (shape == SnapshotShape.Captured)
            {
                Program.Check(body.Problems.Count == 0 && !expressions.OfType<HOpaque>().Any(),
                    "positive capture has no cast, opaque fallback or default-value substitute");
                HVar captured = ((HLocal)targets[0].This!).Variable;
                Program.Check(targets.All(c => c.This is HLocal l && ReferenceEquals(l.Variable, captured)),
                    "both branch targets reuse the identical fresh capture");
                using var emitted = new EmittedCapturedReceiver(fixture, body);
                runtime += emitted.Run();
                CheckInvalidatedCapture(fixture, captured);
            }
            else if (expected == 0)
                Program.Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)),
                    shape + ": failed proof remains an explicit recovery gap");
        }
        return runtime;
    }

    private static void CheckInvalidatedCapture(CapturedReceiverFixture fixture, HVar variable)
    {
        // Adversarial changes to the already-built prefix exercise the proof's
        // refusal contract without adding a second recovery implementation.
        Type builderType = typeof(HirBuilder);
        FieldInfo Field(string name) => builderType.GetField(name, ReceiverFixture.Private)!;
        MethodInfo restore = builderType.GetMethod("TryRestoreCapturedReceiver", ReceiverFixture.Private)!;
        Field("_building").SetValue(fixture.Builder, true);
        Field("_node").SetValue(fixture.Builder, fixture.LeftCall);
        bool Try()
        {
            object?[] arguments = [fixture.LeftCall, fixture.LeftCall.In[0], fixture.Base.Callee,
                Array.Empty<TypeSig>(), Array.Empty<TypeSig>(), false, null, null, 0, null];
            return (bool)restore.Invoke(fixture.Builder, arguments)!;
        }
        Program.Check(Try(), "completed immutable capture still satisfies the same proof");
        variable.AddressTaken = true;
        Program.Check(!Try(), "address-exposed capture is refused");
        variable.AddressTaken = false;
        fixture.Function.TryRegions.Add(new TryRegionInfo { Index = 0 });
        Program.Check(!Try(), "exceptional control-flow capture is refused");
        fixture.Function.TryRegions.Clear();
        HBlock emitted = fixture.Body.Blocks.Single(b => b.Statements.OfType<HAssign>()
            .Any(a => a.Target is HLocal l && ReferenceEquals(l.Variable, variable)));
        var overwrite = new HAssign(new HLocal(variable) { Type = variable.Type }, new HConst(null, variable.Type));
        emitted.Statements.Add(overwrite);
        Program.Check(!Try(), "a second assignment cannot masquerade as the captured SSA value");
        emitted.Statements.Remove(overwrite);
        var escape = new HEval(new HAddressOf(new HLocal(variable) { Type = variable.Type }));
        emitted.Statements.Add(escape);
        Program.Check(!Try(), "an address escape is rejected even before AddressTaken is updated");
        emitted.Statements.Remove(escape);
        Field("_building").SetValue(fixture.Builder, false);
    }
}
