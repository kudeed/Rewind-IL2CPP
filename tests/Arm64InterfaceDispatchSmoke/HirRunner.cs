using Rewind.Analysis.Hir;

// This oracle supplies distinct opaque values solely to inspect HIR dependencies and ordering.
// It is not an implementation of the native helper, its descendants, or the indirect callee.
internal sealed class HirRunner(int path, DispatchFixture fixture)
{
    internal const long FirstValue = 101, SecondValue = 0x1FEDC;
    internal int ArgumentCalls, OtherReceiverCalls, CheckpointCalls, LookupCalls, DispatchCalls, LaneReads, EntryLoads;
    internal Exception? Failure;
    internal bool FailAtDispatch;
    private readonly Dictionary<HVar, long> _locals = [];

    internal long Run(HMethod method)
    {
        HBlock block = method.Blocks[0];
        for (int fuel = 0; fuel < 100; fuel++)
        {
            HBlock? next = null;
            foreach (HStmt statement in block.Statements)
            {
                switch (statement)
                {
                    case HAssign { Target: HLocal target } assign: _locals[target.Variable] = Eval(assign.Value); break;
                    case HEval effect: Eval(effect.Expression); break;
                    case HReturn { Value: { } value }: return Eval(value);
                    case HJump jump: next = jump.Target; break;
                    case HBranch branch: next = Eval(branch.Condition) != 0 ? branch.WhenTrue : branch.WhenFalse; break;
                    default: throw new Exception("unexpected HIR statement " + statement.GetType().Name);
                }
                if (next != null) break;
            }
            block = next ?? throw new Exception("HIR block has no continuation");
        }
        throw new Exception("HIR did not terminate");
    }

    private long Eval(HExpr expression) => expression switch
    {
        HConst c => Convert.ToInt64(c.Value), HArg a when a.Index == 0 => path,
        HLocal l => _locals.TryGetValue(l.Variable, out long value) ? value :
            throw new Exception("read of an unassigned HIR local " + l.Variable.Name),
        HUnary u => u.Op switch { HUnaryOp.Neg => -Eval(u.Operand), HUnaryOp.Not => ~Eval(u.Operand),
            HUnaryOp.LogicalNot => Eval(u.Operand) == 0 ? 1 : 0, _ => throw new Exception("unary") },
        HBinary b => Binary(b), HCompare c => Compare(c), HConv c => ConvertValue(c),
        HOpaque o => Opaque(o), HCall c => Managed(c),
        _ => throw new Exception("unexpected HIR expression " + expression.GetType().Name)
    };

    private long Managed(HCall call)
    {
        foreach (HExpr argument in call.Arguments) Eval(argument);
        if (ReferenceEquals(call.Method, fixture.ArgumentProducer)) { ArgumentCalls++; return 37; }
        if (ReferenceEquals(call.Method, fixture.Checkpoint)) { CheckpointCalls++; return 0; }
        if (ReferenceEquals(call.Method, fixture.OtherReceiverProducer)) { OtherReceiverCalls++; return 41; }
        throw new Exception("unexpected managed HIR call " + call.Method.Name);
    }

    private long Binary(HBinary b)
    {
        long a = Eval(b.Left), c = Eval(b.Right);
        return b.Op switch
        {
            HBinaryOp.Add => a + c, HBinaryOp.Sub => a - c, HBinaryOp.Mul => a * c,
            HBinaryOp.And => a & c, HBinaryOp.Or => a | c, HBinaryOp.Xor => a ^ c,
            HBinaryOp.Shl => a << (int)c, HBinaryOp.Shr => a >> (int)c,
            HBinaryOp.ShrUn => (long)((ulong)a >> (int)c), _ => throw new Exception("binary " + b.Op)
        };
    }

    private long Compare(HCompare c)
    {
        long a = Eval(c.Left), b = Eval(c.Right);
        bool value = c.Op switch
        {
            HCompareOp.Eq => a == b, HCompareOp.Ne => a != b, HCompareOp.Lt => a < b,
            HCompareOp.Le => a <= b, HCompareOp.Gt => a > b, HCompareOp.Ge => a >= b,
            HCompareOp.LtUn => (ulong)a < (ulong)b, HCompareOp.LeUn => (ulong)a <= (ulong)b,
            HCompareOp.GtUn => (ulong)a > (ulong)b, HCompareOp.GeUn => (ulong)a >= (ulong)b,
            _ => throw new Exception("compare")
        };
        return value ? 1 : 0;
    }

    private long ConvertValue(HConv c)
    {
        long x = Eval(c.Operand);
        return c.Kind switch
        {
            HConvKind.I1 => (sbyte)x, HConvKind.U1 => (byte)x, HConvKind.I2 => (short)x,
            HConvKind.U2 => (ushort)x, HConvKind.I4 => (int)x, HConvKind.U4 => (uint)x,
            HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U => x,
            _ => throw new Exception("conversion " + c.Kind)
        };
    }

    private long Opaque(HOpaque operation)
    {
        long[] args = operation.Operands.Select(Eval).ToArray();
        if (operation.Text == "native_0x9000")
        {
            Program.Check(args.Length == 3 && args[0] == 37 && args[2] == 1,
                "lookup must retain its original receiver/interface/slot operands");
            LookupCalls++;
            if (Failure != null && !FailAtDispatch) throw Failure;
            return DispatchFixture.Entry + (LookupCalls - 1) * 0x100;
        }
        if (operation.Text == "load8")
        {
            Program.Check(args.Length == 1 && args[0] >= DispatchFixture.Entry &&
                args[0] <= DispatchFixture.Entry + 0x108, "entry load lost its lookup dependency");
            EntryLoads++;
            long offset = args[0] - DispatchFixture.Entry;
            return (offset & 0xFF) switch
            {
                0 => 0x8800 + (offset & ~0xFFL),
                8 => 0x9900 + (offset & ~0xFFL),
                _ => throw new Exception("unexpected entry offset")
            };
        }
        if (operation.Text == "call_indirect")
        {
            long receiver = fixture.Kind == Mode.ChangedReceiver ? 41 : 37;
            long descriptor = fixture.Kind == Mode.MismatchedPair ? 0x9A00 : 0x9900;
            Program.Check(args.SequenceEqual(new long[] { 0x8800, receiver, descriptor }),
                "indirect target, actual receiver or MethodInfo was fabricated or rebound");
            DispatchCalls++;
            if (Failure != null && FailAtDispatch) throw Failure;
            return FirstValue;
        }
        if (operation.Text == "unknown_call_return_x1")
        {
            long primary = fixture.IsDispatch ? FirstValue : DispatchFixture.Entry;
            Program.Check(args.Length == 2 && args[0] == primary && (ulong)args[1] == Fixture.CallAddress &&
                LookupCalls == fixture.LookupCount && DispatchCalls == (fixture.IsDispatch ? 1 : 0),
                "secondary marker must depend on this completed original call");
            LaneReads++;
            return fixture.IsDispatch ? SecondValue : DispatchFixture.HelperSecond;
        }
        throw new Exception("unexpected opaque operation " + operation.Text);
    }
}
