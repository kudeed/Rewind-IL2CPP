using Rewind.Analysis.Hir;

// Minimal HIR dataflow oracle. Unknown operations stay explicit and are supplied by this test only;
// executing this oracle is not evidence that an unresolved native call has a managed implementation.
internal sealed class HirRunner(int path)
{
    internal const long FirstValue = 101, SecondValue = 509;
    internal int RootCalls, ArgumentCalls, TargetCalls, LaneReads;
    internal Exception? Failure;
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
    private long Eval(HExpr expr) => expr switch
    {
        HConst c => Convert.ToInt64(c.Value), HArg a when a.Index == 0 => path,
        HLocal l => _locals.GetValueOrDefault(l.Variable),
        HUnary u => u.Op switch { HUnaryOp.Neg => -Eval(u.Operand), HUnaryOp.Not => ~Eval(u.Operand),
            HUnaryOp.LogicalNot => Eval(u.Operand) == 0 ? 1 : 0, _ => throw new Exception("unary") },
        HBinary b => Binary(b), HCompare c => Compare(c), HConv c => ConvertValue(c), HOpaque o => Opaque(o),
        _ => throw new Exception("unexpected HIR expression " + expr.GetType().Name)
    };
    private long Binary(HBinary b)
    {
        long a = Eval(b.Left), c = Eval(b.Right);
        return b.Op switch { HBinaryOp.Add => a + c, HBinaryOp.Sub => a - c, HBinaryOp.Mul => a * c,
            HBinaryOp.And => a & c, HBinaryOp.Or => a | c, HBinaryOp.Xor => a ^ c,
            HBinaryOp.Shl => a << (int)c, HBinaryOp.Shr => a >> (int)c, HBinaryOp.ShrUn => (long)((ulong)a >> (int)c),
            _ => throw new Exception("binary " + b.Op) };
    }
    private long Compare(HCompare c)
    {
        long a = Eval(c.Left), b = Eval(c.Right);
        bool value = c.Op switch { HCompareOp.Eq => a == b, HCompareOp.Ne => a != b, HCompareOp.Lt => a < b,
            HCompareOp.Le => a <= b, HCompareOp.Gt => a > b, HCompareOp.Ge => a >= b,
            HCompareOp.LtUn => (ulong)a < (ulong)b, HCompareOp.LeUn => (ulong)a <= (ulong)b,
            HCompareOp.GtUn => (ulong)a > (ulong)b, HCompareOp.GeUn => (ulong)a >= (ulong)b,
            _ => throw new Exception("compare") };
        return value ? 1 : 0;
    }
    private long ConvertValue(HConv c)
    {
        long x = Eval(c.Operand);
        return c.Kind switch { HConvKind.I1 => (sbyte)x, HConvKind.U1 => (byte)x, HConvKind.I2 => (short)x,
            HConvKind.U2 => (ushort)x, HConvKind.I4 => (int)x, HConvKind.U4 => (uint)x,
            HConvKind.I8 or HConvKind.U8 or HConvKind.I or HConvKind.U => x,
            _ => throw new Exception("conversion " + c.Kind) };
    }
    private long Opaque(HOpaque opaque)
    {
        long[] args = opaque.Operands.Select(Eval).ToArray();
        switch (opaque.Text)
        {
            case "native_0x7000": ArgumentCalls++; return 37;
            case "native_0x7100": TargetCalls++; return 0x9000;
            case "native_0x9000":
                Program.Check(args is [37], "direct argument lost or recomputed");
                RootCalls++; if (Failure != null) throw Failure; return FirstValue;
            case "call_indirect":
                Program.Check(args is [0x9000, 37], "indirect target/argument lost or recomputed");
                RootCalls++; if (Failure != null) throw Failure; return FirstValue;
            case "unknown_call_return_x1":
                Program.Check(RootCalls == 1 && args.Length == 2 && args[0] == FirstValue && (ulong)args[1] == Fixture.CallAddress,
                    "secondary must depend on this completed call, not repeat its expression or copy x0");
                LaneReads++; return SecondValue;
            default: throw new Exception("unexpected opaque " + opaque.Text);
        }
    }
}
