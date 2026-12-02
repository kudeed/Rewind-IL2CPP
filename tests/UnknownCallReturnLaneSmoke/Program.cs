using System.Reflection;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    internal static void Check(bool condition, string message)
    {
        if (!condition) throw new InvalidOperationException(message);
    }

    private static void Main()
    {
        int graphs = 0, paths = 0, throwChecks = 0, boundaries = 0;
        foreach (bool indirect in new[] { false, true })
        foreach (Use use in Enum.GetValues<Use>())
        {
            var f = new Fixture(indirect, use);
            HMethod h = f.Build();
            HOpaque[] markers = Expressions(h).OfType<HOpaque>().ToArray();
            string rootName = indirect ? "call_indirect" : "native_0x9000";
            Check(markers.Count(x => x.Text == rootName) == 1, "unknown call must occur exactly once");
            Check(markers.Count(x => x.Text == "native_0x7000") == 1, "argument producer must occur exactly once");
            Check(markers.Count(x => x.Text == "native_0x7100") == (indirect ? 1 : 0),
                "indirect target producer must occur exactly once");
            HOpaque[] lanes = markers.Where(x => x.Text == "unknown_call_return_x1").ToArray();
            bool used = use is Use.Both or Use.SecondOnly or Use.SecondTwice;
            Check(lanes.Length == (used ? 1 : 0), "only an actually consumed secondary lane receives a marker");
            Check(h.Problems.Any(x => x.Contains(indirect ? "indirect call" : "0x9000", StringComparison.Ordinal)),
                "unknown call diagnostic must remain");
            Check(h.Problems.Any(x => x.Contains("used integer return lane x1 not recovered", StringComparison.Ordinal)) == used,
                "missing-lane diagnostic must remain explicit and scoped to use");
            if (used)
            {
                HOpaque lane = lanes.Single();
                Check(lane.Problem?.Contains("0x2093E98", StringComparison.Ordinal) == true,
                    "the source instruction must be in the missing-lane problem");
                Check(lane.Operands is [HLocal, HConst { Value: long site }] && (ulong)site == Fixture.CallAddress,
                    "lane must carry a real local dependency and original source address");
                HVar witness = ((HLocal)lane.Operands[0]).Variable;
                var assignments = h.Blocks.SelectMany(b => b.Statements.Select((s, i) => (Block: b, Statement: s, Index: i))).ToArray();
                var producer = assignments.Single(x => x.Statement is HAssign { Target: HLocal local, Value: HOpaque op } &&
                    ReferenceEquals(local.Variable, witness) && op.Text == rootName);
                var missing = assignments.Single(x => x.Statement is HAssign a && ReferenceEquals(a.Value, lane));
                Check(ReferenceEquals(producer.Block, missing.Block) && producer.Index < missing.Index &&
                    producer.Statement.Address == Fixture.CallAddress && missing.Statement.Address == Fixture.CallAddress,
                    "call and secondary witness must stay ordered in the original conditional block");
            }
            graphs++;

            // A stand-in supplies distinct native register values only to inspect recovered HIR dataflow.
            // The emitted result remains opaque/unrecovered; these checks do not assert a native ABI contract.
            foreach (int selector in new[] { 0, 1, 2 })
            {
                var run = new HirRunner(selector);
                long value = run.Run(h);
                Check(value == Fixture.Expected(use, selector), "secondary return was defaulted, aliased to x0, or lost at the phi");
                Check(run.RootCalls == (selector == 0 ? 1 : 0) && run.ArgumentCalls == (selector == 0 ? 1 : 0) &&
                    run.TargetCalls == (selector == 0 && indirect ? 1 : 0), "call/argument/target escaped the conditional path or duplicated");
                Check(run.LaneReads == (selector == 0 && used ? 1 : 0), "secondary marker was recomputed or emitted when unused");
                paths++;
            }
            var failure = new InvalidOperationException("native call failure");
            var throwing = new HirRunner(0) { Failure = failure };
            try { throwing.Run(h); throw new Exception("unknown call exception was swallowed"); }
            catch (InvalidOperationException ex) when (ReferenceEquals(ex, failure))
            {
                Check(throwing.RootCalls == 1 && throwing.ArgumentCalls == 1 && throwing.LaneReads == 0,
                    "throwing call must run once, with no post-call lane evaluation");
                throwChecks++;
            }
        }

        // The fully proved two-register aggregate path must retain its real fields, with no opaque lane.
        {
            var f = new Fixture(false, Use.Both);
            (HirBuilder builder, HBlock block, HMethod h) = f.HookContext();
            TypeDef pair = new() { Index = 100, Namespace = "Fixture", Name = "Pair", Assembly = f.Host.Assembly,
                IsValueType = true, Flags = TypeDef.SequentialLayout | 1, Sizes = new RawTypeSizes(32, 16, 0, 0) };
            pair.Sig = f.Model.Sigs.TypeDef(pair);
            var first = new FieldDef { Index = 100, DeclaringType = pair, Name = "First", Type = f.Long, Offset = 16, Attrs = 6 };
            var second = new FieldDef { Index = 101, DeclaringType = pair, Name = "Second", Type = f.Long, Offset = 24, Attrs = 6 };
            pair.Fields = [first, second];
            var method = new MethodDef { Index = 100, DeclaringType = f.Host, Name = "KnownPair", ReturnType = pair.Sig, Flags = MethodDef.Static | 6 };
            Fixture.Invoke(builder, "FinishCall", f.Call, new HCall { Method = method, Type = pair.Sig }, ReturnKind.StructInRegisterPair, pair.Sig, false);
            HExpr a = (HExpr)Fixture.Invoke(builder, "Value", f.First)!;
            HExpr b = (HExpr)Fixture.Invoke(builder, "Value", f.Second!)!;
            Check(block.Statements is [HAssign { Value: HCall }], "known pair producer must remain one typed call");
            Check(a is HField fa && b is HField fb && ReferenceEquals(fa.Field, first) && ReferenceEquals(fb.Field, second) &&
                fa.Object is HLocal la && fb.Object is HLocal lb && ReferenceEquals(la.Variable, lb.Variable),
                "known pair projections must still name the distinct actual fields of one typed result");
            Check(!Expressions(h).OfType<HOpaque>().Any() && h.Problems.Count == 0, "known aggregate may not gain an unknown return marker");
            boundaries++;
        }
        foreach (bool tail in new[] { false, true })
        {
            var f = new Fixture(false, Use.Both);
            var (builder, _, h) = f.HookContext();
            Fixture.Invoke(builder, "FinishUnidentifiedCall", f.Call, new HOpaque("fixture_unknown") { Type = f.Long },
                tail ? ReturnKind.Integer : ReturnKind.Void, tail);
            Check(!Expressions(h).OfType<HOpaque>().Any(x => x.Text == "unknown_call_return_x1"),
                "tail/no-return fallback must not invent a secondary-return continuation");
            boundaries++;
        }
        Console.WriteLine($"UNKNOWN_CALL_RETURN_LANE_SMOKE_PASS graphs={graphs} paths={paths} throws={throwChecks} boundaries={boundaries}");
    }

    internal static IEnumerable<HExpr> Expressions(HMethod h) => h.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions);
    private static IEnumerable<HExpr> Expressions(HStmt s) => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } e } => Walk(e), HBranch b => Walk(b.Condition), HThrow { Exception: { } e } => Walk(e),
        _ => []
    };
    private static IEnumerable<HExpr> Walk(HExpr e)
    {
        yield return e;
        IEnumerable<HExpr> children = e switch
        {
            HOpaque o => o.Operands, HBinary b => [b.Left, b.Right], HCompare c => [c.Left, c.Right],
            HConv c => [c.Operand], HUnary u => [u.Operand], HField { Object: { } o } => [o],
            HCall c => c.This is { } receiver ? new[] { receiver }.Concat(c.Arguments) : c.Arguments,
            HAddressOf a => [a.Target], _ => []
        };
        foreach (HExpr child in children) foreach (HExpr nested in Walk(child)) yield return nested;
    }
}
