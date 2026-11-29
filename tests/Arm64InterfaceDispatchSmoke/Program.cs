using System.Reflection;
using Rewind.Analysis.Hir;

internal static class Program
{
    internal const BindingFlags Private = BindingFlags.Instance | BindingFlags.NonPublic;
    private static int _checks;
    internal static void Check(bool condition, string message)
    {
        _checks++;
        if (!condition) throw new InvalidOperationException(message);
    }

    private static void Main()
    {
        int graphs = 0, oraclePaths = 0, throws = 0;
        var comparison = new Dictionary<(Mode, Use, bool), string>();
        using var emitted = new EmittedFixtures();
        var cases = new List<DispatchFixture>();
        foreach (bool registered in new[] { false, true })
        {
            foreach (Mode mode in new[] { Mode.Lookup, Mode.Dispatch })
                foreach (Use use in Enum.GetValues<Use>())
                    cases.Add(new DispatchFixture(mode, use, registered));
            foreach (Mode mode in new[] { Mode.MismatchedPair, Mode.ChangedReceiver, Mode.UnusedLookup, Mode.TailLookup })
                cases.Add(new DispatchFixture(mode, Use.Both, registered));
            cases.Add(new DispatchFixture(Mode.Lookup, Use.Both, registered, materializedPrefix: false));
        }
        cases.Add(new DispatchFixture(Mode.KnownPair, Use.Both, true));

        foreach (DispatchFixture fixture in cases)
        {
            HMethod body = fixture.Build();
            HOpaque[] opaque = Expressions(body).OfType<HOpaque>().ToArray();
            HCall[] managed = Expressions(body).OfType<HCall>().ToArray();
            Check(managed.Count(c => ReferenceEquals(c.Method, fixture.ArgumentProducer)) == 1,
                fixture.Name + ": argument producer runs once, even if its result is unused");
            Check(managed.Count(c => ReferenceEquals(c.Method, fixture.Checkpoint)) == (fixture.MaterializedPrefix ? 1 : 0),
                fixture.Name + ": explicit intermediate managed effect stays once");
            if (fixture.Kind == Mode.KnownPair)
            {
                Check(opaque.Length == 0 && body.Problems.Count == 0 && body.UnidentifiedNativeCalls.Count == 0,
                    "already proved managed pair return must remain typed and clean");
                Check(managed.Count(c => ReferenceEquals(c.Method, fixture.PairFactory)) == 1,
                    "known pair producer stays one actual call");
                HField[] fields = Expressions(body).OfType<HField>().ToArray();
                Check(fixture.PairFields.All(f => fields.Any(e => ReferenceEquals(e.Field, f))),
                    "known pair projects both distinct declared fields");
                emitted.Add(fixture, body); graphs++;
                continue;
            }

            if (!fixture.MaterializedPrefix)
                Check(opaque.Single(o => o.Text == "native_0x9000").Operands.Any(e =>
                    e is HCall c && ReferenceEquals(c.Method, fixture.ArgumentProducer)),
                    fixture.Name + ": retain the inline producer dependency for the emitter regression");
            Check(body.Problems.Count > 0, fixture.Name + ": recognized role is still an explicit recovery gap");
            Check(body.UnidentifiedNativeCalls.Count == fixture.LookupCount &&
                body.UnidentifiedNativeCalls.All(n => n.TargetAddress == DispatchFixture.HelperTarget),
                fixture.Name + ": preserve native observation for every unresolved effectful helper");
            Check(opaque.Count(o => o.Text == "native_0x9000") == fixture.LookupCount,
                fixture.Name + ": preserve native helper effects, including unused and tail results");
            Check(opaque.Count(o => o.Text == "call_indirect") == (fixture.IsDispatch ? 1 : 0),
                fixture.Name + ": entry loads do not by themselves authorize a typed dispatch");
            Check(!managed.Any(c => c.Method.DeclaringType.IsInterface),
                fixture.Name + ": no interface method inferred from an incomplete lookup");
            HOpaque[] lanes = opaque.Where(o => o.Text == "unknown_call_return_x1").ToArray();
            Check(lanes.Length == (fixture.UsesSecond ? 1 : 0),
                fixture.Name + ": only the consumed physical secondary lane stays explicit");
            if (fixture.UsesSecond)
            {
                HOpaque lane = lanes.Single();
                Check(lane.Operands is [HLocal, HConst { Value: long site }] && (ulong)site == Fixture.CallAddress &&
                    lane.Problem?.Contains("0x2093E98", StringComparison.Ordinal) == true,
                    fixture.Name + ": secondary uncertainty is tied to the actual original call site");
                HVar witness = ((HLocal)lane.Operands[0]).Variable;
                string producerName = fixture.IsDispatch ? "call_indirect" : "native_0x9000";
                var statements = body.Blocks.SelectMany(b => b.Statements.Select((s, i) => (Block: b, Statement: s, Index: i))).ToArray();
                var producer = statements.Single(x => x.Statement is HAssign { Target: HLocal local, Value: HOpaque op } &&
                    ReferenceEquals(local.Variable, witness) && op.Text == producerName);
                var missing = statements.Single(x => x.Statement is HAssign a && ReferenceEquals(a.Value, lane));
                Check(ReferenceEquals(producer.Block, missing.Block) && producer.Index < missing.Index &&
                    producer.Statement.Address == Fixture.CallAddress && missing.Statement.Address == Fixture.CallAddress,
                    fixture.Name + ": call and lane stay in original path/order without reevaluation");
            }
            if (fixture.Kind == Mode.TailLookup)
                Check(body.UnidentifiedNativeCalls.Single().IsTail, "tail role observation remains a tail call");

            // Compare the newly identified role to the original unknown-native path, not to a clean label.
            string fingerprint = string.Join("|", body.Problems.Order()) + "\n" +
                string.Join("|", body.UnidentifiedNativeCalls.Select(n => n.ToString())) + "\n" +
                string.Join("|", opaque.Select(o => o.Text));
            var key = (fixture.Kind, fixture.Use, fixture.MaterializedPrefix);
            if (!fixture.Registered) comparison.Add(key, fingerprint);
            else Check(comparison[key] == fingerprint,
                fixture.Name + ": role discovery must not erase/replace existing gaps or observations");

            foreach (int path in fixture.Kind == Mode.TailLookup ? new[] { 0 } : new[] { 0, 1, 2 })
            {
                var runner = new HirRunner(path, fixture);
                Check(runner.Run(body) == fixture.Expected(path),
                    fixture.Name + ": x1 must not default to zero, alias x0, or disappear from the three-arm phi");
                bool selected = path == 0 || fixture.Kind == Mode.TailLookup;
                Check(runner.ArgumentCalls == (selected ? 1 : 0) &&
                    runner.LookupCalls == (selected ? fixture.LookupCount : 0) &&
                    runner.CheckpointCalls == (selected && fixture.MaterializedPrefix ? 1 : 0) &&
                    runner.DispatchCalls == (selected && fixture.IsDispatch ? 1 : 0) &&
                    runner.OtherReceiverCalls == (selected && fixture.Kind == Mode.ChangedReceiver ? 1 : 0),
                    fixture.Name + ": producer/lookup/dispatch effects remain single and conditional");
                Check(runner.LaneReads == (selected && fixture.UsesSecond ? 1 : 0),
                    fixture.Name + ": secondary marker is neither duplicated nor added to dead lanes");
                oraclePaths++;
            }
            foreach (bool dispatchFailure in fixture.IsDispatch ? new[] { false, true } : new[] { false })
            {
                var failure = new InvalidOperationException("fixture opaque failure");
                var runner = new HirRunner(0, fixture) { Failure = failure, FailAtDispatch = dispatchFailure };
                try { runner.Run(body); throw new Exception("opaque failure was swallowed"); }
                catch (InvalidOperationException ex) when (ReferenceEquals(ex, failure))
                {
                    Check(runner.ArgumentCalls == 1 && runner.CheckpointCalls == (fixture.MaterializedPrefix ? 1 : 0) && runner.LaneReads == 0 &&
                        runner.LookupCalls == (dispatchFailure ? fixture.LookupCount : 1) &&
                        runner.DispatchCalls == (dispatchFailure ? 1 : 0),
                        fixture.Name + ": failure must stop entry/dispatch/lane evaluation at the original effect");
                    throws++;
                }
            }
            emitted.Add(fixture, body); graphs++;
        }
        // A repeated native SSA argument must already be one materialized HIR value.
        // Evaluating opaque operands may reload that local, never replay its producer.
        int repeatedSsaGraphs = 0;
        foreach (bool registered in new[] { false, true })
        {
            var repeated = new DispatchFixture(Mode.Lookup, Use.Both, registered, materializedPrefix: false);
            repeated.Source.Call.In[1] = repeated.Source.Call.In[0];
            HMethod body = repeated.Build();
            HOpaque lookup = Expressions(body).OfType<HOpaque>().Single(o => o.Text == "native_0x9000");
            Check(lookup.Operands.Length == 3 && lookup.Operands[0] is HLocal first &&
                lookup.Operands[1] is HLocal second && ReferenceEquals(first.Variable, second.Variable),
                repeated.Name + ": repeated SSA input must be materialized before opaque consumption");
            Check(Expressions(body).OfType<HCall>().Count(c => ReferenceEquals(c.Method, repeated.ArgumentProducer)) == 1,
                repeated.Name + ": repeated SSA input retains exactly one original producer");
            emitted.Add(repeated, body); graphs++; repeatedSsaGraphs++;
        }
        int runtime = emitted.Run();
        Console.WriteLine($"ARM64_INTERFACE_DISPATCH_SMOKE_PASS scope=retained-effect-only typed_interface_dispatches=0 restored_inline_operand_cases=2 repeated_ssa_graphs={repeatedSsaGraphs} graphs={graphs} oracle_paths={oraclePaths} oracle_throws={throws} emitted_runtime={runtime} checks={_checks}");
    }

    internal static IEnumerable<HExpr> Expressions(HMethod h) => h.Blocks.SelectMany(b => b.Statements).SelectMany(Expressions);
    private static IEnumerable<HExpr> Expressions(HStmt s) => s switch
    {
        HAssign a => Walk(a.Target).Concat(Walk(a.Value)), HEval e => Walk(e.Expression),
        HReturn { Value: { } e } => Walk(e), HBranch b => Walk(b.Condition),
        HThrow { Exception: { } e } => Walk(e), _ => []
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
