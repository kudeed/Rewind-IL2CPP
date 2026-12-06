using System.Reflection;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;

internal static class Program
{
    private static int _checks;
    internal static void Check(bool pass, string message)
    { _checks++; if (!pass) throw new InvalidOperationException(message); }
    internal static bool Restored(Shape shape) => shape is Shape.Captured or Shape.CommutedAddress or Shape.AlreadyCorrect;
    private static int Main(string[] args)
    {
        if (args.Length == 1 && args[0] == "--snapshot-only")
        {
            int snapshotRuntime = CapturedReceiverCases.Run();
            Console.WriteLine($"CAPTURED_RECEIVER_PASS checks={_checks} runtime_cases={snapshotRuntime}");
            return 0;
        }
        if (args.Length == 2 && args[0] == "--native-evidence")
        {
            TransitiveReceiverCases.CheckNativeEvidence(args[1]);
            Console.WriteLine($"TRANSITIVE_NATIVE_EVIDENCE_PASS checks={_checks}");
            return 0;
        }
        if (args.Length == 1 && args[0] == "--transitive-only")
        {
            TransitiveReceiverCases.Run();
            Console.WriteLine($"TRANSITIVE_RECEIVER_PASS checks={_checks}");
            return 0;
        }
        if (args.Length == 1 && args[0] == "--v17-address-receiver-only")
        {
            AddressReceiverCases.Run();
            return 0;
        }
        if (args.Length == 1 && args[0] == "--compatibility-only")
        {
            ReceiverCompatibilityCases.Run();
            Console.WriteLine($"RECEIVER_COMPATIBILITY_PASS checks={_checks}");
            return 0;
        }
        if (args.Length != 0) throw new ArgumentException("Expected no arguments, --snapshot-only, --compatibility-only, --v17-address-receiver-only, --transitive-only or --native-evidence <path>");
        ReceiverCompatibilityCases.Run();
        TransitiveReceiverCases.Run();
        ActualNativeProof.Check();
        int normalized = 0, pipeline = 0, emitted = 0, runtime = 0;
        foreach (Shape shape in Enum.GetValues<Shape>())
        {
            var fixture = new ReceiverFixture(shape);
            bool proof = Arm64ReceiverProof.IsUnused(fixture.Image, ReceiverFixture.Target, ReceiverFixture.Target + 20);
            Check(proof == (shape is not (Shape.CalleeReadsThis or Shape.AlreadyCorrect)), shape + ": native all-path unused-x0 proof");
            fixture.Normalize(); normalized++;
            bool restored = Restored(shape);
            Check(ReferenceEquals(fixture.Call.In[0], restored ? fixture.Snapshot : fixture.Stale),
                shape + ": exact checked snapshot or unchanged original receiver; never guessed owner");
            Check(fixture.Normalization!.GuardsRemoved == (restored ? 1 : 0),
                shape + ": guard removed only when the recovered call repeats its original null check");
            if (!restored && shape != Shape.NoGuard)
                Check(fixture.Branch.Op == Op.Branch && fixture.Guard.Succs.Contains(fixture.Failure),
                    shape + ": original null failure remains reachable on refusal");
            if (shape is Shape.Protected or Shape.AmbiguousField) continue;
            HMethod body = fixture.Build(); pipeline++;
            List<HExpr> expressions = Expressions(body);
            var calls = expressions.OfType<HCall>().Where(c => c.Method.Address == ReceiverFixture.Target).ToArray();
            Check(calls.Length == 1, shape + ": original managed target remains one call");
            Check(calls[0].ReceiverIndependentTarget == null, shape + ": unused native x0 never grants permission to skip callvirt nullcheck");
            Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Before)) == 1,
                shape + ": prefix effect remains exactly once");
            if (restored)
            {
                Check(body.Problems.Count == 0, shape + ": no recovery gap: " + string.Join(";", body.Problems));
                Check(calls[0].This is HLocal l && ReferenceEquals(l.Type?.Definition, fixture.Owner),
                    shape + ": recovered receiver is the captured owner local");
                Check(!expressions.OfType<HOpaque>().Any(), shape + ": restored path has no opaque/default substitute");
            }
            else
            {
                Check(body.Problems.Any(p => p.StartsWith("unproven instance receiver at ", StringComparison.Ordinal)),
                    shape + ": failed provenance is reported, not quietly cast or accepted");
                Check(calls[0].This is HOpaque { Text: "unproven_receiver", Remark: false },
                    shape + ": wrong state-machine this cannot reach typed owner call");
            }
            if (shape is not (Shape.Captured or Shape.CommutedAddress or Shape.AlreadyCorrect or Shape.CalleeReadsThis or Shape.WrongTransfer or Shape.NoGuard)) continue;
            using var il = new EmittedReceiver(fixture, body); emitted++; runtime += il.Run();
        }
        Console.WriteLine($"STATE_MACHINE_RECEIVER_PASS checks={_checks} normalized_shapes={normalized} hir_pipelines={pipeline} emitted_methods={emitted} runtime_cases={runtime}");
        return 0;
    }

    internal static List<HExpr> Expressions(HMethod method)
    {
        // Use the production visitor, without a friend declaration or a separate recovery oracle.
        Type visitor = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.FinallyFolding", true)!;
        MethodInfo visit = visitor.GetMethod("Visit", BindingFlags.Static | BindingFlags.NonPublic,
            null, [typeof(HStmt), typeof(Action<HExpr>)], null)!;
        var expressions = new List<HExpr>();
        Action<HExpr> add = expressions.Add;
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements)) visit.Invoke(null, [statement, add]);
        return expressions;
    }
}
