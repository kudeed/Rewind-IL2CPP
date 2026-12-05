using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static class DeclaredInterfacePrimaryInputSavedShapeCases
{
    internal static void Run()
    {
        int checks = Program.Checks, runtime = 0, negatives = 0;
        foreach (bool closed in new[] { false, true })
        {
            var c = new DeclaredInterfacePrimaryInputCases.Case(chain: false, closedGeneric: closed,
                materializedReceiver: true, packedStack: true);
            var observed = new List<(Node Call, string Stage)>();
            var previous = UnusedMethodInfoInput.DiagnosticSink;
            UnusedMethodInfoInput.DiagnosticSink = (_, _, _, call, _, _, _, _, stage) =>
            {
                if (stage.StartsWith("declared-primary/", StringComparison.Ordinal))
                    observed.Add((call, stage));
            };
            try
            {
                var (builder, body) = c.Build();
                HAssign receiverWrite = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Single(s => s.Value is HCall call && ReferenceEquals(call.Method, c.F.Stage));
                Program.Check(receiverWrite.Target is HLocal local &&
                    ReferenceEquals(local.Variable.Type, c.F.Caller.Parameters[0].Type) &&
                    c.F.Dispatch.In.Length == 7 && c.SnapshotPhis.Length == 4 &&
                    c.SnapshotPhis.All(n => n is { Op: Op.Phi, Type: VT.I32 } && n.In.Contains(n)) &&
                    c.PackedSnapshots.All(n => n is { Op: Op.Concat, Type: VT.I64, In.Length: 2 } &&
                        n.In.All(i => c.SnapshotLanes.Contains(i))),
                    "saved-shape bridge has a typed local from a prior actual call and two packed loop-phi stack captures");
                var cfg = new Cfg(c.F.Function);
                Program.Check(c.F.Function.Blocks.SelectMany(b => b.Phis).Where(n =>
                        c.SnapshotPhis.Contains(n) || c.SnapshotLanes.Contains(n) ||
                        c.SnapshotLanes.Any(join => join.In.Contains(n))).All(phi =>
                        phi.Block != null && phi.In.Length == phi.Block.Preds.Count &&
                        phi.In.Select((input, index) => input.Block != null &&
                            cfg.Dominates(input.Block, phi.Block.Preds[index])).All(ok => ok)) &&
                    c.SnapshotPhis.All(phi => phi.Block != null &&
                        !ReferenceEquals(phi.Block, c.F.Header) && !ReferenceEquals(phi.Block, c.F.Join) &&
                        cfg.Dominates(phi.Block, c.F.Start)) &&
                    c.PackedSnapshots.All(value => value.In.All(input => input.Block != null && value.Block != null &&
                        cfg.Dominates(input.Block, value.Block))),
                    "packed snapshot phis have edge-dominating definitions outside the removable search, as in saved block 13");
                string original = c.F.IrSnapshot();
                var proofs = builder.PlanUnusedMethodInfoInputs();
                Program.Check(proofs.Count == 1 && original == c.F.IrSnapshot(),
                    "observing original remember/plan guards neither edits MIR nor bypasses the complete proof");
                Program.Check(observed.Any(x => ReferenceEquals(x.Call, c.F.Dispatch) &&
                        x.Stage == "declared-primary/remember/accepted") &&
                    observed.Any(x => ReferenceEquals(x.Call, c.Hfa.Original.Consumer) &&
                        x.Stage == "declared-primary/plan/accepted"),
                    "passive stages distinguish the actual producer witness from its HFA consumer plan");
                int observedAt = observed.Count;
                Program.Check(builder.PlanUnusedMethodInfoInputs().Count == 1 &&
                    observed.Count == observedAt && observed.Count <= 64 &&
                    observed.Distinct().Count() == observed.Count,
                    "one builder reports each call/stage once under the fixed observation bound");
                Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 1,
                    "the complete saved-shape proof cuts only the unused consumer MethodInfo edge");
                DeadCode.Run(c.F.Function);
                var (typed, _) = c.Build();
                Program.Check(typed.TypedInterfaceSearchCollapses.Count == 1,
                    "ordinary rebuild captures the original class-return interface after the justified edge cut");
                Program.Check(TypedInterfaceSearchCollapse.Fold(c.F.Function, typed.TypedInterfaceSearchCollapses,
                        c.F.Analysis.Klass, c.F.Analysis.Helpers.KindAt) == 1,
                    "ordinary original search folding restores the exact class result after the justified edge cut");
                DeadCode.Run(c.F.Function);
                var (_, after) = c.Build();
                Program.Check(after.Problems.Count == 0 && after.SiteProblems.Count == 0 &&
                    !Program.Expressions(after).OfType<HOpaque>().Any() &&
                    Program.Expressions(after).OfType<HCall>().Count(call => ReferenceEquals(call.Method, c.F.Stage)) == 1 &&
                    Program.Expressions(after).OfType<HCall>().Count(call => ReferenceEquals(call.Method, c.F.Invoke)) == 1,
                    "the rebuilt whole caller retains both actual calls once and contains no fabricated pointer-to-reference cast");
                runtime += DeclaredInterfacePrimaryInputRuntime.Verify(c, after);
            }
            finally { UnusedMethodInfoInput.DiagnosticSink = previous; }
        }

        foreach (var (name, change) in new (string, Action<DeclaredInterfacePrimaryInputCases.Case, HMethod>)[]
        {
            ("packed-lane-width-changed", (c, _) => c.SnapshotLanes[0].Type = VT.I64),
            ("packed-lane-origin-replaced", (c, _) => c.PackedSnapshots[0].In[0] = c.F.Function.Params[1]),
            ("packed-snapshot-slot-reordered", (c, _) => ((CallInfo)c.F.Dispatch.Aux!).Slots[3] = new(ArgSlotKind.Stack, 1)),
            ("prior-call-return-declaration-changed", (c, _) => c.F.Stage.ReturnType = c.F.Long),
            ("prior-call-target-changed", (c, _) => ((CallInfo)c.F.Argument.In[0].Aux!).Target += 4),
            ("materialized-receiver-local-type-changed", (c, body) =>
            {
                HAssign write = body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Single(s => s.Value is HCall call && ReferenceEquals(call.Method, c.F.Stage));
                ((HLocal)write.Target).Variable.Type = c.F.Receiver.Sig;
            }),
        })
        {
            var c = new DeclaredInterfacePrimaryInputCases.Case(chain: false, closedGeneric: true,
                materializedReceiver: true, packedStack: true);
            var (builder, body) = c.Build(); var proofs = builder.PlanUnusedMethodInfoInputs();
            Program.Check(proofs.Count == 1, name + ": exact saved-shape proof captured before mutation");
            change(c, body); string before = c.F.IrSnapshot();
            Program.Check(UnusedMethodInfoInput.Trim(c.F.Function, proofs) == 0 && c.F.IrSnapshot() == before,
                name + ": stale or differently typed physical/context evidence cannot cut an input");
            negatives++;
        }
        Console.WriteLine($"Declared primary saved-shape diagnostics: {Program.Checks - checks} checks, {negatives} negative cases, {runtime} emitted runtime scenarios; no original-game hit claimed.");
    }
}
