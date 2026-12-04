using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Recover;

internal static partial class WholeInterfaceCapturePhiCases
{
    private static (int Positive, int Negative, int Runtime, int ProducerRefusals) RunProtectedCaptures()
    {
        int first = Program.Checks, positive = 0, negative = 0, runtime = 0, producerRefusals = 0;
        foreach (bool extended in new[] { false, true })
        foreach (bool producerInside in new[] { false, true })
        {
            Case c = Prepare(tail: false, extended ? VT.I32 : VT.I64, extended: extended);
            var (caught, gate, handler, region) = ProtectedInterfaceSearchCases.Protect(c.F, producerInside);
            Node[] entryNodes = [.. gate.Nodes], handlerNodes = [.. handler.Nodes];
            string name = "protected-capture-" + (extended ? "i32-zext" : "i64") + "-producer-inside-" + producerInside;
            HMethod body = Positive(name, c, clean: true, expectedBlocks: 4);
            Program.Check(c.F.Function.TryRegions.Single() == region &&
                c.F.Function.TryGates().Single() == (gate, 0) &&
                gate.Succs.SequenceEqual(new[] { handler, c.F.Start }) &&
                gate.Nodes.SequenceEqual(entryNodes) && handler.Nodes.SequenceEqual(handlerNodes) &&
                c.F.Start.Scope == 0 && c.F.Join.Scope == 0 && handler.Scope == 1 &&
                body.TryRegions.Count == 1 && HirCleanup.CheckTryRegions(body) == null,
                name + ": original gate, handler, scope and all original entry/handler nodes survive Apply and DCE");
            // This emits and invokes the actual post-Fold whole HIR, including its
            // real catch. It checks two runtime implementations, Stage failure
            // inside/outside try, Invoke failure and null receiver after Stage.
            runtime += DeclaredInterfaceRuntime.Verify(c.F, body, wholeBody: true,
                catchMethod: caught, producerInsideTry: producerInside);
            positive++;
        }

        // A protected capture cannot erase the original faulting read. When an
        // actual ABI operand or original call still roots it, retain that exact
        // node; an equal-looking reload is never a replacement root.
        foreach (Root root in new[] { Root.Abi, Root.Call })
        {
            Case c = Prepare(tail: false, VT.I64);
            AddEffectSource(c, Effect.Load, root);
            var (_, gate, handler, region) = ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true);
            HMethod body = Positive("protected-original-read-retained-by-" + root, c,
                clean: false, expectedBlocks: 4);
            Program.Check(c.F.Function.TryRegions.Single() == region &&
                gate.Succs.SequenceEqual(new[] { handler, c.F.Start }) &&
                body.TryRegions.Count == 1 && HirCleanup.CheckTryRegions(body) == null,
                "retained original producer keeps its protected handler");
            positive++;
        }
        foreach (Effect effect in Enum.GetValues<Effect>())
        {
            Case c = Prepare(tail: false, VT.I64);
            AddEffectSource(c, effect, Root.None);
            ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true);
            Negative("protected-" + effect + "-loses-last-root", c, effectGuard: true);
            negative++; producerRefusals++;
        }
        {
            Case c = Prepare(tail: false, VT.I64);
            AddEffectSource(c, Effect.Load, Root.DifferentLoad);
            ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true);
            Negative("protected-new-load-is-not-the-original-faulting-producer", c, effectGuard: true);
            negative++; producerRefusals++;
        }
        {
            Case c = Prepare(tail: false, VT.I32, extended: true);
            ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true);
            c.F.Dispatch.In[2] = c.Capture;
            Negative("protected-capture-is-a-real-abi-operand", c);
            negative++;
        }

        const string incomplete = "exception handling not reconstructed: protected capture fixture";
        foreach (bool initiallyComplete in new[] { false, true })
        {
            Case c = Prepare(tail: false, VT.I32, extended: true);
            ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true);
            if (!initiallyComplete) c.F.Function.Problems.Add(incomplete);
            HirBuilder builder = Build(c.F, out HMethod capturedBody);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                "control completeness is separate from exact selected invocation capture");
            if (initiallyComplete) c.F.Function.Problems.Add(incomplete);
            else
            {
                c.F.Function.Problems.Remove(incomplete);
                foreach (string problem in capturedBody.Problems.Where(p =>
                    p.Contains(incomplete, StringComparison.Ordinal)).ToArray())
                    capturedBody.Problems.Remove(problem);
            }
            string before = Snapshot(c.F);
            var result = ObservedFold(c.F, builder);
            Program.Check(result.Changed == 0 && Snapshot(c.F) == before &&
                result.Events.Any(e => e.Phase == "plan" && e.Gate == "join-phi"),
                "protected capture requires both originally captured and current complete control flow");
            negative++;
        }
        foreach (bool changeHandlerIdentity in new[] { false, true })
        {
            Case c = Prepare(tail: false, VT.I32, extended: true);
            var (_, gate, _, region) = ProtectedInterfaceSearchCases.Protect(c.F, producerInsideTry: true);
            HirBuilder builder = Build(c.F, out _);
            Program.Check(builder.TypedInterfaceSearchCollapses.Count == 1,
                "original protected invocation captured before exception-entry mutation");
            if (changeHandlerIdentity) region.Funclet += 4;
            else gate.Succs.Reverse();
            string before = Snapshot(c.F);
            Program.Check(Fold(c.F, builder) == 0 && Snapshot(c.F) == before,
                "changed handler identity or protected-entry edge order invalidates the frozen epoch");
            negative++;
        }
        Console.WriteLine($"PROTECTED_INTERFACE_CAPTURE_PHI_PASS positive={positive} negative={negative} " +
            $"capture_producer_gate_refusals={producerRefusals} whole_emitted_body_runtime={runtime} " +
            $"checks={Program.Checks - first}; actual_game_hits_not_claimed");
        return (positive, negative, runtime, producerRefusals);
    }
}
