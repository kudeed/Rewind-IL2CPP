using System.Collections;
using System.Reflection;
using System.Text.Json.Nodes;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Diagnostics.RuleCoverage;
using Rewind.Model;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

internal static class EligibilityCases
{
    private static int cases, checks;
    private static void Check(bool value, string message)
    { checks++; if (!value) throw new InvalidOperationException("eligibility: " + message); }
    private static Fixture Make() => new(generic: true, nested: false);
    private static InlineFolding Engine(Fixture fixture, bool seedCompleteTemplate = false)
    {
        var pipeline = new MethodPipeline(fixture.Analysis);
        if (seedCompleteTemplate)
        {
            // Transport/unchanged-consumption fixture only. No native eligibility is claimed.
            object template = typeof(InlineFolding).GetMethod("MakeFlow", BindingFlags.Static | BindingFlags.NonPublic)!
                .Invoke(null, [fixture.Wrapper, fixture.TemplateBody]) ?? throw new InvalidOperationException("complete synthetic flow required");
            Type type = template.GetType();
            type.GetField("ClassArguments")!.SetValue(template, new TypeSig[] { fixture.NativeResult });
            type.GetField("SiteArguments")!.SetValue(template, new TypeSig[] { fixture.SiteResult });
            type.GetField("Declaring")!.SetValue(template, fixture.SiteOwner);
            var list = (IList)Activator.CreateInstance(typeof(List<>).MakeGenericType(type))!;
            list.Add(template); pipeline.Kept.Templates[fixture.SiteOwner] = list;
        }
        return new InlineFolding(pipeline, fixture.Analysis);
    }
    private static void ColdAndCache()
    {
        Fixture f = Make(); InlineFolding inline = Engine(f); string original = HirPrinter.Print(f.Caller);
        var events = new List<(MethodDef Caller, InlineEligibilityObservation Value)>();
        InlineFolding.OuterEligibilitySelector = (caller, owner, _) => ReferenceEquals(caller, f.Caller.Method) && ReferenceEquals(owner, f.Owner);
        InlineFolding.OuterEligibilityObserver = (caller, value) => events.Add((caller, value));
        inline.Run(f.Caller);
        Check(events.Any(e => e.Value.Gate == "cache-not-reused") && events.Any(e => e.Value.Gate == "no-usable-instance" && ReferenceEquals(e.Value.Candidate, f.Wrapper)),
            "real Run/Pass/TemplatesOf observes its existing absent instance result");
        Check(events.All(e => ReferenceEquals(e.Caller, f.Caller.Method) && e.Value.SelectedInstance == null), "exact caller and unevaluated instance remain explicit");
        Check(HirPrinter.Print(f.Caller) == original, "observation does not change a refused caller");
        events.Clear(); inline.Run(f.Caller);
        Check(events.Count > 0 && events.All(e => e.Value.Gate == "cache-hit" && e.Value.Candidate == null && e.Value.SelectedInstance == null && e.Value.CompleteTemplateCount == 0),
            "actual cached empty list has no invented candidate/instance/first rejection");
        cases += 2;
    }
    private static void SharedStatement()
    {
        Fixture f = Make();
        var second = new FieldDef { Index = 20, Token = 0x04000201, Name = "otherToken", DeclaringType = f.Owner,
            Type = f.Short, Offset = 40, Attrs = f.Token.Attrs };
        f.Owner.Fields = f.Owner.Fields.Append(second).ToArray();
        HVar sum = f.Variable(f.Caller, "sum", f.Integer);
        var right = new HField { Object = f.L(f.Receiver), Field = second, DeclaringType = f.SiteOwner, Type = f.Short };
        const ulong statementPc = Fixture.Anchor + 0x40;
        f.Entry.Statements.Insert(0, new HAssign(f.L(sum), new HBinary(HBinaryOp.Add, f.Read(f.Token, false), right) { Type = f.Integer }) { Address = statementPc });
        var events = new List<InlineEligibilityObservation>();
        InlineFolding.OuterEligibilitySelector = (caller, owner, _) => ReferenceEquals(caller, f.Caller.Method) && ReferenceEquals(owner, f.Owner);
        InlineFolding.OuterEligibilityObserver = (_, value) => events.Add(value);
        string before = HirPrinter.Print(f.Caller); Engine(f).Run(f.Caller);
        var at = events.Where(e => e.OriginalStatementPc == statementPc).ToArray();
        Check(at.Any(e => ReferenceEquals(e.AnchorMember, f.Token)) && at.Any(e => ReferenceEquals(e.AnchorMember, second)),
            "two actual members of one statement keep distinct identities and share only the statement address");
        Check(HirPrinter.Print(f.Caller) == before, "multi-anchor observation leaves the graph unchanged"); cases++;
        f = Make(); f.Entry.Statements[0].Address = 0; events.Clear();
        InlineFolding.OuterEligibilitySelector = (_, _, _) => true;
        Engine(f).Run(f.Caller);
        Check(events.Any(e => ReferenceEquals(e.AnchorMember, f.Source) && e.OriginalStatementPc == null), "zero statement address is explicit unknown"); cases++;
    }
    private static void PassiveFailures()
    {
        foreach (string mode in new[] { "unselected", "selector-throws", "observer-throws", "no-selector", "no-observer" })
        {
            Fixture f = Make(); int calls = 0; string before = HirPrinter.Print(f.Caller);
            InlineFolding.OuterEligibilitySelector = mode == "no-selector" ? null : (_, _, _) =>
                mode == "selector-throws" ? throw new InvalidOperationException("synthetic selector") : mode != "unselected";
            InlineFolding.OuterEligibilityObserver = mode == "no-observer" ? null : (_, _) =>
            { if (mode == "observer-throws") throw new InvalidOperationException("synthetic observer"); calls++; };
            long failures = InlineFolding.OuterEligibilityObservationFailures;
            Engine(f).Run(f.Caller);
            Check(HirPrinter.Print(f.Caller) == before, mode + " cannot change recovery");
            Check(calls == 0, mode + " has no successful callback");
            Check(mode.EndsWith("throws", StringComparison.Ordinal) ? InlineFolding.OuterEligibilityObservationFailures > failures :
                InlineFolding.OuterEligibilityObservationFailures == failures, mode + " failure count is explicit"); cases++;
        }
    }
    private static void NestedCaller()
    {
        Fixture f = Make(); InlineFolding inline = Engine(f);
        var nestedMethod = new MethodDef { Index = 10, Token = 0x06000201, Name = "Nested", Flags = f.Caller.Method.Flags,
            DeclaringType = f.User, ReturnType = f.Void, Parameters = f.Caller.Method.Parameters };
        var nested = new HMethod { Method = nestedMethod }; HVar receiver = f.Variable(nested, "nestedPacket", f.SiteOwner);
        HVar token = f.Variable(nested, "nestedToken", f.Short); HBlock block = f.Block(nested);
        block.Statements.Add(new HAssign(f.L(receiver), new HArg(0) { Type = f.SiteOwner }) { Address = Fixture.Anchor });
        block.Statements.Add(new HAssign(f.L(token), new HField { Object = f.L(receiver), Field = f.Token, DeclaringType = f.SiteOwner, Type = f.Short }) { Address = Fixture.Anchor + 4 });
        block.Statements.Add(new HReturn(null));
        bool entered = false; int nestedSelections = 0; var callers = new List<MethodDef>();
        InlineFolding.OuterEligibilitySelector = (caller, _, _) =>
        { if (ReferenceEquals(caller, nestedMethod)) nestedSelections++; return ReferenceEquals(caller, f.Caller.Method); };
        InlineFolding.OuterEligibilityObserver = (caller, _) =>
        { callers.Add(caller); if (!entered) { entered = true; inline.Run(nested); } };
        string before = HirPrinter.Print(f.Caller), nestedBefore = HirPrinter.Print(nested);
        inline.Run(f.Caller);
        Check(entered && nestedSelections > 0 && callers.Count > 1 && callers.All(c => ReferenceEquals(c, f.Caller.Method)),
            "nested unselected Run never borrows the outer caller identity and outer context resumes");
        Check(HirPrinter.Print(f.Caller) == before && HirPrinter.Print(nested) == nestedBefore, "nested observation does not mutate either refused body"); cases++;
    }
    private static void AcceptedConsumption()
    {
        Fixture plain = Make(), observed = Make();
        InlineFolding.OuterEligibilitySelector = null; InlineFolding.OuterEligibilityObserver = null;
        Engine(plain, true).Run(plain.Caller);
        var events = new List<InlineEligibilityObservation>();
        InlineFolding.OuterEligibilitySelector = (caller, owner, _) => ReferenceEquals(caller, observed.Caller.Method) && ReferenceEquals(owner, observed.Owner);
        InlineFolding.OuterEligibilityObserver = (_, value) => events.Add(value);
        string template = HirPrinter.Print(observed.TemplateBody); Engine(observed, true).Run(observed.Caller);
        Check(events.Any(e => e.Gate == "route-accepted" && ReferenceEquals(e.Candidate, observed.Wrapper)), "actual cached complete flow reaches existing consumer acceptance");
        Check(HirPrinter.Print(plain.Caller) == HirPrinter.Print(observed.Caller) && HirPrinter.Print(observed.TemplateBody) == template,
            "same complete template/caller outcome with and without observation");
        var expressions = new List<HExpr>(); Check(InlineProofTraversal.TryVisit(observed.Caller, expressions.Add), "complete consumed graph walk");
        Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, observed.Wrapper)) == 1,
            "the existing nonvoid public call remains exactly once"); cases++;
    }
    private static InlineEligibilityObservation Event(Fixture f, ulong? statement, string gate = "cache-hit") => new()
    {
        AnchorMember = f.Source, AnchorOwner = f.Owner, AnchorDeclaring = f.SiteOwner,
        RequestedOwner = f.Owner, RequestedDeclaring = f.SiteOwner, OriginalStatementPc = statement,
        Phase = "cache", Gate = gate, CompleteTemplateCount = 0, CacheHit = true,
    };
    private static void JournalAndLifecycle()
    {
        InlineFolding.OuterEligibilityObserver = null; InlineFolding.OuterEligibilitySelector = null;
        Fixture f = Make(); var methods = new List<MethodDef>(); var targets = new List<RuleCoverageTarget>();
        for (int i = 0; i < 15; i++)
        {
            var method = new MethodDef { Index = 100 + i, Token = (uint)(0x06001001 + i), Name = "Original" + i,
                DeclaringType = f.User, ReturnType = f.Void, Flags = f.Caller.Method.Flags };
            methods.Add(method); ulong start = (ulong)(0x80000 + i * 0x10000);
            targets.Add(new($"{f.User.Assembly.Name}:0x{method.Token:X8}", f.User.Assembly.Name, method.Token, start, start + 0x10000));
        }
        string output = Path.Combine(Path.GetTempPath(), "rewind-inline-eligibility-" + Guid.NewGuid().ToString("N"));
        try
        {
            using var session = new PassiveInlineEligibilitySession(output, targets, targets.Select(t => t.OriginalId), [f.Owner], "synthetic-source", "synthetic-source");
            for (int i = 0; i < targets.Count; i++)
            {
                var target = targets[i]; session.Begin(target, methods[i]);
                Check(InlineFolding.OuterEligibilitySelector!(methods[i], f.Owner, target.NativeAddress), "exact caller/owner selected");
                Check(!InlineFolding.OuterEligibilitySelector!(f.Caller.Method, f.Owner, target.NativeAddress), "nested/different caller is not attributed");
                if (i == 0)
                    for (int n = 0; n < BoundedInlineEligibilityJournal.MaximumSites + 8; n++)
                        InlineFolding.OuterEligibilityObserver!(methods[i], Event(f, target.NativeAddress + (ulong)(n * 4)));
                else if (i == targets.Count - 1)
                {
                    foreach (ulong? pc in new ulong?[] { null, target.NativeAddress, 0x1000, target.NativeAddress + 1 })
                    {
                        Check(InlineFolding.OuterEligibilitySelector!(methods[i], f.Owner, pc), "statement PC provenance never drops a selected event");
                        InlineFolding.OuterEligibilityObserver!(methods[i], Event(f, pc));
                    }
                    InlineFolding.OuterEligibilityObserver!(methods[i], Event(f, target.NativeAddress) with { CompleteTemplateCount = 7 });
                }
                session.End(target);
            }
            session.Finish();
            JsonObject first = session.Journal.MethodRecord(targets[0].OriginalId), last = session.Journal.MethodRecord(targets[^1].OriginalId);
            Check(Count(first, "index_overflow_occurrences") > 0, "first original is deliberately capped");
            Check(Count(last, "index_overflow_occurrences") == 0 && ((JsonArray)last["sites"]!).Count == 4, "last of fifteen retains all four states independently of first-original cap");
            var sites = ((JsonArray)last["sites"]!).Select(n => (JsonObject)n!).ToArray();
            Check(sites.Select(n => n["site"]!["statement_pc_state"]!.GetValue<string>()).ToHashSet().SetEquals(["unknown", "within-original", "outside-original", "unaligned"]),
                "statement provenance is explicit and operation PC remains unobserved");
            Check(sites.All(n => n["site"]!["anchor_operation_pc"] == null), "no statement value is promoted to an operation PC");
            JsonObject repeated = sites.Single(n => Count(n, "observations") == 2);
            Check(Count(repeated["first_facts"], "complete_template_count") == 0 && Count(repeated["latest_facts"], "complete_template_count") == 7,
                "retained stable key preserves first and latest scalar results");
            Check(session.LastReceipt!["lifecycle_paired_once"]!.GetValue<bool>() && session.LastReceipt["hook_restoration"]!["hooks_restored"]!.GetValue<bool>(),
                "same-thread lifecycle and both exact null hook values restored");
            Check(Count(session.LastReceipt, "observer_error_count") == 0 && Count(session.LastReceipt, "producer_failures") == 0,
                "outside/unaligned statement values are observations, not hook errors"); cases += 3;
        }
        finally { if (Directory.Exists(output)) Directory.Delete(output, true); }
    }
    internal static void Run()
    {
        var observer = InlineFolding.OuterEligibilityObserver; var selector = InlineFolding.OuterEligibilitySelector;
        try { ColdAndCache(); SharedStatement(); PassiveFailures(); NestedCaller(); AcceptedConsumption(); JournalAndLifecycle(); }
        finally { InlineFolding.OuterEligibilityObserver = observer; InlineFolding.OuterEligibilitySelector = selector; }
        Check(ReferenceEquals(InlineFolding.OuterEligibilityObserver, observer) && ReferenceEquals(InlineFolding.OuterEligibilitySelector, selector), "outer harness hooks restored exactly");
        Console.WriteLine($"INLINE_OUTER_ELIGIBILITY_PASS cases={cases} checks={checks}");
    }
}
