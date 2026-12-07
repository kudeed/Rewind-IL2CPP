using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

internal static class Program
{
    private static int _positive, _negative, _observer, _traversal, _runtime, _checks;

    internal static void Check(bool condition, string reason)
    {
        _checks++;
        if (!condition) throw new InvalidOperationException(reason);
    }

    private static List<HExpr> Expressions(HMethod body)
    {
        var found = new List<HExpr>();
        Check(InlineProofTraversal.TryVisit(body, found.Add), "accepted graph has a complete expression walk");
        return found;
    }

    private static Fixture Accept(string name, Fixture fixture)
    {
        string before = HirPrinter.Print(fixture.Caller), template = HirPrinter.Print(fixture.TemplateBody);
        Check(!fixture.Fold(ordinaryOnly: true), name + ": ordinary nonvoid route has no result consumer");
        Check(HirPrinter.Print(fixture.Caller) == before, name + ": failed ordinary route is atomic");
        Check(fixture.Fold(), name + ": real MakeFlow / TryFoldFlow / Finish route accepts");
        Check(HirPrinter.Print(fixture.TemplateBody) == template, name + ": original complete callee is unchanged");
        Check(fixture.Events.Any(e => e is { Phase: "projection", Gate: "complete-return-projection" }) &&
            fixture.Events.Any(e => e is { Phase: "consumption", Gate: "accepted" }), name + ": reaches the narrow route");
        List<HExpr> expressions = Expressions(fixture.Caller);
        HCall[] calls = expressions.OfType<HCall>().Where(c => ReferenceEquals(c.Method, fixture.Wrapper)).ToArray();
        Check(calls.Length == 1 && calls[0].Type?.Key == fixture.SiteResult.Key && !calls[0].Type!.IsVoid,
            name + ": original nonvoid target and exact closed result remain");
        Check(calls[0].Arguments.Length == 0 && !calls[0].Virtual &&
            (calls[0].DeclaringType ?? calls[0].Method.DeclaringType.Sig).Key == fixture.SiteOwner.Key,
            name + ": original receiver / generic call contract");
        Check(fixture.Caller.Blocks.SelectMany(b => b.Statements).Any(s => s is HEval e && ReferenceEquals(e.Expression, calls[0])),
            name + ": nonvoid call is evaluated and its result discarded");
        Check(!expressions.OfType<HCall>().Any(c => ReferenceEquals(c.Method, fixture.Consume)) &&
            !expressions.OfType<HField>().Any(f => f.Field == fixture.Source || f.Field == fixture.Token || f.Field == fixture.Result),
            name + ": entire matched private implementation is replaced, not only its call");
        Check(expressions.OfType<HCall>().Count(c => ReferenceEquals(c.Method, fixture.Trail)) == 1,
            name + ": original continuation remains once");
        _positive++;
        return fixture;
    }

    private static void Reject(string name, Action<Fixture> change, Func<Fixture>? make = null, string? gate = null)
    {
        var fixture = make?.Invoke() ?? new Fixture();
        change(fixture);
        string before = HirPrinter.Print(fixture.Caller), template = HirPrinter.Print(fixture.TemplateBody);
        HBlock[] blocks = fixture.Caller.Blocks.ToArray();
        HStmt[][] statements = blocks.Select(b => b.Statements.ToArray()).ToArray();
        Check(!fixture.Fold(), name + ": remains held");
        Check(HirPrinter.Print(fixture.Caller) == before && HirPrinter.Print(fixture.TemplateBody) == template,
            name + ": no partial rewrite or callee mutation");
        Check(fixture.Caller.Blocks.SequenceEqual(blocks) && blocks.Select((b, i) => b.Statements.SequenceEqual(statements[i])).All(x => x),
            name + ": original graph and statement objects remain");
        if (gate != null) Check(fixture.Events.Any(e => e.Gate == gate), name + ": exact rejection gate " + gate);
        _negative++;
    }

    private static HCall Trail(Fixture fixture) => new() { Method = fixture.Trail, Type = fixture.Void };

    private static HArg RuntimeSelector(Fixture fixture, TypeSig type)
    {
        int position = fixture.Caller.Method.Parameters.Length;
        fixture.Caller.Method.Parameters = fixture.Caller.Method.Parameters.Append(
            new ParamDef { Position = position, Name = "route", Type = type }).ToArray();
        return new HArg(position) { Type = type };
    }

    private static void Structural()
    {
        Accept("direct bool return", new Fixture());
        Accept("return-only call temporary", new Fixture(heldReturn: true));
        Accept("closed generic bool", new Fixture(generic: true));
        Accept("closed generic reference", new Fixture(generic: true, reference: true));
        Accept("object-shared generic reference", new Fixture(generic: true, reference: true, sharedReference: true));
        Accept("floating return independent of parameter bank", new Fixture(floating: true));
        Accept("single struct field level", new Fixture(nested: false));

        var renamed = new Fixture(heldReturn: true);
        foreach (HVar variable in renamed.Caller.Locals.Concat(renamed.TemplateBody.Locals)) variable.Name = "arbitrary_" + variable.Index;
        renamed.Caller.Blocks = [renamed.Caller.Blocks[0], renamed.Join, renamed.Nonempty, renamed.Entry, renamed.Empty];
        renamed.TemplateBody.Blocks = [renamed.TemplateEntry, renamed.TemplateNonempty, renamed.TemplateEmpty];
        Accept("local names and non-entry block order", renamed);

        var inverted = new Fixture();
        var branch = (HBranch)inverted.Entry.Statements[^1];
        branch.Condition = new HUnary(HUnaryOp.LogicalNot, branch.Condition) { Type = inverted.Bool };
        (branch.WhenTrue, branch.WhenFalse) = (branch.WhenFalse, branch.WhenTrue);
        Accept("inverted condition and successor order", inverted);

        var aliases = new Fixture(heldReturn: true);
        HVar alias = aliases.Variable(aliases.TemplateBody, "returnAlias", aliases.NativeResult);
        HExpr returned = ((HReturn)aliases.TemplateNonempty.Statements[^1]).Value!;
        aliases.TemplateNonempty.Statements.Insert(1, new HAssign(aliases.L(alias), returned));
        ((HReturn)aliases.TemplateNonempty.Statements[^1]).Value = aliases.L(alias);
        Accept("whole return-only alias chain", aliases);

        var merged = new Fixture();
        HVar result = merged.Variable(merged.TemplateBody, "returnMerge", merged.NativeResult);
        HBlock done = merged.Block(merged.TemplateBody);
        done.Statements.Add(new HReturn(merged.L(result)));
        foreach (HBlock arm in new[] { merged.TemplateEmpty, merged.TemplateNonempty })
        {
            HExpr value = ((HReturn)arm.Statements[^1]).Value!;
            arm.Statements.Clear(); arm.Statements.Add(new HAssign(merged.L(result), value)); arm.Statements.Add(new HJump(done));
        }
        Accept("multiple branch definitions of return-only local", merged);

        var scope = new Fixture();
        foreach (HBlock block in scope.Caller.Blocks) block.Scope = 0;
        HVar exception = scope.Variable(scope.Caller, "caught", scope.Model.Sigs.Primitive(Il2CppTypeEnum.Object));
        HBlock handler = scope.Block(scope.Caller); handler.Scope = 1; handler.Statements.Add(new HThrow(null));
        scope.Caller.TryRegions[0] = new HTryRegion { Index = 0, Entry = scope.Caller.Blocks[0], HandlerEntry = handler, Exception = exception };
        Accept("caller remains in its existing protected scope", scope);
        Check(scope.Caller.TryRegions.Count == 1, "existing caller exception identity stays");

        var sharedEntry = new Fixture();
        HBlock alternate = sharedEntry.Block(sharedEntry.Caller);
        alternate.Statements.Add(new HJump(sharedEntry.Entry));
        sharedEntry.Caller.Blocks[0].Statements[^1] =
            new HBranch(RuntimeSelector(sharedEntry, sharedEntry.Bool), sharedEntry.Entry, alternate);
        Accept("several predecessors enter the complete implementation", sharedEntry);

        var sharedContinuation = new Fixture();
        sharedContinuation.Caller.Blocks[0].Statements[^1] = new HBranch(
            RuntimeSelector(sharedContinuation, sharedContinuation.Bool), sharedContinuation.Entry, sharedContinuation.Join);
        Accept("an independent path reaches only the public continuation", sharedContinuation);

        Reject("missing returned call effect", f => f.Nonempty.Statements.RemoveAt(0));
        Reject("extra call effect", f => f.Nonempty.Statements.Insert(1, new HEval(Trail(f))));
        Reject("call moved before the source condition", f =>
        { f.Nonempty.Statements.RemoveAt(0); f.Entry.Statements.Insert(1, new HEval(f.ActualCall)); });
        Reject("different original call target", f => f.ActualCall.Method = f.Wrapper);
        Reject("different dispatch", f => f.ActualCall.Virtual = false);
        Reject("different token argument", f => f.ActualCall.Arguments = [new HConst((short)17, f.Short)]);
        Reject("extra method generic arguments", f => f.ActualCall.MethodArguments = [f.Bool]);
        Reject("incorrect returned call type", f => f.ActualCall.Type = f.Integer);
        Reject("different closed producer owner", f => f.ActualCall.DeclaringType = f.Model.Sigs.GenericInst(f.Producer, [f.Integer]),
            () => new Fixture(generic: true));
        Reject("result still observed on only one arm", f =>
        {
            HVar value = f.Variable(f.Caller, "used", f.Bool);
            f.Nonempty.Statements[0] = new HAssign(f.L(value), f.ActualCall);
            f.Nonempty.Statements.Insert(1, new HEval(f.L(value)));
        });
        Reject("different continuation", f => f.Empty.Statements.Insert(0, new HEval(Trail(f))));
        Reject("cross protected scope", f => f.Nonempty.Scope = 2);
        Reject("external entry into consumed private locals", f =>
        {
            HBlock prefix = f.Caller.Blocks[0];
            prefix.Statements[^1] = new HBranch(new HConst(true, f.Bool), f.Entry, f.Nonempty);
        }, gate: "discarded-flow-has-external-entry");
        Reject("runtime branch enters a consumed private arm", f =>
        {
            HBlock prefix = f.Caller.Blocks[0];
            // Both runtime paths have a defined receiver. The bypass is a real entry into the
            // consumed implementation, not a literal-false edge or an uninitialized-local case.
            prefix.Statements.Insert(1, new HAssign(f.L(f.ActualSource), f.Read(f.Source, false)));
            prefix.Statements[^1] = new HBranch(RuntimeSelector(f, f.Bool), f.Entry, f.Nonempty);
        }, gate: "discarded-flow-has-external-entry");
        Reject("runtime switch enters a consumed private arm", f =>
        {
            HBlock prefix = f.Caller.Blocks[0];
            prefix.Statements.Insert(1, new HAssign(f.L(f.ActualSource), f.Read(f.Source, false)));
            prefix.Statements[^1] = new HSwitch(RuntimeSelector(f, f.Integer), [f.Entry], f.Nonempty);
        }, gate: "discarded-flow-has-external-entry");
        Reject("actual receiver address escapes", f => f.Join.Statements.Insert(0,
            new HEval(new HAddressOf(f.L(f.Receiver)) { Type = f.Model.Sigs.ByRef(f.SiteOwner) })), gate: "discarded-value-has-observable-read");
        Reject("constructor implicitly takes receiver by reference", f =>
        {
            var constructor = new MethodDef { Name = ".ctor", DeclaringType = f.User, ReturnType = f.Void, Flags = 6,
                Parameters = [new ParamDef { Position = 0, Type = f.Model.Sigs.ByRef(f.SiteOwner) }] };
            f.Join.Statements.Insert(0, new HEval(new HNewObject { Constructor = constructor,
                Arguments = [f.L(f.Receiver)], Type = f.User.Sig }));
        }, gate: "discarded-value-has-observable-read");
        Reject("receiver local type changed", f => f.Receiver.Type = f.SiteProducer);
        Reject("readonly leaf metadata changed", f => f.Result.Attrs = (ushort)(f.Result.Attrs & ~FieldDef.InitOnly), gate: "unproved-return-value-effects");
        Reject("leaf declaration owner changed", f => f.Result.DeclaringType = f.User, gate: "unproved-return-value-effects");
        Reject("leaf metadata type disagrees with original expression", f => f.Result.Type = f.Integer,
            gate: "discarded-value-has-observable-read");
        Reject("reference-object fallback read is not omitted", f =>
        {
            var field = new FieldDef { DeclaringType = f.Producer, Name = "fallback", Type = f.Bool, Attrs = FieldDef.InitOnly | 6 };
            f.Producer.Fields = [field];
            ((HReturn)f.TemplateEmpty.Statements[^1]).Value = new HField { Object = f.L(f.TemplateSource), Field = field, Type = f.Bool };
        }, gate: "unproved-return-value-effects");
        Reject("throwing value operation is not omitted", f =>
            ((HReturn)f.TemplateEmpty.Statements[^1]).Value = new HConv(HConvKind.OvfI1,
                new HConst(1000, f.Integer)) { Type = f.Bool }, gate: "unproved-return-value-effects");
        Reject("method generic arity remains unsupported", f =>
            f.Wrapper.GenericParameters = [new GenericParam { Name = "U", Position = 0, OwnerMethod = f.Wrapper }], gate: "incomplete-original-flow");
        Reject("incomplete recovered callee", f => f.TemplateBody.Problems.Add("missing operation"), gate: "incomplete-original-flow");
        Reject("return local also feeds a side effect", f =>
        {
            HExpr value = ((HReturn)f.TemplateNonempty.Statements[^1]).Value!;
            HCall extra = Trail(f); extra.Arguments = [value];
            f.TemplateNonempty.Statements.Insert(1, new HEval(extra));
        }, () => new Fixture(heldReturn: true), "returned-local-is-observed");

        UsedResultRegression();
    }

    private static void UsedResultRegression()
    {
        var fixture = new Fixture();
        HVar value = fixture.Variable(fixture.Caller, "stillUsed", fixture.Bool);
        fixture.Caller.Method.ReturnType = fixture.Bool;
        fixture.Empty.Statements.Insert(0, new HAssign(fixture.L(value), fixture.Read(fixture.Result, false)));
        fixture.Nonempty.Statements[0] = new HAssign(fixture.L(value), fixture.ActualCall);
        fixture.Join.Statements[^1] = new HReturn(fixture.L(value));
        Check(fixture.Fold(), "ordinary fully consumed result still folds");
        Check(fixture.Events.Count == 0, "ordinary result route never reports a discarded-result acceptance");
        Check(fixture.Caller.Blocks.SelectMany(b => b.Statements).Any(s =>
            s is HAssign { Value: HCall call } && call.Method == fixture.Wrapper), "ordinary result assignment is retained");
        _positive++;
    }

    private static HCachedDelegate Cached(Fixture fixture, HExpr hidden)
    {
        var cache = new HField { Field = fixture.Source, Object = hidden, Type = fixture.SiteProducer };
        return new HCachedDelegate(cache, new HNewObject { Constructor = fixture.Wrapper, Type = fixture.SiteProducer }) { Type = fixture.SiteProducer };
    }

    private static void TraversalCases()
    {
        var sample = new Fixture();
        HExpr address = new HAddressOf(sample.L(sample.Receiver)) { Type = sample.Model.Sigs.ByRef(sample.SiteOwner) };
        HCachedDelegate cached = Cached(sample, address);
        var visited = new List<HExpr>();
        Check(InlineProofTraversal.TryVisit(cached, visited.Add), "closed traversal supports the full known cached-delegate structure");
        Check(visited.Contains(cached.Cache) && visited.Contains(address) && visited.Contains(cached.Creation) &&
            visited.OfType<HLocal>().Any(l => l.Variable == sample.Receiver), "cache receiver and creation are both visited");
        _traversal++;
        Check(!InlineProofTraversal.TryVisit(new UnknownExpression(address), _ => { }), "unknown expression cannot claim complete traversal");
        _traversal++;
        Check(!InlineProofTraversal.TryVisit(new UnknownStatement(address), _ => { }), "unknown statement cannot claim complete traversal");
        _traversal++;
        HExpr cycle = new HUnary(HUnaryOp.Not, new HConst(false, sample.Bool)) { Type = sample.Bool };
        ((HUnary)cycle).Operand = cycle;
        Check(!InlineProofTraversal.TryVisit(cycle, _ => { }), "cyclic expression exhausts the bounded contract");
        _traversal++;

        Reject("returned local hidden in cache receiver", f =>
        {
            HExpr value = ((HReturn)f.TemplateNonempty.Statements[^1]).Value!;
            f.TemplateNonempty.Statements.Insert(1, new HEval(Cached(f, value)));
        }, () => new Fixture(heldReturn: true), "returned-local-is-observed");
        Reject("caller receiver address hidden in cache receiver", f => f.Join.Statements.Insert(0,
            new HEval(Cached(f, new HAddressOf(f.L(f.Receiver)) { Type = f.Model.Sigs.ByRef(f.SiteOwner) }))),
            gate: "discarded-value-has-observable-read");
        Reject("unknown subtree hiding a return-local use", f =>
        {
            HExpr value = ((HReturn)f.TemplateNonempty.Statements[^1]).Value!;
            f.TemplateNonempty.Statements.Insert(1, new HEval(new UnknownExpression(value) { Type = f.Bool }));
        }, () => new Fixture(heldReturn: true), "unsupported-projection-graph");
        Reject("unknown caller subtree hiding an address", f => f.Join.Statements.Insert(0,
            new HEval(new UnknownExpression(new HAddressOf(f.L(f.Receiver))) { Type = f.Bool })), gate: "discarded-value-unknown-graph");
    }

    private static void ObserverCases()
    {
        var oldObserver = InlineFolding.DiscardedResultObserver;
        var oldSelector = InlineFolding.DiscardedResultSelector;
        try
        {
            var unknown = new Fixture(); unknown.Entry.Statements[0].Address = 0;
            Check(unknown.Fold() && unknown.Events.Count == 2 && unknown.Events.All(e => e.Anchor == null), "missing native PC stays explicitly unknown");
            _observer++;
            int callbacks = 0;
            InlineFolding.DiscardedResultObserver = (_, _, _, _, _, _) => callbacks++;
            InlineFolding.DiscardedResultSelector = (_, _) => false;
            Check(new Fixture().Fold(observe: false) && callbacks == 0, "unselected original is not serialized"); _observer++;
            InlineFolding.DiscardedResultSelector = null;
            Check(new Fixture().Fold(observe: false) && callbacks == 0, "missing selector means no payload"); _observer++;
            long failures = InlineFolding.DiscardedResultObservationFailures;
            InlineFolding.DiscardedResultSelector = (_, _) => throw new InvalidOperationException("selector fixture");
            Check(new Fixture().Fold(observe: false) && InlineFolding.DiscardedResultObservationFailures == failures + 2 && callbacks == 0,
                "selector failures are counted and cannot change the fold"); _observer++;
            failures = InlineFolding.DiscardedResultObservationFailures;
            InlineFolding.DiscardedResultSelector = (_, _) => true;
            InlineFolding.DiscardedResultObserver = (_, _, _, _, _, _) => throw new InvalidOperationException("callback fixture");
            Check(new Fixture().Fold(observe: false) && InlineFolding.DiscardedResultObservationFailures == failures + 2,
                "observer failures are counted and cannot change the fold"); _observer++;
            InlineFolding.DiscardedResultObserver = null;
            Check(new Fixture().Fold(observe: false), "no observer keeps the production route identical"); _observer++;
        }
        finally
        {
            InlineFolding.DiscardedResultObserver = oldObserver;
            InlineFolding.DiscardedResultSelector = oldSelector;
        }
        Check(InlineFolding.DiscardedResultObserver == oldObserver && InlineFolding.DiscardedResultSelector == oldSelector,
            "fixture restores both observer hooks");
    }

    private static void RuntimeCases()
    {
        foreach (bool held in new[] { false, true })
        {
            var before = new Fixture(heldReturn: held);
            var after = new Fixture(heldReturn: held);
            Check(after.Fold(), "runtime fixture enters the actual discarded-result route");
            Func<bool, bool, short, bool, string> oldBody = Emitted.Build(before, folded: false);
            Func<bool, bool, short, bool, string> newBody = Emitted.Build(after, folded: true);
            foreach (bool source in new[] { false, true })
                foreach (bool throws in new[] { false, true })
                    foreach (short token in new short[] { -32768, -1, 0, 32767 })
                        foreach (bool fallback in new[] { false, true })
                        {
                            string expected = oldBody(source, throws, token, fallback), actual = newBody(source, throws, token, fallback);
                            Check(expected == actual, "CLR ordered effects / exception / continuation: " + expected + " / " + actual);
                            string events = source ? "consume:" + token + (throws ? "|InvalidOperationException:producer failure" : "|trail|ok") : "trail|ok";
                            Check(actual == events, "both recovered bodies retain the independently specified effect order");
                            _runtime++;
                        }
        }
    }

    private static void Main()
    {
        Structural(); TraversalCases(); ObserverCases(); RuntimeCases(); DiscardedArgumentReadCases.Run(); EligibilityCases.Run();
        Console.WriteLine($"INLINE_NONVOID_DISCARD_PASS positive={_positive} negative={_negative} traversal={_traversal} observer={_observer} runtime={_runtime} checks={_checks}");
    }

    private sealed class UnknownExpression(HExpr child) : HExpr { internal HExpr Child = child; }
    private sealed class UnknownStatement(HExpr child) : HStmt { internal HExpr Child = child; }
}

public static class ProbeRuntime
{
    private static readonly List<string> Events = [];
    public static void Consume(short token) => Events.Add("consume:" + token);
    public static void Trail() => Events.Add("trail");
    internal static void Reset() => Events.Clear();
    internal static string Result(string outcome) => string.Join("|", Events.Append(outcome));
}
