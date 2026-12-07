using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Route = Rewind.Analysis.Recover.ManagedValueReadBoundary.CallerInitializationRoute;

// This suite adds only the new cross-block permission and its freshness checks.
// The existing initialization suite retains its own native/metadata/CLR matrix.
internal static class PublicReadInitLinearPrefixCases
{
    private static int _checks;
    private static void Check(bool value, string message)
    { if (!value) throw new InvalidOperationException(message); _checks++; }

    internal static void Run()
    {
        int positive = 0, negative = 0, current = 0;

        // The first graph is the existing complete native caller, without a
        // hand-built replacement body or invented initialization certificate.
        var original = PublicReadClassInitializationCases.New(true, true);
        var originalRead = original.Diamond();
        HEval originalEffect = PublicReadClassInitializationCases.Initialization(original.Body, original);
        HBlock originalOwner = PublicReadClassInitializationCases.Owner(original.Body, originalEffect);
        Check(!ReferenceEquals(originalOwner, originalRead.Guard) &&
              originalRead.Guard.Statements.IndexOf(originalRead.Assign) == 0 &&
              originalOwner.Statements[^1] is HJump nativeJump && ReferenceEquals(nativeJump.Target, originalRead.Guard),
            "the actual native caller has its initializer immediately before the unique read-block jump");
        Route nativeRoute = Route.Capture(original.Body, originalRead.Guard, originalRead.Assign)
            ?? throw new InvalidOperationException("actual native linear initializer route was not captured");
        Check(nativeRoute.Current() && ReferenceEquals(nativeRoute.Statement, originalEffect) &&
              ReferenceEquals(nativeRoute.Block, originalOwner),
            "the ordering certificate binds the original effect and owner");
        Fold(original, originalEffect, originalOwner, [(HJump)originalOwner.Statements[^1]]);
        positive++;

        // One explicit empty jump is a legal HIR representation variation. It
        // does not claim that another native instruction was decoded or run.
        var f = PublicReadClassInitializationCases.New(true, true);
        var read = f.Diamond();
        HEval effect = PublicReadClassInitializationCases.Initialization(f.Body, f);
        HBlock owner = PublicReadClassInitializationCases.Owner(f.Body, effect);
        if (owner.Statements[^1] is not HJump entryJump || !ReferenceEquals(entryJump.Target, read.Guard))
            throw new InvalidOperationException("original explicit initialization edge");
        var middleJump = new HJump(read.Guard);
        var middle = new HBlock { Id = NextId(f.Body), Scope = read.Guard.Scope, Statements = [middleJump] };
        entryJump.Target = middle;
        f.Body.Blocks.Insert(f.Body.Blocks.IndexOf(read.Guard), middle);
        Route route = Route.Capture(f.Body, read.Guard, read.Assign)
            ?? throw new InvalidOperationException("explicit two-jump initializer route was not captured");
        Check(route.Current() && ReferenceEquals(route.Statement, effect) && ReferenceEquals(route.Block, owner),
            "the extra jump keeps exactly the original initializer permission");

        void Reject(string name, Func<Action> mutate, bool routeMustRefuse = true, bool differentCandidate = false)
        {
            Check(route.Current(), name + ": starts with the actual captured route");
            string restored = HirPrinter.Print(f.Body);
            Action undo = mutate();
            try
            {
                Check(!route.Current(), name + ": the prior permission is no longer current");
                var now = f.Diamond();
                Route? fresh = Route.Capture(f.Body, now.Guard, now.Assign);
                Check(routeMustRefuse ? fresh == null : fresh is { } candidate && candidate.Current() &&
                        (!differentCandidate || !ReferenceEquals(candidate.Statement, effect)),
                    name + ": the CFG certificate has the expected, limited authority");
                string before = HirPrinter.Print(f.Body); int notes = f.Body.Notes.Count;
                Check(f.Fold() == 0 && HirPrinter.Print(f.Body) == before && f.Body.Notes.Count == notes,
                    name + ": the real public-boundary consumer refuses without mutating the caller");
                negative++;
            }
            finally { undo(); }
            Check(route.Current() && HirPrinter.Print(f.Body) == restored,
                name + ": restoring the exact original objects restores the original proof");
        }

        Reject("ordinary entrance bypasses initialization", () =>
        {
            HBranch choice = f.Body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>()
                .Single(b => b.Condition is HArg { Index: 2 });
            HBlock old = choice.WhenTrue; choice.WhenTrue = read.Guard;
            return () => choice.WhenTrue = old;
        });
        Reject("intermediate call is an observable effect", () =>
        {
            HEval added = Observe(f, read.Assign);
            middle.Statements.Insert(0, added);
            return () => middle.Statements.Remove(added);
        }, routeMustRefuse: false, differentCandidate: true);
        Reject("jump crosses an exception scope", () =>
        {
            int scope = middle.Scope, blockCount = f.Body.Blocks.Count, localCount = f.Body.Locals.Count;
            var regions = f.Body.TryRegions.ToArray();
            PublicReadClassInitializationCases.Protect(f, middle);
            return () =>
            {
                middle.Scope = scope;
                f.Body.Blocks.RemoveRange(blockCount, f.Body.Blocks.Count - blockCount);
                f.Body.Locals.RemoveRange(localCount, f.Body.Locals.Count - localCount);
                f.Body.TryRegions.Clear();
                foreach (var pair in regions) f.Body.TryRegions.Add(pair.Key, pair.Value);
            };
        });
        Reject("backedge repeats the read without its initializer", () =>
        {
            HBlock old = read.Branch.WhenTrue; read.Branch.WhenTrue = middle;
            return () => read.Branch.WhenTrue = old;
        });
        Reject("another explicit entrance is not a private chain", () =>
        {
            // Even an otherwise unselected block is part of the current owned
            // graph. The certificate may not silently discard its extra edge.
            var added = new HBlock { Id = NextId(f.Body), Scope = middle.Scope, Statements = [new HJump(middle)] };
            f.Body.Blocks.Add(added);
            return () => f.Body.Blocks.Remove(added);
        });
        Reject("ordering alone cannot certify an arbitrary operation as initialization", () =>
        {
            HExpr old = effect.Expression; effect.Expression = Observe(f, read.Assign).Expression;
            return () => effect.Expression = old;
        }, routeMustRefuse: false);
        Reject("an empty owned block has unproved control flow", () =>
        {
            var added = new HBlock { Id = NextId(f.Body), Scope = read.Guard.Scope };
            f.Body.Blocks.Insert(f.Body.Blocks.IndexOf(read.Guard), added);
            return () => f.Body.Blocks.Remove(added);
        });
        Reject("a nonterminal owned block has unproved control flow", () =>
        {
            var added = new HBlock { Id = NextId(f.Body), Scope = read.Guard.Scope,
                Statements = [Observe(f, read.Assign)] };
            f.Body.Blocks.Insert(f.Body.Blocks.IndexOf(read.Guard), added);
            return () => f.Body.Blocks.Remove(added);
        });

        void Stale(string name, Func<Action> mutate)
        {
            Check(route.Current(), name + ": begins with a current real capture");
            string before = HirPrinter.Print(f.Body); Action undo = mutate();
            try
            {
                Check(!route.Current(), name + ": a same-shaped replacement cannot reuse the old object certificate");
                var now = f.Diamond();
                Check(Route.Capture(f.Body, now.Guard, now.Assign)?.Current() == true,
                    name + ": an independent fresh CFG proof remains possible without reviving the old proof");
                current++;
            }
            finally { undo(); }
            Check(route.Current() && HirPrinter.Print(f.Body) == before,
                name + ": restore uses the original identities and current proof");
        }
        Stale("middle jump identity", () =>
        {
            middle.Statements[0] = new HJump(middleJump.Target) { Address = middleJump.Address };
            return () => middle.Statements[0] = middleJump;
        });
        Stale("initializer statement identity", () =>
        {
            int at = owner.Statements.IndexOf(effect);
            owner.Statements[at] = new HEval(effect.Expression) { Address = effect.Address };
            return () => owner.Statements[at] = effect;
        });
        Stale("source assignment identity", () =>
        {
            int at = read.Guard.Statements.IndexOf(read.Assign);
            read.Guard.Statements[at] = new HAssign(read.Assign.Target, read.Assign.Value) { Address = read.Assign.Address };
            return () => read.Guard.Statements[at] = read.Assign;
        });

        Check(route.Current(), "all refused mutations left the original two-jump proof current");
        Fold(f, effect, owner, [entryJump, middleJump]); positive++;
        Check(positive == 2 && negative == 8 && current == 3,
            "the new route/consumer/freshness cases all executed");
        Console.WriteLine($"PUBLIC_READ_INIT_LINEAR_PREFIX_PASS positive={positive} negative={negative} Current={current} native_fixtures=2 representation_variants=1 CLR=0 checks={_checks}");
    }

    private static int NextId(HMethod body) => body.Blocks.Max(b => b.Id) + 1;

    private static HEval Observe(ManagedReadRouteFixture f, HAssign read)
    {
        if (read.Value is not HField { Object: HField { Object: HLocal local } })
            throw new InvalidOperationException("original complete wrapper source field chain");
        return new HEval(new HCall { Method = f.Observe, Arguments = [
            new HAddressOf(new HLocal(local.Variable) { Type = local.Variable.Type })
                { Type = f.Model.Sigs.ByRef(local.Variable.Type) }, new HConst(13, f.Integer)], Type = f.Integer });
    }

    private static void Fold(ManagedReadRouteFixture f, HEval effect, HBlock owner, HJump[] jumps)
    {
        string baseline = HirPrinter.Print(f.Baseline);
        ulong pc = effect.Address; int scope = owner.Scope;
        var links = jumps.Select(j => (Jump: j, Target: j.Target)).ToArray();
        Check(f.Fold() == 1, "the complete actual native reader consumes one current linear initialization route\n" + HirPrinter.Print(f.Body));
        Check(f.Body.Blocks.All(b => !b.Statements.Contains(effect)) &&
              f.Expressions().OfType<HCall>().Count(c => ReferenceEquals(c.Method, f.Completed)) == 1 &&
              !f.Expressions().OfType<HCall>().Any(c => ReferenceEquals(c.Method, f.RuntimeInitialization)),
            "one public call owns the removed original initializer with no duplicate direct effect");
        Check(f.Body.Blocks.SelectMany(b => b.Statements.OfType<HBranch>().Select(s => (Block: b, Statement: s)))
                .Any(p => p.Block.Scope == scope && p.Statement.Address == pc &&
                    p.Statement.Condition is HCall call && ReferenceEquals(call.Method, f.Completed)),
            "the public call retains the original initializer address and exception scope");
        Check(f.Body.Blocks.Contains(owner) && links.All(p => ReferenceEquals(p.Jump.Target, p.Target) &&
                  f.Body.Blocks.Any(b => b.Statements.Contains(p.Jump))) && HirPrinter.Print(f.Baseline) == baseline,
            "consumption keeps the original jump path and never mutates the original cached body");
    }
}
