using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Proof = Rewind.Analysis.Recover.ManagedValueReadBoundary.DirectInitializationProof;

// The inner status getter and the outer completed getter are both complete
// original native methods. The caller's native BL invokes the status getter;
// no successful HCall target or Fresh predicate is supplied by this fixture.
internal static class PublicReadDirectInitializationCases
{
    private static int _checks;
    private static void Check(bool value, string message)
    { if (!value) throw new InvalidOperationException(message); _checks++; }
    private sealed record Site(HBlock Block, HBranch Branch, HCompare Test, HCall Call,
        HField Field, HLocal Local);

    internal static void Run()
    {
        int positive = 0, negative = 0, current = 0, runtime = 0;
        foreach (bool wide in new[] { false, true })
        foreach (bool reverse in new[] { false, true })
        {
            var f = New(wide, reverse);
            Site site = Read(f);
            HMethod statusCore = f.StatusGetterBody ?? throw new InvalidOperationException("original status body missing");
            Check(ManagedValueReadBoundaryProof.Match(statusCore,
                    null, f.SourceField, f.TokenField, ManagedValueReadBoundaryProof.Kind.Status, out MethodDef? dispatch) &&
                ReferenceEquals(dispatch, f.InterfaceStatus) &&
                UnusedMethodInfoInput.CaptureReadBoundaryNative(f.Analysis, f.StatusGetter!)?.Invoke() == true &&
                Initializations(statusCore, f).Length == 0 && Initializations(f.CompletedBody, f).Length == 1,
                "the original status body has no initialization; the complete public completed reader owns exactly one");
            Check(!ManagedValueReadInitialization.Same(null, CompletedInitialization(f)),
                "the original Same contract still rejects missing initialization without a caller prefix");
            Proof proof = Capture(f, site);
            HEval effect = PublicReadClassInitializationCases.Initialization(f.Body, f);
            Check(ReferenceEquals(proof.Initializer, effect) && proof.Current() &&
                effect.Address == f.Native.CallerLabels["class-init-call"],
                "the new permission owns the caller's original initialization BL, independently of the status call");
            Fold(f, site, proof);
            runtime += ManagedReadRouteRuntime.CompareInitialization(f, f.Baseline, f.Body);
            positive++;
        }

        // This is the old Same route, with an initializer inside each reader.
        // It must not consume an unrelated caller effect or enter the new path.
        var same = New(true, false, statusInitialization: true);
        Site sameSite = Read(same);
        Check(Initializations(same.Body, same).Length == 0 &&
            Initializations(same.StatusGetterBody!, same).Length == 1 &&
            Initializations(same.CompletedBody, same).Length == 1 &&
            same.Boundary.CaptureDirectInitialization(same.Body, sameSite.Block, sameSite.Branch) == null,
            "equal complete initialization contracts use the unchanged Same path without a caller-prefix license");
        string sameBaseline = HirPrinter.Print(same.Baseline);
        Check(same.Fold() == 1 && Calls(same, same.Completed) == 1 && Calls(same, same.StatusGetter!) == 0 &&
            Initializations(same.Body, same).Length == 0 && !PrivateReads(same) &&
            HirPrinter.Print(same.Baseline) == sameBaseline,
            "the old Same consumer restores exactly the original completed getter and keeps the baseline immutable");
        runtime += ManagedReadRouteRuntime.CompareInitialization(same, same.Baseline, same.Body);
        positive++;

        // Reuse one actual native caller for all reversible evidence mutations.
        // A rejected mutation must not change its graph, notes, or PutBack set.
        var held = New(true, false);
        int representationSplits = SeparatePrefix(held);
        Site h = Read(held);
        Proof original = Capture(held, h);
        HEval initializer = original.Initializer;
        HBlock initializerOwner = PublicReadClassInitializationCases.Owner(held.Body, initializer);
        HCall initializerCall = (HCall)initializer.Expression;
        HTypeExpr initializedType = (HTypeExpr)initializerCall.Arguments.Single();

        void Reject(string name, Func<Action> change)
        {
            Check(original.Current(), name + ": starts from the original complete permission");
            string restored = HirPrinter.Print(held.Body);
            Action undo = change();
            try
            {
                string before = HirPrinter.Print(held.Body); int notes = held.Body.Notes.Count;
                MethodDef[] putBack = held.Body.PutBack?.ToArray() ?? [];
                Check(!original.Current() && !original.TryApply(), name + ": stale evidence cannot mutate the caller");
                Check(held.Boundary.CaptureDirectInitialization(held.Body, h.Block, h.Branch) == null &&
                    held.Fold() == 0 && HirPrinter.Print(held.Body) == before && held.Body.Notes.Count == notes &&
                    (held.Body.PutBack?.ToArray() ?? []).SequenceEqual(putBack),
                    name + ": the complete consumer remains held without graph, note, or restoration changes");
                negative++;
            }
            finally { undo(); }
            Check(original.Current() && HirPrinter.Print(held.Body) == restored,
                name + ": restoring the original dependencies restores the original permission");
        }

        Reject("missing original caller initializer", () =>
        {
            int at = initializerOwner.Statements.IndexOf(initializer); initializerOwner.Statements.RemoveAt(at);
            return () => initializerOwner.Statements.Insert(at, initializer);
        });
        Reject("different initialized class", () =>
        {
            TypeSig old = initializedType.Target; initializedType.Target = held.Value.Sig;
            return () => initializedType.Target = old;
        });
        Reject("duplicate original initialization PC", () =>
        {
            var added = new HEval(initializer.Expression) { Address = initializer.Address };
            int at = initializerOwner.Statements.IndexOf(initializer); initializerOwner.Statements.Insert(at, added);
            return () => initializerOwner.Statements.Remove(added);
        });
        Reject("intervening observable call", () =>
        {
            HEval added = Observe(held, h.Local); int at = h.Block.Statements.IndexOf(h.Branch);
            h.Block.Statements.Insert(at, added); return () => h.Block.Statements.Remove(added);
        });
        Reject("ordinary entry bypasses initialization", () =>
        {
            HBranch choice = held.Body.Blocks.SelectMany(b => b.Statements).OfType<HBranch>()
                .Single(b => b.Condition is HArg { Index: 2 });
            HBlock old = choice.WhenTrue; choice.WhenTrue = h.Block;
            return () => choice.WhenTrue = old;
        });
        Reject("different exception scope", () =>
        {
            int scope = h.Block.Scope, blockCount = held.Body.Blocks.Count, localCount = held.Body.Locals.Count;
            var regions = held.Body.TryRegions.ToArray();
            PublicReadClassInitializationCases.Protect(held, h.Block);
            return () =>
            {
                h.Block.Scope = scope;
                held.Body.Blocks.RemoveRange(blockCount, held.Body.Blocks.Count - blockCount);
                held.Body.Locals.RemoveRange(localCount, held.Body.Locals.Count - localCount);
                held.Body.TryRegions.Clear();
                foreach (var entry in regions) held.Body.TryRegions.Add(entry.Key, entry.Value);
            };
        });
        Reject("unexpected status argument", () =>
        {
            HExpr[] old = h.Call.Arguments; h.Call.Arguments = [new HConst(0, held.Integer)];
            return () => h.Call.Arguments = old;
        });
        Reject("comparison against a nonzero value", () =>
        {
            HExpr old = h.Test.Right; h.Test.Right = new HConst(1, old.Type);
            return () => h.Test.Right = old;
        });
        Reject("different original wrapper field", () =>
        {
            FieldDef old = h.Field.Field; h.Field.Field = held.SourceField;
            return () => h.Field.Field = old;
        });
        Reject("unproved owned fallthrough", () =>
        {
            var added = new HBlock { Id = held.Body.Blocks.Max(b => b.Id) + 1, Scope = h.Block.Scope };
            held.Body.Blocks.Insert(held.Body.Blocks.IndexOf(h.Block), added);
            return () => held.Body.Blocks.Remove(added);
        });
        Reject("backedge bypasses the original initializer", () =>
        {
            HBlock old = h.Branch.WhenTrue; h.Branch.WhenTrue = h.Block;
            return () => h.Branch.WhenTrue = old;
        });
        Reject("nested comparison has no whole-statement prefix permission", () =>
        {
            HExpr old = h.Branch.Condition;
            h.Branch.Condition = new HUnary(HUnaryOp.LogicalNot, old) { Type = old.Type };
            return () => h.Branch.Condition = old;
        });
        Reject("virtual status dispatch is outside the complete original getter", () =>
        {
            bool old = h.Call.Virtual; h.Call.Virtual = true; return () => h.Call.Virtual = old;
        });
        Reject("initializer no longer names its original BL PC", () =>
        {
            ulong old = initializer.Address; initializer.Address += 4; return () => initializer.Address = old;
        });
        Reject("original caller initialization BL changed", () =>
        {
            ulong pc = initializer.Address; uint word = OriginalWord(held, pc); held.Native.Word(pc, 0xD503201F);
            return () => held.Native.Word(pc, word);
        });
        Reject("completed reader initialized class changed", () =>
        {
            var token = (HTypeExpr)((HCall)PublicReadClassInitializationCases.Initialization(held.CompletedBody, held).Expression)
                .Arguments.Single();
            TypeSig old = token.Target; token.Target = held.Value.Sig; return () => token.Target = old;
        });
        Reject("original status declaration is no longer public", () =>
        {
            MethodDef method = held.StatusGetter!; ushort old = method.Flags;
            method.Flags = (ushort)((old & ~MethodDef.AccessMask) | 1); return () => method.Flags = old;
        });
        Reject("original readonly field declaration changed", () =>
        {
            ushort old = held.Task.Attrs; held.Task.Attrs = (ushort)(old & ~FieldDef.InitOnly);
            return () => held.Task.Attrs = old;
        });

        void Stale(string name, Func<Action> change)
        {
            Check(original.Current(), name + ": begins with current original objects");
            string restored = HirPrinter.Print(held.Body); Action undo = change();
            try
            {
                string before = HirPrinter.Print(held.Body); int notes = held.Body.Notes.Count;
                Check(!original.Current() && !original.TryApply() && HirPrinter.Print(held.Body) == before &&
                    held.Body.Notes.Count == notes, name + ": a changed representation cannot reuse the captured license");
                current++;
            }
            finally { undo(); }
            Check(original.Current() && HirPrinter.Print(held.Body) == restored,
                name + ": exact restoration revives the original permission");
        }
        Stale("status argument container", () =>
        { HExpr[] old = h.Call.Arguments; h.Call.Arguments = new HExpr[0]; return () => h.Call.Arguments = old; });
        Stale("status method-argument container", () =>
        { TypeSig[] old = h.Call.MethodArguments; h.Call.MethodArguments = new TypeSig[0]; return () => h.Call.MethodArguments = old; });
        Stale("same-valued zero expression", () =>
        { HExpr old = h.Test.Right; h.Test.Right = HirCopy.Of(old); return () => h.Test.Right = old; });
        Stale("same-shaped receiver expression", () =>
        { HExpr? old = h.Call.This; h.Call.This = HirCopy.Of(old!); return () => h.Call.This = old; });
        Stale("comparison polarity", () =>
        { HCompareOp old = h.Test.Op; h.Test.Op = old == HCompareOp.Eq ? HCompareOp.Ne : HCompareOp.Eq; return () => h.Test.Op = old; });
        Stale("original branch target identity", () =>
        {
            HBlock yes = h.Branch.WhenTrue, no = h.Branch.WhenFalse;
            h.Branch.WhenTrue = no; h.Branch.WhenFalse = yes;
            return () => { h.Branch.WhenTrue = yes; h.Branch.WhenFalse = no; };
        });
        Stale("initializer expression identity", () =>
        { HExpr old = initializer.Expression; initializer.Expression = HirCopy.Of(old); return () => initializer.Expression = old; });
        Stale("initializer statement identity", () =>
        {
            int at = initializerOwner.Statements.IndexOf(initializer);
            initializerOwner.Statements[at] = new HEval(initializer.Expression) { Address = initializer.Address };
            return () => initializerOwner.Statements[at] = initializer;
        });
        Fold(held, h, original);
        Check(positive == 5 && negative == 18 && current == 8 && runtime == 90,
            "all native compositions, the unchanged Same control, refusals, freshness mutations, and CLR comparisons completed");
        Console.WriteLine($"PUBLIC_READ_DIRECT_INITIALIZATION_PASS positive={positive} native_compositions=4 same_contract_controls=1 negative={negative} Current={current} restored_current_consumptions=1 native_fixtures=6 representation_splits={representationSplits} CLR={runtime} calls={runtime * 4} checks={_checks} original_methods=0");
    }

    private static ManagedReadRouteFixture New(bool wide, bool reverse, bool statusInitialization = false) =>
        new(true, wideCount: wide, reverse: reverse, classInitialization: true,
            directStatus: true, statusInitialization: statusInitialization);
    private static int SeparatePrefix(ManagedReadRouteFixture f)
    {
        Site site = Read(f);
        HEval effect = PublicReadClassInitializationCases.Initialization(f.Body, f);
        HBlock owner = PublicReadClassInitializationCases.Owner(f.Body, effect);
        if (!ReferenceEquals(owner, site.Block)) return 0;
        // Only the refusal/freshness fixture needs a guaranteed private read
        // block for a genuine bypass. This optional explicit-goto representation
        // keeps the original expressions, statements, native PCs, and order; it
        // is not counted as another decoded native layout or a CLR comparison.
        Check(owner.Statements is [.., HEval adjacent, HBranch last] &&
            ReferenceEquals(adjacent, effect) && ReferenceEquals(last, site.Branch),
            "the same-block original has an immediately adjacent initializer");
        var read = new HBlock { Id = f.Body.Blocks.Max(b => b.Id) + 1, Scope = owner.Scope,
            Statements = [site.Branch] };
        owner.Statements.Remove(site.Branch); owner.Statements.Add(new HJump(read));
        f.Body.Blocks.Insert(f.Body.Blocks.IndexOf(owner) + 1, read);
        return 1;
    }
    private static Site Read(ManagedReadRouteFixture f)
    {
        var candidates = f.Body.Blocks.SelectMany(block => block.Statements.OfType<HBranch>()
            .Select(branch => (Block: block, Branch: branch))).Where(p => p.Branch.Condition is HCompare
                { Op: HCompareOp.Eq or HCompareOp.Ne, Left: HCall call } && ReferenceEquals(call.Method, f.StatusGetter)).ToArray();
        Check(candidates.Length == 1, "the real native caller exposes one whole direct status comparison\n" + HirPrinter.Print(f.Body));
        var chosen = candidates.Single(); var test = (HCompare)chosen.Branch.Condition; var call = (HCall)test.Left;
        Check(ManagedValueReadBoundaryProof.Zero(test.Right) && call.This is HField { Object: HLocal } field &&
            ReferenceEquals(field.Field, f.Task), "the actual comparison uses zero and the exact original wrapper field");
        var value = (HField)call.This!;
        return new(chosen.Block, chosen.Branch, test, call, value, (HLocal)value.Object!);
    }
    private static Proof Capture(ManagedReadRouteFixture f, Site site) =>
        f.Boundary.CaptureDirectInitialization(f.Body, site.Block, site.Branch)
        ?? throw new InvalidOperationException("complete original direct status/caller initialization composition was held\n" + HirPrinter.Print(f.Body));
    private static HEval[] Initializations(HMethod body, ManagedReadRouteFixture f) => body.Blocks.SelectMany(b => b.Statements)
        .OfType<HEval>().Where(e => e.Expression is HCall call && ReferenceEquals(call.Method, f.RuntimeInitialization)).ToArray();
    private static int Calls(ManagedReadRouteFixture f, MethodDef target) =>
        f.Expressions().OfType<HCall>().Count(c => ReferenceEquals(c.Method, target));
    private static bool PrivateReads(ManagedReadRouteFixture f) => f.Expressions().OfType<HField>()
        .Any(h => ReferenceEquals(h.Field, f.Task) || ReferenceEquals(h.Field, f.SourceField) || ReferenceEquals(h.Field, f.TokenField));
    private static HEval Observe(ManagedReadRouteFixture f, HLocal local) => new(new HCall { Method = f.Observe,
        Arguments = [new HAddressOf(new HLocal(local.Variable) { Type = local.Variable.Type })
            { Type = f.Model.Sigs.ByRef(local.Variable.Type) }, new HConst(13, f.Integer)], Type = f.Integer });

    private static ManagedValueReadInitialization CompletedInitialization(ManagedReadRouteFixture f)
    {
        const System.Reflection.BindingFlags flags = System.Reflection.BindingFlags.Instance |
            System.Reflection.BindingFlags.NonPublic | System.Reflection.BindingFlags.Public;
        object contract = f.CaptureContract();
        object completed = contract.GetType().GetField("Completed", flags)!.GetValue(contract)!;
        return (ManagedValueReadInitialization)(completed.GetType().GetField("Initialization", flags)!.GetValue(completed)
            ?? throw new InvalidOperationException("complete initialized reader proof missing"));
    }
    private static uint OriginalWord(ManagedReadRouteFixture f, ulong pc)
    {
        using var pin = System.Text.Json.JsonDocument.Parse(f.Native.OriginalNativePins);
        return Convert.ToUInt32(pin.RootElement.GetProperty("methods").EnumerateArray()
            .SelectMany(m => m.GetProperty("words").EnumerateArray())
            .Single(w => Convert.ToUInt64(w.GetProperty("pc").GetString()![2..], 16) == pc)
            .GetProperty("word").GetString()![2..], 16);
    }
    private static void Fold(ManagedReadRouteFixture f, Site site, Proof proof)
    {
        string baseline = HirPrinter.Print(f.Baseline);
        var statements = f.Body.Blocks.Select(b => (Block: b, Statements: b.Statements.ToArray())).ToArray();
        HBlock yes = site.Branch.WhenTrue, no = site.Branch.WhenFalse;
        ulong pc = proof.Initializer.Address; int scope = site.Block.Scope;
        Check(Calls(f, f.Observe) == 1 && proof.Current(), "the original producer runs once before the current prefix");
        Check(f.Fold() == 1 && Calls(f, f.Completed) == 1 && Calls(f, f.StatusGetter!) == 0 &&
            Initializations(f.Body, f).Length == 0 && !PrivateReads(f),
            "the full consumer combines one caller initializer with the original public completion boundary\n" + HirPrinter.Print(f.Body));
        Check(ReferenceEquals(site.Branch.WhenTrue, yes) && ReferenceEquals(site.Branch.WhenFalse, no) &&
            site.Branch.Address == pc && site.Block.Scope == scope && Calls(f, f.Observe) == 1 &&
            statements.All(p => f.Body.Blocks.Contains(p.Block) && p.Block.Statements.SequenceEqual(
                p.Statements.Where(s => !ReferenceEquals(s, proof.Initializer)))) &&
            HirPrinter.Print(f.Baseline) == baseline,
            "original copies, pending/resume effects, jumps, branch, EH scope, and producer survive; only the exact initializer is consumed");
        Check(!proof.Current() && !proof.TryApply() && f.Fold() == 0,
            "a consumed one-to-one initialization certificate cannot authorize a second rewrite");
    }
}
