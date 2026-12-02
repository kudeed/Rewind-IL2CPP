using System.Reflection;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Recover;
using Rewind.Model;
using Rewind.Runtime;

// A class load is shared SSA metadata. A successful consumer must not change what
// an unsuccessful consumer keeps, in either native call order.
internal static partial class ExactArrayKlassCases
{
    private static List<HOpaque> Fallbacks(Probe probe) =>
        probe.Checked.Statements.OfType<HAssign>()
            .Select(s => s.Value).OfType<HOpaque>()
            .Where(o => o.Text == "ManagedClassIsInst").ToList();

    private static void EmitNativeConsumer(Probe probe, Node call)
    {
        string native = probe.NativeSnapshot();
        Invoke(probe.Builder, "EmitCall", call, false);
        Check(native == probe.NativeSnapshot(), "consumer attempt retains the original native call/guard graph");
        Check(!probe.Sem.TryGetValue(probe.Element, out Sem? semantic) || semantic is not SKlass,
            "successful or rejected consumer never publishes its array element candidate as global SKlass");
    }

    private static bool SameFallbackOperand(HExpr actual, HExpr baseline)
    {
        if (actual.Type?.Key != baseline.Type?.Key) return false;
        if (actual is HOpaque a && baseline is HOpaque b)
            return a.Text == b.Text && a.Problem == b.Problem && a.Remark == b.Remark &&
                a.Operands.Length == b.Operands.Length &&
                a.Operands.Zip(b.Operands).All(p => SameFallbackOperand(p.First, p.Second));
        return HirCleanup.Same(actual, baseline);
    }

    private static void SameFallback(HOpaque actual, HOpaque baseline, string message)
    {
        Check(actual.Text == baseline.Text && actual.Type?.Key == baseline.Type?.Key &&
            actual.Operands.Length == baseline.Operands.Length &&
            actual.Operands.Zip(baseline.Operands).All(p => SameFallbackOperand(p.First, p.Second)),
            message);
    }

    private static List<string> AddConsumerCases(Fixture f)
    {
        var names = new List<string>();
        foreach (bool rejectFirst in new[] { false, true })
        {
            string name = rejectFirst ? "SharedRejectThenAccept" : "SharedAcceptThenReject";
            var probe = new Probe(f, f.ObjectType, name, sharedConsumers: true, rejectFirst: rejectFirst);
            Check(probe.OtherTest != null && ReferenceEquals(probe.Test.In[1], probe.OtherTest.In[1]),
                "two real native calls share the exact same class-load node");
            Check(probe.Resolve()?.Key == f.ObjectType.Key &&
                !probe.Sem.ContainsKey(probe.Element),
                "local metadata candidate does not seed the semantic cache");
            EmitNativeConsumer(probe, probe.Test);
            EmitNativeConsumer(probe, probe.OtherTest!);
            Check(probe.Checked.Statements.OfType<HAssign>().Count(s =>
                    s.Value is HTypeExpr { Op: HTypeOp.IsInst }) == 1 &&
                Fallbacks(probe).Count == 1,
                "one shared consumer is accepted and the other original call remains opaque");
            Check(probe.Hir.Problems.All(p => !p.Contains("Klass value used as data", StringComparison.Ordinal)) &&
                probe.Hir.SiteProblems.All(p => !p.Contains("Klass value used as data", StringComparison.Ordinal)),
                "rejected shared consumer introduces no class-metadata-as-data diagnostic");

            // A disabled exact candidate supplies the original fallback control.
            // AddressTaken changes only proof eligibility; all native inputs and
            // the actual retained allocation remain present.
            var control = new Probe(f, f.ObjectType, sharedConsumers: true, rejectFirst: rejectFirst);
            control.ArrayVariable.AddressTaken = true;
            Node rejected = rejectFirst ? control.Test : control.OtherTest!;
            EmitNativeConsumer(control, rejected);
            SameFallback(Fallbacks(probe).Single(), Fallbacks(control).Single(),
                "shared refusal keeps exactly the original fallback operands and result type");
            Check(probe.Hir.Problems.SequenceEqual(control.Hir.Problems) &&
                probe.Hir.SiteProblems.SequenceEqual(control.Hir.SiteProblems),
                "accepted neighbor does not change the rejected consumer's diagnostic content/count");

            HExpr first = ((SVal)probe.Sem[probe.Result]).Expr;
            HExpr second = ((SVal)probe.Sem[probe.OtherResult!]).Expr;
            HExpr Failed(HExpr value) => new HCompare(HCompareOp.Eq, value,
                value.Type?.Key == f.ObjectType.Key
                    ? new HConst(null, f.ObjectType)
                    : new HConst(0L, f.Model.Sigs.Primitive(Il2CppTypeEnum.I8)))
                { Type = f.BoolType };
            probe.Checked.Statements.Add(new HBranch(
                new HBinary(HBinaryOp.Or, Failed(first), Failed(second)) { Type = f.BoolType },
                probe.Failure, probe.Success) { Address = probe.Guard.Addr });
            probe.Success.Statements.Add(new HReturn(new HArg(0) { Type = f.ObjectType }));
            probe.Failure.Statements.Add(new HReturn(new HConst(null, f.ObjectType)));
            f.Emit(probe);
            names.Add(name);
        }

        // The actual interface/COM gate remains a refusal for Object-valued
        // sources. Both calls must retain the same pre-existing native marker.
        var allRejected = new Probe(f, f.Interface.Sig, sharedConsumers: true, sameSource: true);
        var originalFallback = new Probe(f, f.Interface.Sig, sharedConsumers: true, sameSource: true);
        originalFallback.ArrayVariable.AddressTaken = true;
        EmitNativeConsumer(allRejected, allRejected.Test);
        EmitNativeConsumer(allRejected, allRejected.OtherTest!);
        EmitNativeConsumer(originalFallback, originalFallback.Test);
        EmitNativeConsumer(originalFallback, originalFallback.OtherTest!);
        Check(allRejected.Checked.Statements.OfType<HAssign>().All(s => s.Value is not HTypeExpr) &&
            Fallbacks(allRejected).Count == 2 && Fallbacks(originalFallback).Count == 2,
            "all-rejected interface consumers do not gain an isinst or lose a native call");
        foreach (var pair in Fallbacks(allRejected).Zip(Fallbacks(originalFallback)))
            SameFallback(pair.First, pair.Second, "all-rejected consumer preserves the original native expression");
        Check(allRejected.Hir.Problems.SequenceEqual(originalFallback.Hir.Problems) &&
            allRejected.Hir.SiteProblems.SequenceEqual(originalFallback.Hir.SiteProblems) &&
            allRejected.Hir.Problems.All(p => !p.Contains("Klass value used as data", StringComparison.Ordinal)),
            "all-rejected interface attempts add no class-metadata diagnostics");

        // A source which is itself metadata is not a managed reference candidate.
        // Its existing fallback diagnostic must occur once, with no new target
        // metadata operand and no speculative duplicate of the source diagnostic.
        var metadataSource = new Probe(f, f.ObjectType);
        var metadataControl = new Probe(f, f.ObjectType);
        metadataSource.Sem[metadataSource.Source] = new SKlass(f.Target.Sig);
        metadataControl.Sem[metadataControl.Source] = new SKlass(f.Target.Sig);
        metadataControl.ArrayVariable.AddressTaken = true;
        EmitNativeConsumer(metadataSource, metadataSource.Test);
        EmitNativeConsumer(metadataControl, metadataControl.Test);
        SameFallback(Fallbacks(metadataSource).Single(), Fallbacks(metadataControl).Single(),
            "metadata source refusal retains its original expression");
        Check(metadataSource.Hir.Problems.SequenceEqual(metadataControl.Hir.Problems) &&
            metadataSource.Hir.SiteProblems.SequenceEqual(metadataControl.Hir.SiteProblems),
            "metadata source receives no additional speculative diagnostic");

        var ordinaryMetadata = new Probe(f, f.ObjectType);
        ordinaryMetadata.Element.Op = Op.SlotValue;
        var originalClass = new SKlass(f.Target.Sig);
        ordinaryMetadata.Sem[ordinaryMetadata.Element] = originalClass;
        int beforeProblems = ordinaryMetadata.Hir.Problems.Count;
        int beforeSites = ordinaryMetadata.Hir.SiteProblems.Count;
        int beforeSemantics = ordinaryMetadata.Sem.Count;
        Check(ordinaryMetadata.Resolve() == null &&
            ReferenceEquals(ordinaryMetadata.Sem[ordinaryMetadata.Element], originalClass) &&
            ordinaryMetadata.Sem.Count == beforeSemantics &&
            ordinaryMetadata.Hir.Problems.Count == beforeProblems &&
            ordinaryMetadata.Hir.SiteProblems.Count == beforeSites,
            "ordinary metadata input is rejected before any evaluator/provenance mutation");
        return names;
    }

    private static void CheckConsumerRuntime(Type host, object input, IEnumerable<string> names)
    {
        foreach (string name in names)
        {
            MethodInfo method = host.GetMethod(name)!;
            try { method.Invoke(null, [input, 1]); throw new Exception("original rejected helper was erased"); }
            catch (TargetInvocationException ex) when (ex.InnerException is NotSupportedException missing)
            {
                Check(missing.Message.Contains("ManagedClassIsInst", StringComparison.Ordinal) &&
                    !missing.Message.Contains("__klass", StringComparison.Ordinal),
                    "runtime stops at the original rejected helper, not at synthetic class metadata");
                _runtime++;
            }
            try { method.Invoke(null, [input, -1]); throw new Exception("allocation failure was erased"); }
            catch (TargetInvocationException ex) when (ex.InnerException is OverflowException)
            {
                Check(true, "shared consumer allocation still fails before either native marker");
                _runtime++;
            }
            Check(method.Invoke(null, [null, 1]) == null,
                "original source-null branch bypasses both shared consumers");
            _runtime++;
        }
    }
}
