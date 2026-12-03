using Rewind.Analysis.Hir;

int checks = 0;
void Check(bool pass, string detail) { checks++; if (!pass) throw new Exception(detail); }
string[] positives = ["plain", "open-reference", "zero-init", "phi-return", "proven-snapshot", "promoted-snapshot", "neighbor-snapshot", "static-context-receiver"];
string[] negatives = ["wrong-native-call", "wrong-code-field", "wrong-invoker-field", "wrong-method", "wrong-instantiation",
    "foreign-return-owner", "noncanonical-return-parameter", "wrong-inst-method",
    "wrong-receiver", "nonempty-table", "bare-generic-return", "value-return", "positive-cell", "dynamic-cell",
    "unproven-snapshot", "rewritten-snapshot", "snapshot-extra-user", "native-read-before", "native-read-twice",
    "overlapping-write", "nonzero-initialize", "escaped-address", "intervening-effect", "used-register-result",
    "numeric-result-use", "wrong-caller-return", "cross-block-read", "conflicting-frame-type", "over-budget"];
foreach (string mode in positives.Concat(negatives))
{
    var fixture = new InvokerFixture(mode);
    HMethod body = fixture.Build();
    bool accepted = body.Notes.Any(n => n.StartsWith("reference return invoker recovered", StringComparison.Ordinal));
    bool expected = positives.Contains(mode);
    Check(accepted == expected, mode + ": acceptance mismatch; " + string.Join("; ", body.Problems));
    if (!expected) continue;
    Check(body.Problems.Count == 0, mode + ": residual problems " + string.Join("; ", body.Problems));
    HCall[] calls = body.Blocks.SelectMany(b => b.Statements).Select(s => s switch
    {
        HEval { Expression: HCall call } => call,
        HAssign { Value: HCall call } => call,
        _ => null
    }).OfType<HCall>().ToArray();
    HCall recovered = calls.Single(c => ReferenceEquals(c.Method, fixture.Pop));
    Check((mode == "static-context-receiver" ? recovered.This is HLocal : recovered.This is HArg { Index: 0 }) && !recovered.Virtual && recovered.Arguments.Length == 0 &&
        recovered.Type?.Key == fixture.ReturnType.Key && recovered.DeclaringType?.Key == fixture.ReceiverType.Key,
        mode + ": method, receiver, declaring instantiation, direct call and reference return must all match");
    Check(calls.Where(c => c.Method.Name != "Neighbour").Select(c => c.Method.Name)
        .SequenceEqual(new[] { "Before", "Pop", "After" }), mode + ": observable calls moved or duplicated");
    Check(body.Blocks.SelectMany(b => b.Statements).OfType<HAssign>().Any(a =>
        a.Value is HCall c && ReferenceEquals(c.Method, fixture.Pop) && a.Target.Type?.Key == fixture.ReturnType.Key),
        mode + ": call writes the exact reference local instead of a raw integer");
    Check(fixture.Settled && fixture.BuildRounds <= 4, mode + ": precise reference frame type must settle");
}
foreach (string mode in new[] { "nonempty-table", "wrong-receiver", "rejected-absolute-chain" })
    new InvokerFixture(mode).VerifyRejectedPrepassIsolation(Check);
string? previousSwitch = Environment.GetEnvironmentVariable("REWIND_NO_REFERENCE_RUNTIME_INVOKERS");
try
{
    Environment.SetEnvironmentVariable("REWIND_NO_REFERENCE_RUNTIME_INVOKERS", null);
    HMethod enabled = new InvokerFixture("nonempty-table").Build();
    Environment.SetEnvironmentVariable("REWIND_NO_REFERENCE_RUNTIME_INVOKERS", "1");
    HMethod disabled = new InvokerFixture("nonempty-table").Build();
    Check(HirPrinter.Print(enabled) == HirPrinter.Print(disabled) && enabled.Problems.SequenceEqual(disabled.Problems) &&
        enabled.Notes.SequenceEqual(disabled.Notes), "unmatched ordinary MethodInfo+16 path is identical with planner on or off");
}
finally { Environment.SetEnvironmentVariable("REWIND_NO_REFERENCE_RUNTIME_INVOKERS", previousSwitch); }
Console.WriteLine($"REFERENCE_RUNTIME_INVOKER_PASS checks={checks} positive={positives.Length} negative={negatives.Length}");
