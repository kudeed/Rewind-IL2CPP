using System.Text.Json.Nodes;
using Rewind.Diagnostics.RuleCoverage;

// New r3 adapter only. The frozen r2 collector and its 501 outputs stay immutable.
internal sealed class RuleCoverageDiagnostics : IDisposable
{
    private readonly PassiveRuleCoverageSession session;
    internal RuleCoverageDiagnostics(string output)
    {
        string[] selected = AuditIO.Request.GetProperty("rule_coverage_selected_original_ids")
            .EnumerateArray().Select(v => v.GetString() ?? throw new InvalidDataException("Null selected original.")).ToArray();
        var budget = RuleCoverageBudget.FromJson(JsonNode.Parse(AuditIO.Request.GetProperty("rule_coverage_budget").GetRawText()));
        session = new PassiveRuleCoverageSession(
            Path.Combine(output, "rule-coverage-samples"),
            AuditIO.Targets.Select(Identity), selected, AuditIO.Source, AuditIO.Producer, budget);
    }
    private static RuleCoverageTarget Identity(Target target) =>
        new(target.Id, target.Assembly, target.Token, target.SavedAddress, target.SavedEnd);
    internal void Begin(Target target) => session.Begin(Identity(target));
    internal void End(Target target) => session.End(Identity(target));
    internal void Finish() => session.Finish();
    public void Dispose() => session.Dispose();
}
