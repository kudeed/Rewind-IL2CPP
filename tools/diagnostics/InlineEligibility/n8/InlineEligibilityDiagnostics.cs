using Rewind.Diagnostics.RuleCoverage;
using Rewind.Model;

// Installation is deliberately after the harness's single model load. This adapter
// only selects existing descriptor objects; it never asks for code or a body.
internal sealed class InlineEligibilityDiagnostics : IDisposable
{
    private readonly PassiveInlineEligibilitySession session;
    internal InlineEligibilityDiagnostics(string output, Il2CppModel model)
    {
        var contract = AuditIO.Request.GetProperty("inline_eligibility_contract");
        AuditIO.Require(contract.GetProperty("schema").GetString() == BoundedInlineEligibilityJournal.Schema &&
            contract.GetProperty("family").GetString() == "inline-outer" &&
            contract.GetProperty("maximum_bytes").GetInt32() == BoundedInlineEligibilityJournal.MaximumBytes &&
            contract.GetProperty("maximum_original_bytes").GetInt32() == BoundedInlineEligibilityJournal.MaximumOriginalBytes &&
            contract.GetProperty("maximum_sites_per_original").GetInt32() == BoundedInlineEligibilityJournal.MaximumSites &&
            contract.GetProperty("pc_source").GetString() == "observed-hir-statement-address" &&
            !contract.GetProperty("anchor_operation_pc_observed").GetBoolean(), "Unreviewed eligibility contract.");
        var ownerFrom = contract.GetProperty("requested_owner_from_method");
        string assembly = ownerFrom.GetProperty("assembly").GetString()!;
        uint token = checked((uint)AuditIO.Address(ownerFrom.GetProperty("token").GetString()!));
        int index = ownerFrom.GetProperty("index").GetInt32();
        MethodDef definition = model.Methods.Single(m => m.Index == index && m.Token == token && m.DeclaringType.Assembly.Name == assembly);
        AuditIO.Require(definition.DeclaringType.GenericParameters.Length > 0 && definition.GenericParameters.Length == 0,
            "The pinned requested owner is not the reviewed generic-class/non-method-generic declaration.");
        string[] selected = AuditIO.Request.GetProperty("inline_discard_selected_original_ids").EnumerateArray()
            .Select(v => v.GetString() ?? throw new InvalidDataException("Null inline original.")).ToArray();
        session = new PassiveInlineEligibilitySession(Path.Combine(output, "inline-eligibility-samples"),
            AuditIO.Targets.Select(Identity), selected, [definition.DeclaringType], AuditIO.Source, AuditIO.Producer);
    }
    private static RuleCoverageTarget Identity(Target target) =>
        new(target.Id, target.Assembly, target.Token, target.SavedAddress, target.SavedEnd);
    internal void Begin(Target target, MethodDef actualMethod) => session.Begin(Identity(target), actualMethod);
    internal void End(Target target) => session.End(Identity(target));
    internal void Finish() => session.Finish();
    public void Dispose() => session.Dispose();
}
