using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;
using Rewind.Model;

internal static partial class FrameReceiverInterfaceCases
{
    private static void CopiedFieldTypeDiagnosticCases()
    {
        int before = Program.Checks;
        foreach (bool reverse in new[] { false, true })
        {
            CopiedCase c = CreateCopiedPhi(reverse);
            c.Original.F.Pair.Namespace = "NotTheClosedTaskOwner";
            string native = c.Original.F.IrSnapshot();
            var observed = ObserveCopiedBuild(c, enabled: true, throwing: false);
            Program.Check(observed.Builder.TypedInterfaceSearchCollapses.Count == 0 &&
                Fold(c.Original, observed.Builder) == 0 && c.Original.F.IrSnapshot() == native,
                "the unchanged owner-kind predicate rejects both real copied-receiver directions");
            using JsonDocument actual = JsonDocument.Parse(observed.Lines.First(line =>
            {
                using var json = JsonDocument.Parse(line);
                return json.RootElement.GetProperty("phase").GetString() == "copied-frame-receiver" &&
                    json.RootElement.GetProperty("gate").GetString() == "exact-closed-field-type";
            }));
            JsonElement root = actual.RootElement, detail = root.GetProperty("copied_field_types");
            Program.Check(root.GetProperty("schema").GetString() == "rewind.interface-search-collapse.first-gate.v1" &&
                root.GetProperty("copied_receiver").ValueKind == JsonValueKind.Null &&
                detail.GetProperty("first_unmet").GetString() == "source-owner-kind" &&
                root.GetProperty("detail").GetProperty("source_semantic").GetString() ==
                    "copied-field-type:source-owner-kind" &&
                root.GetProperty("call_pc").GetString() == $"0x{c.Original.F.Dispatch.Addr:X}",
                "only optional detail changes: original schema, phase, coarse gate and stable-key inputs remain");
            int sourceId = detail.GetProperty("source_id").GetInt32();
            int reloadId = detail.GetProperty("reload_id").GetInt32();
            Program.Check((sourceId == c.Original.Receiver.Id && reloadId == c.Reload.Id ||
                    sourceId == c.Reload.Id && reloadId == c.Original.Receiver.Id) &&
                detail.GetProperty("source_inflation").ValueKind == JsonValueKind.Null &&
                detail.GetProperty("reload_inflation").ValueKind == JsonValueKind.Null &&
                detail.GetProperty("source_inflated_type").ValueKind == JsonValueKind.Null &&
                detail.GetProperty("reload_inflated_type").ValueKind == JsonValueKind.Null,
                "the first failed original predicate records direction without evaluating either later InflateMember");
            JsonElement source = detail.GetProperty("source_field"), reload = detail.GetProperty("reload_field");
            Program.Check(source.GetProperty("field_identity").GetInt32() == reload.GetProperty("field_identity").GetInt32() &&
                source.GetProperty("declaring_type").ValueKind == JsonValueKind.Number &&
                source.GetProperty("object_type").ValueKind == JsonValueKind.Number &&
                detail.GetProperty("types").GetArrayLength() > 0 &&
                !detail.GetProperty("type_limit_reached").GetBoolean(),
                "the selected failure contains existing field/owner/local type references and explicit summary limits");
        }
        foreach (bool throwing in new[] { false, true })
        {
            CopiedCase c = CreateCopiedPhi();
            c.Original.F.Pair.Namespace = "NotTheClosedTaskOwner";
            string native = c.Original.F.IrSnapshot();
            int failures = InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
            var observed = ObserveCopiedBuild(c, enabled: throwing, throwing: throwing);
            Program.Check(observed.Builder.TypedInterfaceSearchCollapses.Count == 0 &&
                Fold(c.Original, observed.Builder) == 0 && c.Original.F.IrSnapshot() == native &&
                observed.Lines.Count == 0 &&
                (throwing ? InterfaceSearchCollapseDiagnostic.DiagnosticFailures > failures :
                    InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures),
                "disabled or throwing observation preserves the exact original type refusal and native effects");
        }
        {
            CopiedCase c = CreateCopiedPhi();
            var observed = ObserveCopiedBuild(c, enabled: true, throwing: false);
            Program.Check(observed.Builder.TypedInterfaceSearchCollapses.Count == 1 &&
                Fold(c.Original, observed.Builder) == 1,
                "the real successful copied-field path still reaches the existing final consumer");
        }
        CopiedFieldTypePayloadLimits();
        Console.WriteLine($"COPIED_FIELD_TYPE_DIAGNOSTICS_PASS actual_builds=5 exact_refusals=2 " +
            $"passive_controls=2 accepted_control=1 payload_contracts=2 checks={Program.Checks - before}; no_game_hits_claimed");
    }

    private static void CopiedFieldTypePayloadLimits()
    {
        CopiedCase c = CreateCopiedPhi();
        Fixture f = c.Original.F;
        // A deliberately malformed diagnostic-only carrier proves that unselected
        // records never construct the new HIR/type summary. It is not a proof fixture.
        var malformed = new InterfaceSearchCollapseDiagnostic.CopiedFieldTypeSite(
            c.Original.Receiver.Id, c.Original.Receiver.Addr, c.Reload.Id, c.Reload.Addr,
            "source-owner-kind", null!, null!, null, null, null, null, null, null);
        int failures = InterfaceSearchCollapseDiagnostic.DiagnosticFailures;
        var skipped = ObserveTypePayload(f, malformed, selected: false);
        Program.Check(skipped.Count == 0 && InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures,
            "an unselected carrier is not dereferenced or summarized");
        var failed = ObserveTypePayload(f, malformed, selected: true);
        Program.Check(failed.Count == 0 && InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures + 1,
            "selected serialization failure is recorded and cannot escape into recovery");

        // A bounded, cyclic diagnostic graph does not assert any closed-type validity.
        f.Pair.Name = new string('X', 600);
        TypeSig chain = f.Long;
        for (int i = 0; i < 40; i++) chain = new GenericInstSig(f.Pair, [chain]);
        var rootType = new GenericInstSig(f.Pair, Enumerable.Repeat(chain, 12).ToArray());
        rootType.Arguments[1] = rootType;
        var local = new HLocal(new HVar { Type = rootType }) { Type = rootType };
        var bounded = malformed with { Source = local, Reload = local };
        var lines = ObserveTypePayload(f, bounded, selected: true);
        Program.Check(lines.Count == 1 && InterfaceSearchCollapseDiagnostic.DiagnosticFailures == failures + 1,
            "one selected payload handles cyclic diagnostic type references without another recovery call");
        using var value = JsonDocument.Parse(lines.Single());
        JsonElement details = value.RootElement.GetProperty("copied_field_types");
        Program.Check(details.GetProperty("types").GetArrayLength() == 32 &&
            details.GetProperty("type_limit_reached").GetBoolean() &&
            details.GetProperty("arguments_limited").GetBoolean() &&
            details.GetProperty("text_limited").GetBoolean() && lines.Single().Length < 100000,
            "type/argument/text limits are explicit; a limited summary cannot claim complete type evidence");
    }

    private static List<string> ObserveTypePayload(Fixture f,
        InterfaceSearchCollapseDiagnostic.CopiedFieldTypeSite site, bool selected)
    {
        Action<string>? oldSink = InterfaceSearchCollapseDiagnostic.DiagnosticSink;
        Func<ulong, ulong, bool>? oldSelection = InterfaceSearchCollapseDiagnostic.DiagnosticSelection;
        var lines = new List<string>();
        bool forward = false;
        Func<ulong, ulong, bool> selection = (function, pc) =>
        {
            forward = oldSink != null && oldSelection?.Invoke(function, pc) == true;
            return forward || selected;
        };
        Action<string> sink = text =>
        {
            if (forward) oldSink!(text);
            if (selected) lines.Add(text);
        };
        try
        {
            InterfaceSearchCollapseDiagnostic.DiagnosticSelection = selection;
            InterfaceSearchCollapseDiagnostic.DiagnosticSink = sink;
            InterfaceSearchCollapseDiagnostic.Record(f.Function, f.Dispatch,
                "copied-frame-receiver", "exact-closed-field-type", copiedFieldTypes: site);
        }
        finally
        {
            bool owned = ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSink, sink) &&
                ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSelection, selection);
            if (ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSink, sink))
                InterfaceSearchCollapseDiagnostic.DiagnosticSink = oldSink;
            if (ReferenceEquals(InterfaceSearchCollapseDiagnostic.DiagnosticSelection, selection))
                InterfaceSearchCollapseDiagnostic.DiagnosticSelection = oldSelection;
            Program.Check(owned, "diagnostic-only payload fixture preserves hook ownership and restores its predecessor");
        }
        return lines;
    }
}
