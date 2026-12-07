using System.Reflection;
using System.Text.Json.Nodes;
using Rewind.Analysis.Recover;
using Rewind.Model;
using static Rewind.Diagnostics.RuleCoverage.RuleCoverageJson;

namespace Rewind.Diagnostics.RuleCoverage;

// Independent scalar-only budget. No model/code/body lookup is performed here.
public sealed class BoundedInlineEligibilityJournal
{
    public const string Schema = "rewind.inline-outer-eligibility-observation.v1";
    public const int MaximumBytes = 4 * 1024 * 1024, MaximumOriginalBytes = 256 * 1024,
        MaximumSites = 512, OriginalReserve = 4096;
    private readonly Dictionary<string, State> states;
    private readonly JsonObject manifest;
    private long sequence;
    public IReadOnlyList<RuleCoverageTarget> Selected { get; }
    public int IndexLimit { get; }
    private sealed class State
    {
        internal long Inputs, Observed, Malformed, Capped, UnknownStatements, WithinStatements, OutsideStatements, UnalignedStatements, Reserved;
        internal readonly SortedDictionary<string, JsonObject> Sites = new(StringComparer.Ordinal);
    }
    private static readonly Dictionary<string, string[]> Gates = new(StringComparer.Ordinal)
    {
        ["owner"] = ["nongeneric-delegated", "generic-search-disabled", "closed-instance-not-present", "declaring-definition-mismatch", "declaring-instance-open"],
        ["cache"] = ["cache-hit", "cache-not-reused"],
        ["method"] = ["method-declaration-excluded"],
        ["instance"] = ["no-usable-instance", "instance-selected"],
        ["code"] = ["code-unavailable", "instruction-limit"],
        ["body"] = ["core-body-unavailable", "core-body-returned"],
        ["template"] = ["no-complete-template", "template-created"],
        ["candidate"] = ["anchor-not-in-template", "candidate-not-usable", "accessible-direct-call-retained", "assembly-not-nameable"],
        ["route"] = ["route-selected", "route-accepted", "direct-route-not-folded", "putback-accepted"],
    };
    internal static JsonObject TypeIdentity(TypeDef type)
    {
        if (type.Token >> 24 != 2 || (type.Token & 0xFFFFFF) == 0 || type.Index < 0)
            throw new FormatException("Invalid observed type identity.");
        return new() { ["assembly"] = Label(type.Assembly.Name), ["token"] = $"0x{type.Token:X8}", ["index"] = type.Index };
    }
    private static JsonObject MemberIdentity(object member)
    {
        TypeDef owner; uint token; int index; string kind;
        switch (member)
        {
            case MethodDef method: owner = method.DeclaringType; token = method.Token; index = method.Index; kind = "method"; break;
            case FieldDef field: owner = field.DeclaringType; token = field.Token; index = field.Index; kind = "field"; break;
            default: throw new FormatException("Unknown anchor member kind.");
        }
        if (token >> 24 != (kind == "method" ? 6u : 4u) || (token & 0xFFFFFF) == 0 || index < 0)
            throw new FormatException("Invalid observed member identity.");
        return new() { ["owner"] = TypeIdentity(owner), ["token"] = $"0x{token:X8}", ["index"] = index, ["kind"] = kind };
    }
    private static string? TypeKey(TypeSig? type) => type == null ? null : Label(type.Key, 4096);
    private static JsonArray Arguments(TypeSig[] arguments)
    {
        if (arguments.Length > 64) throw new FormatException("Too many observed type arguments.");
        return new(arguments.Select(a => (JsonNode?)JsonValue.Create(TypeKey(a) ?? throw new FormatException("Null type argument."))).ToArray());
    }
    private static JsonObject? Instance(InlineEligibilityObservation value)
    {
        MethodInst? instance = value.SelectedInstance;
        if (instance == null) return null;
        if (value.Candidate == null || !ReferenceEquals(instance.Method, value.Candidate) || instance.SpecIndex < 0 ||
            instance.Address == 0 || (instance.Address & 3) != 0)
            throw new FormatException("Selected instance differs from the observed candidate.");
        return new() { ["spec_index"] = instance.SpecIndex, ["native_address"] = $"0x{instance.Address:X}",
            ["method"] = MemberIdentity(instance.Method), ["class_arguments"] = Arguments(instance.ClassArguments),
            ["method_arguments"] = Arguments(instance.MethodArguments) };
    }
    public BoundedInlineEligibilityJournal(IEnumerable<RuleCoverageTarget> selected, IEnumerable<TypeDef> owners, string source, string production)
    {
        var items = selected.ToArray(); foreach (var item in items) item.Validate();
        if (items.Length == 0 || items.Select(t => t.OriginalId).Distinct(StringComparer.Ordinal).Count() != items.Length)
            throw new ArgumentException("Eligibility selection must be distinct frozen identities.");
        Selected = Array.AsReadOnly(items);
        states = items.ToDictionary(t => t.OriginalId, _ => new State(), StringComparer.Ordinal);
        manifest = new()
        {
            ["schema"] = Schema, ["record_kind"] = "manifest", ["family"] = "inline-outer",
            ["source"] = Label(source), ["production"] = Label(production),
            ["maximum_bytes"] = MaximumBytes, ["maximum_original_bytes"] = MaximumOriginalBytes,
            ["maximum_sites_per_original"] = MaximumSites, ["original_reserve_bytes"] = OriginalReserve,
            ["selected_native_contexts"] = new JsonArray(items.Select(t => (JsonNode?)new JsonObject
            { ["original_id"] = t.OriginalId, ["assembly"] = t.Assembly, ["token"] = $"0x{t.Token:X8}",
                ["native_address"] = t.NativeHex, ["native_end"] = $"0x{t.NativeEnd:X}" }).ToArray()),
            ["requested_owner_identities"] = new JsonArray(owners.Select(t => (JsonNode?)TypeIdentity(t)).ToArray()),
            ["pc_source"] = "observed-hir-statement-address", ["anchor_operation_pc_observed"] = false,
            ["evidence_scope"] = "same-primary-recover-passive-outer-inline-results",
            ["extra_model_loads"] = 0, ["extra_Recover_calls"] = 0, ["DiagnosticLift_calls"] = 0,
            ["extra_Code_Get_calls"] = 0, ["extra_CoreBody_calls"] = 0, ["extra_template_enumerations"] = 0,
            ["acceptance_or_fix_credit"] = 0, ["missing_event_does_not_mean_pass"] = true,
        };
        IndexLimit = Math.Min(MaximumOriginalBytes, (MaximumBytes - Encode(manifest).Length - 1) / items.Length) - OriginalReserve;
        if (IndexLimit < 8192) throw new ArgumentException("Insufficient independent eligibility reservations.");
    }
    public void Failure(string identity)
    {
        if (states.TryGetValue(identity, out var state))
        { state.Inputs = Add(state.Inputs); state.Malformed = Add(state.Malformed); }
    }
    public void Observe(string identity, InlineEligibilityObservation value)
    {
        if (!states.TryGetValue(identity, out var state)) return;
        state.Inputs = Add(state.Inputs);
        try
        {
            var original = Selected.First(t => t.OriginalId == identity);
            if (!Gates.TryGetValue(value.Phase, out var allowed) || !allowed.Contains(value.Gate, StringComparer.Ordinal) ||
                (value.Phase is "owner" or "cache") != (value.Candidate == null) ||
                value.CodeInstructions < 0 || value.CompleteTemplateCount < 0 ||
                value.TemplateShape is not (null or "flow" or "straight"))
                throw new FormatException("Invalid observed phase/gate/fact/statement PC.");
            bool needsInstance = value.Phase is "code" or "body" or "template" || value.Gate == "instance-selected";
            if (needsInstance != (value.SelectedInstance != null)) throw new FormatException("Unexpected selected-instance state.");
            string statementState = value.OriginalStatementPc is not { } address ? "unknown" :
                (address & 3) != 0 ? "unaligned" : address >= original.NativeAddress && address < original.NativeEnd ? "within-original" : "outside-original";
            var key = new JsonObject
            {
                ["schema"] = Schema, ["family"] = "inline-outer", ["original_id"] = identity,
                ["phase"] = value.Phase, ["gate"] = value.Gate,
                ["statement_pc"] = value.OriginalStatementPc is { } at ? $"0x{at:X}" : null,
                ["statement_pc_state"] = statementState,
                ["pc_source"] = "observed-hir-statement-address", ["anchor_operation_pc"] = null,
                ["anchor_member"] = MemberIdentity(value.AnchorMember), ["anchor_owner"] = TypeIdentity(value.AnchorOwner),
                ["anchor_declaring_key"] = TypeKey(value.AnchorDeclaring),
                ["requested_owner"] = TypeIdentity(value.RequestedOwner), ["requested_declaring_key"] = TypeKey(value.RequestedDeclaring),
                ["candidate"] = value.Candidate == null ? null : MemberIdentity(value.Candidate),
                ["selected_instance"] = Instance(value), ["identity_is_semantic_proof"] = false,
            };
            var facts = new JsonObject
            { ["code_instructions"] = value.CodeInstructions, ["complete_template_count"] = value.CompleteTemplateCount,
                ["template_shape"] = value.TemplateShape, ["cache_hit"] = value.CacheHit };
            string hash = Hash(key);
            if (state.Sites.TryGetValue(hash, out var existing) && Text(existing["site"]) != Text(key))
                throw new FormatException("Stable-key hash collision.");
            sequence = Add(sequence); long currentSequence = sequence;
            state.Observed = Add(state.Observed);
            switch (statementState)
            {
                case "unknown": state.UnknownStatements = Add(state.UnknownStatements); break;
                case "within-original": state.WithinStatements = Add(state.WithinStatements); break;
                case "outside-original": state.OutsideStatements = Add(state.OutsideStatements); break;
                case "unaligned": state.UnalignedStatements = Add(state.UnalignedStatements); break;
            }
            if (!state.Sites.TryGetValue(hash, out var entry))
            {
                entry = new() { ["site"] = key, ["site_sha256"] = hash, ["observations"] = 0L,
                    ["first_sequence"] = currentSequence, ["last_sequence"] = currentSequence,
                    ["first_facts"] = facts.DeepClone(), ["latest_facts"] = facts.DeepClone(), ["index_reservation_bytes"] = 0L };
                var worst = (JsonObject)entry.DeepClone();
                foreach (string name in new[] { "observations", "first_sequence", "last_sequence", "index_reservation_bytes" }) worst[name] = long.MaxValue;
                foreach (string name in new[] { "first_facts", "latest_facts" })
                    worst[name] = new JsonObject { ["code_instructions"] = long.MaxValue, ["complete_template_count"] = long.MaxValue,
                        ["template_shape"] = "straight", ["cache_hit"] = false };
                int reserve = Encode(worst).Length + 32;
                if (state.Sites.Count >= MaximumSites || state.Reserved + reserve > IndexLimit)
                { state.Capped = Add(state.Capped); return; }
                entry["index_reservation_bytes"] = reserve; state.Reserved += reserve; state.Sites.Add(hash, entry);
            }
            entry["observations"] = Add(Count(entry, "observations")); entry["last_sequence"] = currentSequence;
            entry["latest_facts"] = facts;
        }
        catch { state.Malformed = Add(state.Malformed); }
    }
    public JsonObject MethodRecord(string identity)
    {
        State state = states[identity];
        return new() { ["record_kind"] = "original_observation", ["original_id"] = identity,
            ["index_limit_bytes"] = IndexLimit, ["index_reserved_bytes"] = state.Reserved,
            ["input_callbacks"] = state.Inputs, ["observed_callbacks"] = state.Observed,
            ["malformed_events"] = state.Malformed, ["index_overflow_occurrences"] = state.Capped,
            ["unknown_statement_pc_observations"] = state.UnknownStatements,
            ["within_original_statement_pc_observations"] = state.WithinStatements,
            ["outside_original_statement_pc_observations"] = state.OutsideStatements,
            ["unaligned_statement_pc_observations"] = state.UnalignedStatements,
            ["sites"] = new JsonArray(state.Sites.Values.Select(s => (JsonNode?)s.DeepClone()).ToArray()),
            ["missing_event_does_not_mean_pass"] = true, ["acceptance_or_fix_credit"] = 0 };
    }
    public byte[] Render()
    {
        using var stream = new MemoryStream();
        void Line(JsonNode value) { stream.Write(Encode(value)); stream.WriteByte(10); }
        Line(manifest);
        foreach (var original in Selected)
        {
            JsonObject record = MethodRecord(original.OriginalId);
            if (Encode(record).Length + 1 > IndexLimit + OriginalReserve) throw new InvalidDataException("Eligibility original reservation exceeded.");
            Line(record);
        }
        if (stream.Length > MaximumBytes) throw new InvalidDataException("Eligibility global budget exceeded.");
        return stream.ToArray();
    }
}

public sealed class PassiveInlineEligibilitySession : IDisposable
{
    private static readonly object Ownership = new();
    private readonly object sync = new();
    private readonly int installationThread = Environment.CurrentManagedThreadId;
    private readonly Dictionary<string, RuleCoverageTarget> frozen;
    private readonly Dictionary<string, Life> life;
    private readonly FieldInfo observerField, selectorField;
    private readonly PropertyInfo failuresProperty;
    private readonly Action<MethodDef, InlineEligibilityObservation> observer;
    private readonly Func<MethodDef, TypeDef, ulong?, bool> selector;
    private readonly long initialFailures;
    private readonly string directory, source, production;
    private readonly List<string> errors = [];
    private RuleCoverageTarget? current;
    private MethodDef? currentMethod;
    private readonly HashSet<TypeDef> requestedOwners;
    private int thread;
    private long beforeFailures, errorCount, orphanCallbacks;
    private bool finished, disposed;
    private JsonObject? restoration;
    public BoundedInlineEligibilityJournal Journal { get; }
    public JsonObject? LastReceipt { get; private set; }
    private sealed class Life { internal long Begins, Ends, Errors, ProducerFailures; }

    public PassiveInlineEligibilitySession(string directory, IEnumerable<RuleCoverageTarget> all,
        IEnumerable<string> selected, IEnumerable<TypeDef> requestedOwners, string source, string production)
    {
        this.directory = Path.GetFullPath(directory);
        this.source = Label(source); this.production = Label(production);
        var targets = all.ToArray(); foreach (var target in targets) target.Validate();
        frozen = targets.ToDictionary(t => t.OriginalId, StringComparer.Ordinal);
        var ids = selected.ToArray();
        if (ids.Distinct(StringComparer.Ordinal).Count() != ids.Length || ids.Any(id => !frozen.ContainsKey(id)))
            throw new ArgumentException("Eligibility selection is not a distinct subset of the frozen scope.");
        this.requestedOwners = new(requestedOwners, ReferenceEqualityComparer.Instance);
        if (this.requestedOwners.Count == 0) throw new ArgumentException("Explicit requested owner identities are required.");
        Journal = new(ids.Select(id => frozen[id]), this.requestedOwners, source, production);
        life = ids.ToDictionary(id => id, _ => new Life(), StringComparer.Ordinal);
        if (Directory.Exists(this.directory)) throw new IOException("Eligibility output already exists.");
        Type type = typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.InlineFolding", true)!;
        observerField = type.GetField("OuterEligibilityObserver", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "OuterEligibilityObserver");
        selectorField = type.GetField("OuterEligibilitySelector", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "OuterEligibilitySelector");
        failuresProperty = type.GetProperty("OuterEligibilityObservationFailures", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "OuterEligibilityObservationFailures");
        observer = Observe; selector = Select;
        if (observerField.FieldType != observer.GetType() || selectorField.FieldType != selector.GetType() ||
            failuresProperty.PropertyType != typeof(long) ||
            !observerField.IsDefined(typeof(ThreadStaticAttribute), false) ||
            !selectorField.IsDefined(typeof(ThreadStaticAttribute), false))
            throw new InvalidDataException("Eligibility producer hook contract differs.");
        lock (Ownership)
        {
            if (observerField.GetValue(null) != null || selectorField.GetValue(null) != null)
                throw new InvalidOperationException("Eligibility hooks already owned.");
            initialFailures = Failures();
            try
            {
                observerField.SetValue(null, observer); selectorField.SetValue(null, selector);
                Directory.CreateDirectory(this.directory);
            }
            catch { Restore(); throw; }
        }
    }
    private long Failures() => (long)failuresProperty.GetValue(null)!;
    private static long Delta(long after, long before) => after >= before ? after - before : long.MaxValue;
    private void Error(string reason, string? id)
    {
        errorCount = Add(errorCount);
        if (id != null && life.TryGetValue(id, out var state)) state.Errors = Add(state.Errors);
        if (errors.Count < 16) errors.Add(reason + (id != null && frozen.ContainsKey(id) ? ":" + id : ""));
    }
    public void Begin(RuleCoverageTarget target, MethodDef method)
    {
        lock (sync)
        {
            if (Environment.CurrentManagedThreadId != installationThread)
            { Error("begin_wrong_installation_thread", target.OriginalId); return; }
            try
            {
                if (finished || disposed || current != null || !frozen.TryGetValue(target.OriginalId, out var expected) || expected != target ||
                    method.Token != target.Token || method.DeclaringType.Assembly.Name != target.Assembly)
                { Error("begin_identity_or_lifecycle", target.OriginalId); current = null; currentMethod = null; return; }
                if (life.TryGetValue(target.OriginalId, out var state))
                {
                    state.Begins = Add(state.Begins);
                    if (state.Begins != 1) { Error("repeated_begin", target.OriginalId); return; }
                }
                current = expected; currentMethod = method; thread = installationThread; beforeFailures = Failures();
            }
            catch (Exception error) { Error("begin_" + error.GetType().Name, target.OriginalId); current = null; currentMethod = null; }
        }
    }
    public void End(RuleCoverageTarget target)
    {
        lock (sync)
        {
            if (Environment.CurrentManagedThreadId != installationThread)
            { Error("end_wrong_installation_thread", target.OriginalId); return; }
            try
            {
                if (life.TryGetValue(target.OriginalId, out var state)) state.Ends = Add(state.Ends);
                if (current != target || thread != Environment.CurrentManagedThreadId)
                { Error("end_identity_or_lifecycle", target.OriginalId); return; }
                if (state != null) state.ProducerFailures = Add(state.ProducerFailures, Delta(Failures(), beforeFailures));
            }
            catch (Exception error) { Error("end_" + error.GetType().Name, target.OriginalId); }
            finally { current = null; currentMethod = null; thread = 0; }
        }
    }
    private bool Active()
    {
        if (finished || disposed || current == null || !life.ContainsKey(current.OriginalId)) return false;
        if (thread == Environment.CurrentManagedThreadId) return true;
        Error("cross_thread_callback", current.OriginalId); return false;
    }
    private bool Select(MethodDef caller, TypeDef requestedOwner, ulong? statementPc)
    {
        lock (sync)
        {
            try
            {
                if (!Active()) return false;
                if (!ReferenceEquals(caller, currentMethod) || !requestedOwners.Contains(requestedOwner)) return false;
                return true;
            }
            catch (Exception error) { Error("selector_" + error.GetType().Name, current?.OriginalId); return false; }
        }
    }
    private void Observe(MethodDef caller, InlineEligibilityObservation observation)
    {
        lock (sync)
        {
            if (!Active()) { orphanCallbacks = Add(orphanCallbacks); return; }
            try
            {
                if (!Select(caller, observation.RequestedOwner, observation.OriginalStatementPc))
                    throw new InvalidDataException("Eligibility caller/owner differs from the active original/selection.");
                Journal.Observe(current!.OriginalId, observation);
            }
            catch { Journal.Failure(current!.OriginalId); }
        }
    }
    private JsonObject Restore()
    {
        lock (Ownership)
        {
            if (restoration != null) return (JsonObject)restoration.DeepClone();
            var conflicts = new JsonArray(); int restored = 0;
            void One(string name, FieldInfo field, object own)
            {
                try
                {
                    if (ReferenceEquals(field.GetValue(null), own)) { field.SetValue(null, null); restored++; }
                    else conflicts.Add(name);
                }
                catch (Exception error) { conflicts.Add(name + ":" + error.GetType().Name); }
            }
            One("eligibility-observer", observerField, observer); One("eligibility-selector", selectorField, selector);
            restoration = new JsonObject
            {
                ["expected_owned_hooks"] = 2, ["restored_owned_hooks"] = restored,
                ["ownership_conflicts"] = conflicts, ["hooks_restored"] = restored == 2 && conflicts.Count == 0,
            };
            return (JsonObject)restoration.DeepClone();
        }
    }
    public void Finish()
    {
        lock (sync)
        {
            if (Environment.CurrentManagedThreadId != installationThread)
            {
                Error("finish_wrong_installation_thread", current?.OriginalId);
                throw new InvalidOperationException("Eligibility session must finish on its hook installation thread.");
            }
            if (finished) throw new InvalidOperationException("Eligibility session already finished.");
            if (current != null) { Error("finish_with_active_original", current.OriginalId); current = null; currentMethod = null; }
            finished = true;
            long failures = Delta(Failures(), initialFailures);
            JsonObject hooks = Restore();
            byte[] data = Journal.Render();
            var states = new JsonObject(); bool paired = true;
            foreach (var target in Journal.Selected)
            {
                Life state = life[target.OriginalId]; JsonObject record = Journal.MethodRecord(target.OriginalId);
                bool valid = state.Begins == 1 && state.Ends == 1 && state.Errors == 0; paired &= valid;
                states[target.OriginalId] = new JsonObject
                {
                    ["begins"] = state.Begins, ["ends"] = state.Ends, ["lifecycle_errors"] = state.Errors,
                    ["producer_failures"] = state.ProducerFailures,
                    ["lifecycle_state"] = state.Begins == 0 && state.Ends == 0 ? "missing" : !valid ? "lifecycle_mismatch" :
                        Count(record, "input_callbacks") != 0 ? "observed_or_rejected_input" :
                        state.ProducerFailures != 0 ? "producer_failed_without_payload" : "no_events",
                    ["missing_event_does_not_mean_pass"] = true,
                };
            }
            LastReceipt = new JsonObject
            {
                ["schema"] = "rewind.inline-outer-eligibility.receipt.v1", ["family"] = "inline-outer",
                ["source"] = source, ["production"] = production,
                ["per_original_state"] = states, ["lifecycle_paired_once"] = paired,
                ["observer_error_count"] = errorCount,
                ["observer_errors"] = new JsonArray(errors.Select(e => (JsonNode?)JsonValue.Create(e)).ToArray()),
                ["orphan_callbacks"] = orphanCallbacks, ["producer_failures"] = failures,
                ["hook_restoration"] = hooks,
                ["journal"] = new JsonObject { ["path"] = Path.Combine(directory, "observations.jsonl"),
                    ["bytes"] = data.Length, ["sha256"] = Hash(data) },
                ["extra_model_loads"] = 0, ["extra_Recover_calls"] = 0, ["DiagnosticLift_calls"] = 0,
                ["acceptance_or_fix_credit"] = 0, ["missing_event_does_not_mean_pass"] = true,
            };
            Save(Path.Combine(directory, "observations.jsonl"), data);
            Save(Path.Combine(directory, "receipt.json"), Encode(LastReceipt).Concat(new byte[] { 10 }).ToArray());
        }
    }
    private static void Save(string path, byte[] data)
    { using var file = new FileStream(path, FileMode.CreateNew); file.Write(data); file.Flush(true); }
    public void Dispose()
    {
        if (Environment.CurrentManagedThreadId != installationThread)
        {
            lock (sync) Error("dispose_wrong_installation_thread", current?.OriginalId);
            throw new InvalidOperationException("Eligibility hooks must be restored by their installation thread.");
        }
        if (disposed) return;
        try { if (!finished) Finish(); }
        finally { Restore(); disposed = true; }
    }
}
