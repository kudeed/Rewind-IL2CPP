using System.Reflection;
using System.Text.Json.Nodes;
using Rewind.Analysis.Recover;
using Rewind.Model;

namespace Rewind.Diagnostics.RuleCoverage;

// The only Rewind-specific layer. Selectors read scalar identity fields only;
// sinks get serialized values and never retain a Model/Node/HIR reference.
internal sealed class RewindRuleCoverageHooks : IDisposable
{
    private static readonly object Ownership = new();
    private readonly PropertyInfo sinkProperty, selectionProperty, failuresProperty;
    private readonly Action<string> sink;
    private readonly Func<ulong, ulong, bool> selection;
    private readonly Action<object> joinedSink;
    private readonly Func<MethodDef, ulong, bool> joinedSelection;
    private bool disposed;
    private JsonObject? restoration;
    internal (long Interface, long Joined) InitialFailures { get; }

    internal RewindRuleCoverageHooks(Action<string> sink, Func<ulong, ulong, bool> selection,
        Action<object> joinedSink, Func<MethodDef, ulong, bool> joinedSelection)
    {
        this.sink = sink; this.selection = selection;
        this.joinedSink = joinedSink; this.joinedSelection = joinedSelection;
        Type type = typeof(MethodPipeline).Assembly.GetType("Rewind.Analysis.Recover.InterfaceSearchCollapseDiagnostic", true)!;
        sinkProperty = type.GetProperty("DiagnosticSink", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "DiagnosticSink");
        selectionProperty = type.GetProperty("DiagnosticSelection", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "DiagnosticSelection");
        failuresProperty = type.GetProperty("DiagnosticFailures", BindingFlags.Static | BindingFlags.NonPublic)
            ?? throw new MissingMemberException(type.FullName, "DiagnosticFailures");
        lock (Ownership)
        {
            if (sinkProperty.GetValue(null) != null || selectionProperty.GetValue(null) != null ||
                HirBuilder.ManagedJoinReferenceStoreObserver != null || HirBuilder.ManagedJoinReferenceStoreObserveSite != null)
                throw new InvalidOperationException("A rule coverage hook is already owned.");
            InitialFailures = Failures();
            try
            {
                sinkProperty.SetValue(null, sink); selectionProperty.SetValue(null, selection);
                HirBuilder.ManagedJoinReferenceStoreObserver = joinedSink;
                HirBuilder.ManagedJoinReferenceStoreObserveSite = joinedSelection;
            }
            catch { Restore(); throw; }
        }
    }
    internal (long Interface, long Joined) Failures() =>
        ((uint)(int)failuresProperty.GetValue(null)!, HirBuilder.ManagedJoinReferenceStoreObservationFailures);

    internal JsonObject Restore()
    {
        lock (Ownership)
        {
            if (restoration != null) return (JsonObject)restoration.DeepClone();
            var conflicts = new JsonArray(); var failures = new JsonArray(); int restored = 0;
            void RestoreOne(string name, Func<object?> read, Action clear, object own)
            {
                try
                {
                    object? current = read();
                    if (ReferenceEquals(current, own)) { clear(); restored++; }
                    else conflicts.Add(name);
                }
                catch (Exception error) { failures.Add(name + ":" + error.GetType().Name); }
            }
            RestoreOne("interface-sink", () => sinkProperty.GetValue(null), () => sinkProperty.SetValue(null, null), sink);
            RestoreOne("interface-selection", () => selectionProperty.GetValue(null), () => selectionProperty.SetValue(null, null), selection);
            RestoreOne("joined-sink", () => HirBuilder.ManagedJoinReferenceStoreObserver,
                () => HirBuilder.ManagedJoinReferenceStoreObserver = null, joinedSink);
            RestoreOne("joined-selection", () => HirBuilder.ManagedJoinReferenceStoreObserveSite,
                () => HirBuilder.ManagedJoinReferenceStoreObserveSite = null, joinedSelection);
            disposed = true;
            restoration = new JsonObject
            {
                ["restored_owned_hooks"] = restored, ["expected_owned_hooks"] = 4,
                ["ownership_conflicts"] = conflicts, ["restoration_errors"] = failures,
                ["hooks_restored"] = restored == 4 && conflicts.Count == 0 && failures.Count == 0,
            };
            return (JsonObject)restoration.DeepClone();
        }
    }
    public void Dispose() { if (!disposed) Restore(); }
}
