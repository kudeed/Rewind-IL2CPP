using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Diagnostic observers run only after an existing guard has refused. No guard
    // is replayed and no semantic value is computed for observation. Null in production.
    internal static Action<HirBuilder, Node, string>? InterfaceDispatchDiagnosticSink { get; set; }

    private bool InterfaceDispatchRefused(Node call, string stage,
        RetainedInterfaceSearchProof.Match? search = null, MethodAbi? abi = null,
        RetainedInterfaceSearchObservation? searchObservation = null)
    {
        // Reuse the selected, bounded collector used by later capture/plan events.
        // The already-failed predicate and existing witnesses are observed once;
        // no Find, Eval, metadata resolution, ABI computation or guard is replayed.
        // Record handles selector/serializer/sink failures without changing refusal.
        InterfaceSearchCollapseDiagnostic.Record(_fn, call, "dispatch", stage, search, abi,
            searchObservation: searchObservation);
        InterfaceDispatchDiagnosticSink?.Invoke(this, call, stage);
        return false;
    }
}
