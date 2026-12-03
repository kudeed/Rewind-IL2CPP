using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Diagnostic observers run only after an existing guard has refused. No guard
    // is replayed and no semantic value is computed for observation. Null in production.
    internal static Action<HirBuilder, Node, string>? InterfaceDispatchDiagnosticSink { get; set; }

    private bool InterfaceDispatchRefused(Node call, string stage)
    {
        InterfaceDispatchDiagnosticSink?.Invoke(this, call, stage);
        return false;
    }
}
