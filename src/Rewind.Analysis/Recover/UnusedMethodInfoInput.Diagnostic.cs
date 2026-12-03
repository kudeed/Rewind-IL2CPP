using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // Optional observation at the real planner entry, after its existing decision.
    // The default is null. A sink cannot return an acceptance decision or request
    // a replay, future evaluation, or input trimming through this interface.
    internal static Action<ProgramAnalysis, Function, HMethod, Node, MethodDef, MethodAbi,
        HStmt?, HCall?, string>? DiagnosticSink { get; set; }
}
