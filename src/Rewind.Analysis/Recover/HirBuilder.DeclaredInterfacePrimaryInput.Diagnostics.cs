using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly HashSet<(Node Call, string Stage)> _declaredInterfacePrimaryDiagnostics = [];

    // The same optional passive sink as the real unused-MethodInfo planner.
    // At most 64 unique stages per builder, with no new model, lift, recover,
    // emission, future evaluation, or acceptance result from the observer.
    private void TraceDeclaredInterfacePrimary(Node call, MethodDef method, MethodAbi abi,
        string stage, HCall? invocation = null)
    {
        var sink = UnusedMethodInfoInput.DiagnosticSink;
        if (sink == null || _declaredInterfacePrimaryDiagnostics.Count >= 64 ||
            !_declaredInterfacePrimaryDiagnostics.Add((call, stage))) return;
        sink(_p, _fn, _h, call, method, abi, null, invocation, "declared-primary/" + stage);
    }
}
