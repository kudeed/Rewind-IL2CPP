using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    internal List<TypedInterfaceSearchCollapse> TypedInterfaceSearchCollapses { get; } = [];
    private TypedInterfaceIntegerSnapshot.Epoch? _interfaceSearchEpoch;
    private bool _interfaceSearchEpochFinalized;

    private void CompleteTypedInterfaceSearchEpochAfterBuild()
    {
        // This is the single Build boundary, including when the graph no longer matches.
        // Keep the original epoch here: no later operation may authorize another rebase.
        if (_interfaceSearchEpochFinalized) return;
        _interfaceSearchEpochFinalized = true;
        CompleteInterfaceFloatingArgumentsAfterBuild();
        if (_interfaceSearchEpoch is { } captured)
            TypedInterfaceSearchCollapse.CompleteBuildEpoch(_fn, captured, TypedInterfaceSearchCollapses);
    }

    private void RecordTypedInterfaceSearchCollapse(Node call, RetainedInterfaceSearchProof.Match search,
        TypeSig interfaceType, MethodDef method, MethodAbi abi, ClosedInterfaceDispatchContract? binding)
    {
        // Capture only after BuildCall has consumed the complete receiver/signature/ABI proof
        // without adding a problem. An exact concrete receiver also gets a frozen interface
        // declaration contract; the replacement remains virtual, never a guessed implementation.
        binding ??= ClosedInterfaceDispatchContract.Select(_m, interfaceType, interfaceType, search.Slot);
        if (binding == null || !ReferenceEquals(binding.Method, method))
        {
            InterfaceSearchCollapseDiagnostic.Record(_fn, call, "record", "binding", search, abi);
            return;
        }
        bool StillSelected() => ChosenCalls.TryGetValue(call, out var chosen) && chosen.Shift == 0 &&
            ReferenceEquals(chosen.Method, method) && ReferenceEquals(chosen.Abi, abi);
        if (!StillSelected())
        {
            InterfaceSearchCollapseDiagnostic.Record(_fn, call, "record", "selected-call", search, abi);
            return;
        }
        _interfaceSearchEpoch ??= TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn);
        if (_interfaceSearchEpoch == null)
        {
            InterfaceSearchCollapseDiagnostic.Record(_fn, call, "record", "epoch-capture", search, abi);
            return;
        }
        // Native EH rejection is copied from Function.Problems at Build entry. The
        // independent ExceptionInfo fallback is recorded only in this HIR problem list.
        // Both must have been absent initially and remain absent for the new guarded-read
        // rule; none of the existing whole-search acceptance paths are tightened here.
        bool PrefixControlFlowComplete() => _fn.Problems.Count == 0 && !_h.Problems.Any(p =>
            p.StartsWith("lift: ", StringComparison.Ordinal) ||
            p.StartsWith("exception handling not reconstructed", StringComparison.Ordinal));
        if (TypedInterfaceSearchCollapse.CaptureSuccessfulInvocation(_fn, call, search, abi, binding,
                StillSelected, _interfaceSearchEpoch, CaptureTypedInterfaceFrameArguments(call, search, abi),
                PrefixControlFlowComplete, _typedInterfaceNormalReturns,
                CaptureTypedInterfaceManagedFieldReads(search)) is { } proof)
            TypedInterfaceSearchCollapses.Add(proof);
    }
}
