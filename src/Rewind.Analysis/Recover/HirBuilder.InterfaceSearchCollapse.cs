using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    internal List<TypedInterfaceSearchCollapse> TypedInterfaceSearchCollapses { get; } = [];
    private TypedInterfaceIntegerSnapshot.Epoch? _interfaceSearchEpoch;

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
        if (TypedInterfaceSearchCollapse.CaptureSuccessfulInvocation(_fn, call, search, abi, binding,
                StillSelected, _interfaceSearchEpoch, CaptureTypedInterfaceFrameArguments(call, search, abi)) is { } proof)
            TypedInterfaceSearchCollapses.Add(proof);
    }
}
