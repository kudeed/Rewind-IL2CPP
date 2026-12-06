using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    internal List<TypedInterfaceFloatingSnapshot> TypedInterfaceFloatingSnapshots { get; } = [];
    internal List<TypedInterfaceStackSnapshot> TypedInterfaceStackSnapshots { get; } = [];
    internal List<TypedInterfaceIntegerSnapshot> TypedInterfaceIntegerSnapshots { get; } = [];
    private TypedInterfaceIntegerSnapshot.Epoch? _typedInterfaceIntegerEpoch;

    private void RecordTypedInterfaceFloatingSnapshot(Node call, MethodDef method, MethodAbi abi,
        ClosedInterfaceDispatchContract? binding = null)
    {
        if (ChosenCalls.TryGetValue(call, out var chosen) && chosen.Shift == 0 &&
            ReferenceEquals(chosen.Method, method) && ReferenceEquals(chosen.Abi, abi) &&
            TypedInterfaceFloatingSnapshot.CaptureSuccessfulInvocation(_fn, call, method, abi, binding) is { } proof)
            TypedInterfaceFloatingSnapshots.Add(proof);
    }

    private void RecordTypedInterfaceIntegerSnapshot(Node call, MethodDef method, MethodAbi abi,
        ClosedInterfaceDispatchContract? binding = null)
    {
        // This method shares the existing successful-invocation recording point.
        // Check the exact cached choice again when the witness is consumed.
        bool StillSelected() => ChosenCalls.TryGetValue(call, out var chosen) &&
            chosen.Shift == 0 && ReferenceEquals(chosen.Method, method) &&
            ReferenceEquals(chosen.Abi, abi);
        if (!StillSelected() ||
            !TypedInterfaceFloatingSnapshot.RegisterParameterScalarReturnAbi(method, abi, binding)) return;
        _typedInterfaceIntegerEpoch ??= TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn);
        if (_typedInterfaceIntegerEpoch == null) return;
        if (TypedInterfaceIntegerSnapshot.CaptureSuccessfulInvocation(
                _fn, call, method, abi, StillSelected, _typedInterfaceIntegerEpoch, binding) is { } proof)
            TypedInterfaceIntegerSnapshots.Add(proof);
    }

    private void RecordTypedInterfaceStackSnapshot(Node call, MethodDef method, MethodAbi abi,
        ClosedInterfaceDispatchContract? binding = null)
    {
        RecordTypedInterfaceIntegerSnapshot(call, method, abi, binding);
        if (!ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 ||
            !ReferenceEquals(chosen.Method, method) || !ReferenceEquals(chosen.Abi, abi)) return;
        // Recheck only cached selection/materialization and the original pure guard
        // when the witness is consumed. No Value/Peek/Eval or interface-search reconstruction is invoked.
        bool StillUnused(Node node) => ChosenCalls.TryGetValue(call, out var current) &&
            current.Shift == 0 && ReferenceEquals(current.Method, method) && ReferenceEquals(current.Abi, abi) &&
            UntakenSpeculativeStackInput(call, node, abi);
        Node[] unused = call.In.Where(StillUnused).ToArray();
        if (TypedInterfaceStackSnapshot.CaptureSuccessfulInvocation(_fn, call, method, abi, unused, StillUnused, binding) is { } proof)
            TypedInterfaceStackSnapshots.Add(proof);
    }
}
