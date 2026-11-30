using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    internal List<TypedInterfaceFloatingSnapshot> TypedInterfaceFloatingSnapshots { get; } = [];

    private void RecordTypedInterfaceFloatingSnapshot(Node call, MethodDef method, MethodAbi abi)
    {
        if (ChosenCalls.TryGetValue(call, out var chosen) && chosen.Shift == 0 &&
            ReferenceEquals(chosen.Method, method) && ReferenceEquals(chosen.Abi, abi) &&
            TypedInterfaceFloatingSnapshot.CaptureSuccessfulInvocation(_fn, call, method, abi) is { } proof)
            TypedInterfaceFloatingSnapshots.Add(proof);
    }
}
