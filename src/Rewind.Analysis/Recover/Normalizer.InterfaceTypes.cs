using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    private readonly Dictionary<Node, TypeSig> _interfaceDispatchTypes = [];

    // The native slow lookup carries the interface's own metadata pointer. Keep that declaration
    // before structural folding changes the scratch-register phis around its search. Neither the
    // receiver nor an interface slot is inferred from the static type of the object being called.
    private void RememberInterfaceDispatchTypes()
    {
        _interfaceDispatchTypes.Clear();
        _interfaceBridgeBudget = 16;
        foreach (Block block in _fn.Blocks)
        foreach (Node call in block.Nodes)
        {
            if (call.Dead || HelperOf(call) != HelperKind.InterfaceInvokeDataSlow ||
                IntArg(call, 1) is not { } metadata ||
                KnownDispatchInterface(metadata) is not { } type) continue;
            _interfaceDispatchTypes[call] = type;
        }
    }

    private TypeSig? DispatchInterface(Node call, Node metadata) =>
        _interfaceDispatchTypes.GetValueOrDefault(call) ?? KnownDispatchInterface(metadata);

    private TypeSig? KnownDispatchInterface(Node metadata) =>
        MetadataClassType(metadata, 0, []) is { Definition.IsInterface: true } type &&
        LoadedMetadataType(type, 0) ? type : null;
}
