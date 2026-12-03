using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Populated only at the exact SMethodCode branch, never by call-choice scoring,
    // an unresolved pointer, a virtual dispatch, or an ABI inferred from argument values.
    public Dictionary<Node, MethodAbi> OriginalMethodCodeAbis { get; } = [];
    public Dictionary<Node, UnusedMethodInfoInput> OriginalUnusedMethodInfoInputs { get; } = [];
    private NativeMethodInfoReadProof? _methodInfoReadProof;

    private void RecordOriginalMethodCodeInputProof(Node call, Rewind.Model.MethodDef method, MethodAbi abi)
    {
        OriginalMethodCodeAbis[call] = abi;
        var proof = (_methodInfoReadProof ??= new NativeMethodInfoReadProof(_p)).TryProve(method, abi);
        if (proof != null) OriginalUnusedMethodInfoInputs[call] = proof;
    }
}
