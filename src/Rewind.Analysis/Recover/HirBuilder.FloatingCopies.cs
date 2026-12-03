using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Floating aggregate inputs have no typed integer-register receiver to nominate their library.
    // Resolve this known library owner from the loaded model; its name supplies no semantic identity.
    // No method is selected until the existing complete ordered body comparison succeeds uniquely.
    private TypeDef? FloatingAggregateCopyOwner(Node call)
    {
        int[] observed = FloatingCopyResults(call);
        if (observed.Length < 2 || observed.Any(index => index < 0 || index is CallResult.IntReturn or CallResult.IntReturn2)) return null;
        TypeDef? owner = _m.FindType("Unity.Mathematics.math");
        return owner is { GenericParameters.Length: 0 } ? owner : null;
    }

    private readonly Dictionary<Node, int[]> _floatingCopyResults = [];

    private int[] FloatingCopyResults(Node call)
    {
        if (_floatingCopyResults.TryGetValue(call, out int[]? found)) return found;
        return _floatingCopyResults[call] = _fn.Blocks.SelectMany(block => block.Nodes)
            .Where(node => !node.Dead && node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call))
            .Select(node => node.Imm is >= 0 and <= CallResult.Float3Lane1 ? (int)node.Imm : -1)
            .Distinct().Order().ToArray();
    }

    private bool FloatingAggregateCopyContract(Node call, MethodAbi abi)
    {
        if (abi.Return != ReturnKind.FloatAggregate || abi.ReturnCount is < 2 or > 4 ||
            abi.ReturnType == null || !UnusedReceiverProof.ClosedSignature(abi.ReturnType)) return false;
        var result = new List<int>();
        for (int member = 0; member < abi.ReturnCount; member++)
        {
            int low = member switch
            {
                0 => CallResult.FloatLane0,
                1 => CallResult.Float1Lane0,
                2 => CallResult.Float2Lane0,
                _ => CallResult.Float3Lane0,
            };
            result.Add(low);
            if (abi.ReturnIsDouble) result.Add(low + 1);
        }
        // All live physical outputs, not an arbitrary prefix, must be explained by this contract.
        if (!FloatingCopyResults(call).SequenceEqual(result.Order())) return false;
        int floats = 0;
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Role == ParamRole.MethodInfo) continue;
            if (parameter.Role != ParamRole.Argument || parameter.Type == null ||
                !UnusedReceiverProof.ClosedSignature(parameter.Type) ||
                parameter.Pass is not (PassKind.Float or PassKind.FloatAggregate) ||
                parameter.IsDouble != abi.ReturnIsDouble) return false;
            int count = parameter.Pass == PassKind.FloatAggregate ? parameter.Count : 1;
            if (count is < 1 or > 4 || floats + count > 4 ||
                _fn.Regs.FloatRegisterOf(parameter.Position) != floats) return false;
            floats += count;
        }
        return floats >= abi.ReturnCount;
    }
}
