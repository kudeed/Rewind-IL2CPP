using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A scalar A64 FP return is the low one or two 32-bit lanes of v0, not x0.
/// The ordinary FinishCall implementation already reconstructs these exact
/// lanes. This guard only admits that existing lowering after the original
/// interface contract and complete retained search have independently bound.
/// It does not accept FP arguments, HFA results, extra physical results, or
/// authorize trimming any unknown-call snapshot.
/// </summary>
internal static class ScalarFloatingInterfaceReturn
{
    internal static bool SupportedAbi(MethodAbi abi)
    {
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || abi.ReturnCount != 1 || abi.ReturnIsDouble ||
            abi.ReturnType is not PrimitiveSig result || result.Key != "P" + (int)result.Element)
            return false;
        return abi.Return == ReturnKind.Float && result.Element == Il2CppTypeEnum.R4 && abi.ReturnSize == 4 ||
            abi.Return == ReturnKind.Double && result.Element == Il2CppTypeEnum.R8 && abi.ReturnSize == 8;
    }

    internal static bool Proves(Function function, Node call, MethodAbi abi,
        IReadOnlyList<Node> used, IReadOnlyDictionary<int, Node> captured)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || !SupportedAbi(abi) ||
            call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: { } block,
                Aux: CallInfo { Target: 0, Indirect: true, NoReturn: false, Intrinsic: null } } ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
            used.Distinct().Count() != used.Count || used.Select(n => n.Imm).Distinct().Count() != used.Count)
            return false;

        // Unknown A64 calls expose FP register bits as I32 projections. An I64
        // x0 result, a whole F32/F64 projection, another v0 lane, or v1 is not
        // the value that FinishCall binds for this scalar return.
        foreach (Node projection in used)
        {
            if (projection is not { Dead: false, Op: Op.Proj, Type: VT.I32, In.Length: 1 } ||
                !ReferenceEquals(projection.In[0], call) || !ReferenceEquals(projection.Block, block) ||
                projection.Addr != call.Addr || !block.Nodes.Contains(projection) ||
                projection.Imm != CallResult.FloatLane0 &&
                    !(abi.Return == ReturnKind.Double && projection.Imm == CallResult.FloatLane1) ||
                !captured.TryGetValue((int)projection.Imm, out Node? bound) ||
                !ReferenceEquals(bound, projection)) return false;
        }

        // Validate the same contiguous projection window that FinishCall will
        // read. A used projection elsewhere in valid SSA must retain its gap.
        var actual = new Dictionary<int, Node>();
        int at = block.Nodes.IndexOf(call) + 1;
        for (; at < block.Nodes.Count; at++)
        {
            Node node = block.Nodes[at];
            if (node.Op != Op.Proj || node.In.Length != 1 || !ReferenceEquals(node.In[0], call)) break;
            if (node.Imm < int.MinValue || node.Imm > int.MaxValue) return false;
            actual[(int)node.Imm] = node;
        }
        return captured.Count == actual.Count && captured.All(pair =>
            actual.TryGetValue(pair.Key, out Node? node) && ReferenceEquals(node, pair.Value));
    }
}
