using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// AAPCS64 homogeneous floating-point aggregate results occupy one v-register per member.
/// Admit only the exact low/high lanes that the existing FinishRegisterStruct lowering consumes.
/// </summary>
internal static class FloatAggregateInterfaceReturn
{
    private static readonly int[] Lane0 =
        [CallResult.FloatLane0, CallResult.Float1Lane0, CallResult.Float2Lane0, CallResult.Float3Lane0];
    private static readonly int[] Lane1 =
        [CallResult.FloatLane1, CallResult.Float1Lane1, CallResult.Float2Lane1, CallResult.Float3Lane1];

    internal static bool SupportedAbi(MethodAbi abi) =>
        abi.Known && !abi.UsesFullySharedRuntime && !abi.UsesFullySharedReturnBuffer && abi.ReturnBuffer == null &&
        abi.Return == ReturnKind.FloatAggregate && abi.ReturnCount is >= 1 and <= 4 &&
        abi.ReturnSize == abi.ReturnCount * (abi.ReturnIsDouble ? 8 : 4) &&
        abi.ReturnType is TypeDefSig { Definition: { IsValueType: true, GenericParameters.Length: 0 } };

    internal static bool Proves(Function function, Node call, MethodAbi abi,
        IReadOnlyList<Node> used, IReadOnlyDictionary<int, Node> captured)
    {
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64) || !SupportedAbi(abi) ||
            call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: { } block,
                Aux: CallInfo { Target: 0, Indirect: true, NoReturn: false, Intrinsic: null } } ||
            !function.Blocks.Contains(block) || !block.Nodes.Contains(call) ||
            used.Distinct().Count() != used.Count || used.Select(n => n.Imm).Distinct().Count() != used.Count)
            return false;

        var expected = new HashSet<int>();
        for (int i = 0; i < abi.ReturnCount; i++)
        {
            expected.Add(Lane0[i]);
            if (abi.ReturnIsDouble) expected.Add(Lane1[i]);
        }
        foreach (Node projection in used)
        {
            if (projection is not { Dead: false, Op: Op.Proj, Type: VT.I32, In.Length: 1 } ||
                !ReferenceEquals(projection.In[0], call) || !ReferenceEquals(projection.Block, block) ||
                projection.Addr != call.Addr || !block.Nodes.Contains(projection) ||
                projection.Imm < int.MinValue || projection.Imm > int.MaxValue ||
                !expected.Contains((int)projection.Imm) ||
                !captured.TryGetValue((int)projection.Imm, out Node? bound) || !ReferenceEquals(bound, projection))
                return false;
        }

        // FinishRegisterStruct reads the contiguous projection window immediately after the call.
        // A projection elsewhere in SSA is not silently rebound to a different return lane.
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
            actual.TryGetValue(pair.Key, out Node? node) && ReferenceEquals(node, pair.Value)) &&
            actual.Keys.All(expected.Contains);
    }

    internal static bool ProvesLayout(MethodAbi abi, TypeLayout layout)
    {
        if (!SupportedAbi(abi) || !layout.Known) return false;
        TypeDef definition = ((TypeDefSig)abi.ReturnType).Definition;
        int scalar = abi.ReturnIsDouble ? 8 : 4;
        int size = checked(abi.ReturnCount * scalar);
        Il2CppTypeEnum element = abi.ReturnIsDouble ? Il2CppTypeEnum.R8 : Il2CppTypeEnum.R4;
        if (layout.Size != size || layout.DataSize != size || layout.Align != scalar ||
            layout.Fields.Length != abi.ReturnCount) return false;

        int offset = 0;
        foreach (FieldSlot field in layout.Fields.OrderBy(f => f.Offset))
        {
            if (field.Field.IsStatic || !ReferenceEquals(field.Field.DeclaringType, definition) ||
                !definition.Fields.Contains(field.Field) || field.Offset != offset || field.Size != scalar ||
                field.Type is not PrimitiveSig { } primitive || primitive.Element != element ||
                field.Field.Type.Key != field.Type.Key) return false;
            offset += scalar;
        }
        return offset == size;
    }
}
