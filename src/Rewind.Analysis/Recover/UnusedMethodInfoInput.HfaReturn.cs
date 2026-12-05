using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // A complete Single HFA lives in s0..s3; it does not return a GP value.
    // Keep every actual member projection and its users. Only the independently
    // proven unused MethodInfo input of this original direct call is eligible.
    private static bool HfaReturnLanes(Function function, Node call, MethodAbi abi)
    {
        if (abi.Return != ReturnKind.FloatAggregate || abi.ReturnIsDouble ||
            abi.ReturnCount is < 1 or > 4 || abi.ReturnSize != abi.ReturnCount * 4) return false;
        long[] wanted = [CallResult.FloatLane0, CallResult.Float1Lane0,
            CallResult.Float2Lane0, CallResult.Float3Lane0];
        var expected = wanted.Take(abi.ReturnCount).ToHashSet();
        Node[] live = function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        Node[] users = live.Where(n => n.In.Any(i => ReferenceEquals(i, call))).ToArray();
        var captured = new HashSet<Node>();
        List<Node> nodes = call.Block!.Nodes; int at = nodes.IndexOf(call);
        for (int i = at + 1; i < nodes.Count && nodes[i].Op == Op.Proj && nodes[i].In.Length == 1 &&
            ReferenceEquals(nodes[i].In[0], call); i++) captured.Add(nodes[i]);
        var lanes = new HashSet<long>();
        foreach (Node user in users)
        {
            if (user.Op != Op.Proj || user.In.Length != 1 || !captured.Contains(user) || user.Addr != call.Addr)
                return false;
            if (!live.Any(n => n.In.Any(i => ReferenceEquals(i, user)))) continue;
            if (user.Type != VT.I32 || !expected.Contains(user.Imm) || !lanes.Add(user.Imm)) return false;
        }
        return lanes.SetEquals(expected);
    }
}
