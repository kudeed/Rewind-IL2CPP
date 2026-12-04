using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal sealed partial class TypedInterfaceSearchCollapse
{
    // A successful register-only invocation does not consume the unknown-call
    // lifter's synthetic stack reads. Exact provenance identifies these reads;
    // an equal address, a promoted value, or a native Load is not a substitute.
    private static HashSet<Node> DiscardedStackCaptures(Function function, Node call,
        HashSet<Node> retainedInputs, Dictionary<Node, List<Node>> uses)
    {
        var loads = new HashSet<Node>();
        foreach (Node input in call.In)
            if (!retainedInputs.Contains(input) &&
                TypedInterfaceStackSnapshot.IsOriginalUnusedLoad(function, call, input, uses))
                loads.Add(input);
        return loads;
    }
}
