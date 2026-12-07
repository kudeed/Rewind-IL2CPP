using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedClosedAggregateCopyBarrierProof
{
    // A compiler can retain a second 32-byte frame copy between the original
    // loads and the value-this field stores. This is a complete mirror of those
    // exact loads into the next disjoint frame slot, not an arbitrary effect.
    internal sealed record FrameMirror(Node Store, Node Address, Node Value, long Offset);

    private static bool CanHaveFrameMirrors(Witness p) =>
        p.PointerSize == 8 && p.Lanes.Length == 4 && p.DestinationFrameOffset == null &&
        p.ClassOwner == null && p.ScalarGaps.Length == 0 &&
        p.Owner is HArg { Index: -1, Type.IsValueType: true } &&
        p.Receiver is { Imm: 0, Aux: null } &&
        p.Stack is { Aux: null } && p.Stack.Imm == RegisterModel.Arm64.StackPointer &&
        (long)p.SourceOffset + 64 <= 0;

    private static Witness CaptureFrameMirrors(Witness p)
    {
        if (!CanHaveFrameMirrors(p) || p.Lanes[0].Store.Block is not { } block ||
            p.Lanes.Any(lane => !ReferenceEquals(lane.Store.Block, block) ||
                !ReferenceEquals(lane.Load.Block, block))) return p;
        int[] loads = p.Lanes.Select(lane => block.Nodes.IndexOf(lane.Load)).ToArray();
        int[] stores = p.Lanes.Select(lane => block.Nodes.IndexOf(lane.Store)).ToArray();
        if (loads.Any(at => at < 0) || stores.Any(at => at < 0) ||
            loads.Max() >= stores.Min()) return p;
        Node[] extra = block.Nodes.Skip(loads.Max() + 1).Take(stores.Min() - loads.Max() - 1)
            .Where(node => !node.Dead && node.IsEffect).ToArray();
        if (extra.Length != 4) return p;
        var captured = new FrameMirror[4];
        var seen = new HashSet<Node>();
        for (int i = 0; i < extra.Length; i++)
        {
            Node store = extra[i];
            if (store is not { Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2 } ||
                !ReferenceEquals(store.Block, block) || !seen.Add(store.In[1])) return p;
            int lane = Array.FindIndex(p.Lanes, entry => ReferenceEquals(entry.Load, store.In[1]));
            if (lane < 0 || !At(p.Lanes[lane].From, p.Stack, out long source) ||
                source - p.SourceOffset is not (0 or 8 or 16 or 24) ||
                !At(store.In[0], p.Stack, out long destination) || destination != source + 32)
                return p;
            captured[i] = new(store, store.In[0], store.In[1], destination);
        }
        return p with { FrameMirrors = captured };
    }

    private static bool FrameMirrors(Witness p, Block block, int lastLoad, int firstStore,
        out HashSet<Node> members)
    {
        members = [];
        if (p.FrameMirrors.Length == 0) return true;
        if (!CanHaveFrameMirrors(p) || p.FrameMirrors.Length != 4) return false;
        var seen = new HashSet<Node>();
        int previous = lastLoad;
        foreach (FrameMirror mirror in p.FrameMirrors)
        {
            Node store = mirror.Store;
            int at = block.Nodes.IndexOf(store);
            if (store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } ||
                !ReferenceEquals(store.Block, block) || at <= previous || at >= firstStore ||
                !ReferenceEquals(store.In[0], mirror.Address) ||
                !ReferenceEquals(store.In[1], mirror.Value) ||
                !seen.Add(mirror.Value) || !members.Add(store)) return false;
            int lane = Array.FindIndex(p.Lanes, entry => ReferenceEquals(entry.Load, mirror.Value));
            if (lane < 0 || !At(p.Lanes[lane].From, p.Stack, out long source) ||
                source - p.SourceOffset is not (0 or 8 or 16 or 24) ||
                !At(mirror.Address, p.Stack, out long destination) ||
                destination != mirror.Offset || destination != source + 32) return false;
            previous = at;
        }
        return seen.SetEquals(p.Lanes.Select(lane => lane.Load));
    }
}
