using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// A single direct use is not necessarily a single eventual evaluation. A
    /// native address can be cached as SRef, and each later load/store expands its
    /// location again. Capture an effectful call result at the call if its pure
    /// derived-value chain reaches a value which already needs stable storage.
    /// This stores the producer, not the address: emitting ldelema here would add
    /// an earlier managed bounds check to an unchecked native address calculation.
    /// </summary>
    private bool DerivedCallResultNeedsStorage(Node result)
    {
        var seen = new HashSet<Node>();
        Node value = result;
        while (seen.Add(value) && _uses.TryGetValue(value, out List<Node>? users))
        {
            Node? user = null;
            foreach (Node candidate in users)
            {
                if (candidate.Dead) continue;
                if (user != null) return true;
                user = candidate;
            }
            if (user == null || user.IsEffect || user.Type == VT.None) return false;
            if (_materialize.Contains(user)) return true;
            // A load creates a new value; its producer is not carried as an
            // address expression through that load. Other projections/phis have
            // their own origin and materialization decisions.
            if (user.Op is Op.Load or Op.Proj or Op.Phi ||
                !ReferenceEquals(user.Block, result.Block)) return false;
            // A packed value may later be narrowed to one half or be used only by
            // an untaken physical argument snapshot. The native producer already
            // ran: retain that effect at its own call PC before deferring the pack.
            // FinishCall asks this only for an effectful producer, not pure halves.
            if (user.Op == Op.Concat) return true;
            value = user;
        }
        return false;
    }
}
