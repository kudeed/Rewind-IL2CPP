using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

/// <summary>
/// An original, materialized managed field read whose exact owner has already been
/// dereferenced successfully. This proves only the read; callers retain CFG/EH,
/// effect ordering, occupied-region and prospective-DCE checks.
/// </summary>
internal sealed class TypedInterfaceManagedFieldRead(Function function, Node load, Node owner,
    Node[] addressNodes, Node earlierRead, Node completedAt, Func<bool> unchanged)
{
    internal Node Load { get; } = load;
    internal Node Owner { get; } = owner;
    private readonly Node[] _addressNodes = [.. addressNodes];
    internal Node[] AddressNodes { get; } = [.. addressNodes];
    internal bool Unchanged() => AddressNodes.SequenceEqual(_addressNodes) && unchanged();

    internal bool NonThrowingBeforeSearch(Function current, RetainedInterfaceSearchProof.Match search,
        Block join, HashSet<Block> removed, Cfg cfg)
    {
        if (!ReferenceEquals(current, function) || !Unchanged() ||
            !ReferenceEquals(Load.Block, search.Start) || ReferenceEquals(earlierRead, Load) ||
            !cfg.IsReachable(search.Start) || !Before(earlierRead, completedAt, equal: true) ||
            !Before(completedAt, search.Klass)) return false;
        return true;

        bool Before(Node first, Node last, bool equal = false)
        {
            if (first.Dead || last.Dead || first.Block is not { } from || last.Block is not { } to ||
                !function.Blocks.Contains(from) || !function.Blocks.Contains(to) ||
                removed.Contains(from) || ReferenceEquals(from, join) ||
                !cfg.IsReachable(from) || !cfg.IsReachable(to) ||
                from.Nodes.Count(n => ReferenceEquals(n, first)) != 1 ||
                to.Nodes.Count(n => ReferenceEquals(n, last)) != 1) return false;
            if (ReferenceEquals(first, last)) return equal;
            return ReferenceEquals(from, to)
                ? from.Nodes.IndexOf(first) < from.Nodes.IndexOf(last)
                : cfg.Dominates(from, to);
        }
    }
}
