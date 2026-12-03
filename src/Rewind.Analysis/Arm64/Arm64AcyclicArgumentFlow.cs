namespace Rewind.Analysis.Arm64;

/// <summary>
/// The bounded native graph visited while one incoming argument is still live.
/// A kill or exact no-return path has no outgoing edge. A layout-backward edge
/// may join an earlier terminal; an edge to an active DFS node is a real cycle.
/// </summary>
internal sealed class Arm64AcyclicArgumentFlow
{
    private readonly Dictionary<ulong, List<ulong>> _successors = [];
    private int _edges;

    internal void AddNode(ulong address) => _successors.TryAdd(address, []);
    internal void AddEdge(ulong from, ulong to)
    {
        AddNode(from); AddNode(to);
        _successors[from].Add(to);
        _edges++;
    }

    internal bool IsAcyclic(ulong entry)
    {
        if (_successors.Count is 0 or > 256 || _edges > 512 || !_successors.ContainsKey(entry)) return false;
        var colors = new Dictionary<ulong, byte>();
        return Visit(entry) && colors.Count == _successors.Count;

        bool Visit(ulong address)
        {
            if (colors.TryGetValue(address, out byte color)) return color == 2;
            if (!_successors.TryGetValue(address, out List<ulong>? successors)) return false;
            colors.Add(address, 1); // gray: active on this path, not a completed shared suffix
            foreach (ulong target in successors)
                if (!Visit(target)) return false;
            colors[address] = 2; // black: a completed acyclic suffix may be shared
            return true;
        }
    }
}
