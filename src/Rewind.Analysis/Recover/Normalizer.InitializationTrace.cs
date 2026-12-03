using System.Globalization;
using Rewind.Analysis.Ir;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    // Diagnostic opt-in only. The caller selects exact original method addresses; no trace by default.
    private static readonly HashSet<ulong> InitializationTraceAddresses = ParseInitializationTraceAddresses();

    private static HashSet<ulong> ParseInitializationTraceAddresses()
    {
        var result = new HashSet<ulong>();
        foreach (string text in (Environment.GetEnvironmentVariable("REWIND_INITIALIZATION_TRACE") ?? "").Split(',', StringSplitOptions.TrimEntries | StringSplitOptions.RemoveEmptyEntries))
        {
            string hex = text.StartsWith("0x", StringComparison.OrdinalIgnoreCase) ? text[2..] : text;
            if (ulong.TryParse(hex, NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out ulong address)) result.Add(address);
        }
        return result;
    }

    private bool InitializationReject(string reason, Node? node = null, Block? block = null)
    {
        TraceInitialization(reason, node, block);
        return false;
    }

    private void TraceInitialization(string reason, Node? node = null, Block? block = null)
    {
        if (!InitializationTraceAddresses.Contains(_fn.Address)) return;
        block ??= node?.Block;
        Console.Error.WriteLine($"[initialization 0x{_fn.Address:X}] {reason}; block={block?.Id} native=0x{block?.Start:X} scope={block?.Scope}");
        if (node == null) return;
        var seen = new HashSet<Node>();
        var work = new Queue<(Node Value, int Depth)>();
        work.Enqueue((node, 0));
        while (work.Count > 0 && seen.Count < 24)
        {
            var (value, depth) = work.Dequeue();
            if (!seen.Add(value)) continue;
            Console.Error.WriteLine($"[initialization 0x{_fn.Address:X}]   node %{value.Id} B{value.Block?.Id} dead={value.Dead}: {Function.Describe(value)}");
            if (depth < 4) foreach (Node input in value.In) work.Enqueue((input, depth + 1));
        }
    }
}
