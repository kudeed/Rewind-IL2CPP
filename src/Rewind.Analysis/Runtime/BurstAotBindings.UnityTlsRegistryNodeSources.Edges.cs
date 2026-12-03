using System.Buffers.Binary;
using System.Collections.Frozen;
using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private sealed class UnityDirectEdgeIndex
    {
        internal bool Indexed;
        internal FrozenDictionary<ulong, FrozenSet<ulong>>? Sources;
    }
    private static readonly ConditionalWeakTable<ElfImage, UnityDirectEdgeIndex> UnityDirectEdges = new();

    // Shared by complete-owner source/domain proofs. The optional exception is a caller-proved
    // full return bridge, never a list of "trusted" PCs. It receives (branch site, interior target)
    // and is checked afresh; only the immutable original edge index is cached.
    private static bool UnityClosedOwnerEntryEdges(ElfImage image, FunctionRange owner,
        Func<ulong, ulong, bool>? approvedExternalReturn = null)
    {
        if (!image.TryGetLsdaFreeUnwindRange(owner.Start, 1048576, out FunctionRange exact) ||
            exact.Start != owner.Start || exact.End != owner.End || exact.Chained ||
            !UnityDirectEdgeSources(image, out var edges)) return false;
        foreach (var (target, sources) in edges!)
        {
            if (target <= owner.Start || target >= owner.End) continue;
            foreach (ulong site in sources)
                if ((site < owner.Start || site >= owner.End) &&
                    (approvedExternalReturn == null || !approvedExternalReturn(site, target))) return false;
        }
        return true;
    }

    private static bool UnityDirectEdgeSources(ElfImage image,
        out FrozenDictionary<ulong, FrozenSet<ulong>>? sources)
    {
        var cache = UnityDirectEdges.GetValue(image, _ => new());
        lock (cache)
        {
            if (!cache.Indexed)
            {
                cache.Sources = BuildUnityDirectEdgeSources(image);
                cache.Indexed = true;
            }
            sources = cache.Sources;
            return sources != null;
        }
    }

    private static FrozenDictionary<ulong, FrozenSet<ulong>>? BuildUnityDirectEdgeSources(ElfImage image)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return null;
        var incoming = new Dictionary<ulong, HashSet<ulong>>();
        foreach (ImageSection section in image.Sections.Where(s => s.IsExecutable))
        {
            if (section.End < section.Va || (section.Va & 3) != 0 || (section.Size & 3) != 0 ||
                section.Size > int.MaxValue || !image.TrySpan(section.Va, (int)section.Size, out var bytes))
                return null;
            for (int offset = 0; offset < bytes.Length; offset += 4)
            {
                uint word = BinaryPrimitives.ReadUInt32LittleEndian(bytes[offset..]);
                if ((word & 0x7c000000u) != 0x14000000u &&
                    (word & 0xff000010u) != 0x54000000u &&
                    (word & 0x7e000000u) != 0x34000000u &&
                    (word & 0x7e000000u) != 0x36000000u) continue;
                ulong pc = section.Va + (uint)offset;
                A64Instruction instruction = A64Decoder.Decode(word, pc);
                if (instruction.Op is not (A64Op.B or A64Op.Bl or A64Op.BCond or
                    A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz)) return null;
                if (!incoming.TryGetValue(instruction.Target, out var sites))
                    incoming[instruction.Target] = sites = [];
                sites.Add(pc);
            }
        }
        return incoming.ToFrozenDictionary(pair => pair.Key, pair => pair.Value.ToFrozenSet());
    }
}
