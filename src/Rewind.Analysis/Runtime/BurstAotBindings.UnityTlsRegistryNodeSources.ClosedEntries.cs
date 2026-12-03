using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    private sealed partial class UnityRegistrySourceAnalysis
    {
        private bool EntryAddressesClosed()
        {
            var owners = new Dictionary<ulong, FunctionRange>();
            foreach (ulong entry in _closedEntries)
            {
                if (!image.TryGetLsdaFreeUnwindRange(entry, MaxFunctionBytes, out FunctionRange range) ||
                    range.Start != entry || range.Chained || range.End <= entry) return false;
                owners[entry] = range;
            }
            foreach (var function in _functions.Values)
            {
                if (function == null) return false;
                owners[function.Range.Start] = function.Range;
            }
            var intervals = new List<(ulong Start, ulong End)>();
            foreach (var (entry, owner) in owners)
            {
                Func<ulong, ulong, bool>? returns = null;
                if (_functions.TryGetValue(entry, out RegistryFunction? function) && function != null)
                    returns = (site, target) => function.IslandReturns.Contains((site, target));
                if (!UnityClosedOwnerEntryEdges(image, owner, returns)) return false;
                // A constant-source initializer may be called through its real entry: its entry
                // arguments were already unknown. No analysed owner admits an unmodelled middle
                // root. A parameterised constructor additionally requires a closed entry itself.
                ulong first = _closedEntries.Contains(entry) ? owner.Start : owner.Start + 4;
                if (first < owner.End) intervals.Add((first, owner.End));
            }

            var merged = new List<(ulong Start, ulong End)>();
            foreach (var interval in intervals.OrderBy(i => i.Start).ThenBy(i => i.End))
            {
                if (merged.Count == 0 || interval.Start > merged[^1].End) merged.Add(interval);
                else merged[^1] = (merged[^1].Start, Math.Max(merged[^1].End, interval.End));
            }
            (ulong Address, int Size)[] targets = merged.Select(i =>
                (Address: i.Start, Size: checked((int)(i.End - i.Start)))).ToArray();
            bool IsBodyAddress(ulong address)
            {
                int lo = 0, hi = targets.Length;
                while (lo < hi)
                {
                    int mid = (lo + hi) / 2;
                    if (targets[mid].Address <= address) lo = mid + 1; else hi = mid;
                }
                return lo > 0 && address - targets[lo - 1].Address < (uint)targets[lo - 1].Size;
            }
            // Exports, literal/relocated code pointers and formed code addresses would introduce
            // additional incoming contexts. Parameterised entries and every owner's interior are
            // protected, rather than silently treating an unreachable instruction as unreachable
            // from arbitrary external machine-code entry points.
            if (image.Exports.Values.Any(IsBodyAddress)) return false;
            var visited = new HashSet<(ulong, ulong)>();
            foreach (ImageSection section in image.Sections)
            {
                if (section.Size < 8 || !visited.Add((section.Va, section.End))) continue;
                if (section.Size > int.MaxValue || !image.TrySpan(section.Va, (int)section.Size, out var bytes))
                    return false;
                for (int offset = 0; offset <= bytes.Length - 8; offset++)
                    if (IsBodyAddress(BinaryPrimitives.ReadUInt64LittleEndian(bytes[offset..]))) return false;
            }

            // Reuse the conservative constant-address propagation of the private-cell proof.
            // Scan every ADR/ADRP origin, including other pages plus constant derivatives. No
            // owner is approved here: an exact code address, escape or unresolved sensitive-page
            // use fails closure. The usual valid AOT object/ABI domain excludes fabricated integer
            // function pointers and memory corruption; actual address-bearing inputs are checked.
            var enclosing = new HashSet<(ulong Start, ulong End)>();
            foreach (ImageSection section in image.Sections.Where(s => s.IsExecutable))
            {
                if (section.Size > int.MaxValue || !image.TrySpan(section.Va, (int)section.Size, out var bytes))
                    return false;
                for (int offset = 0; offset <= bytes.Length - 4; offset += 4)
                {
                    uint word = BinaryPrimitives.ReadUInt32LittleEndian(bytes[offset..]);
                    if ((word & 0x1f000000u) != 0x10000000u) continue;
                    ulong pc = section.Va + (uint)offset;
                    A64Instruction origin = A64Decoder.Decode(word, pc);
                    if (origin.Op is not (A64Op.Adr or A64Op.Adrp) ||
                        !UnityScalarAddressUses(image, origin, targets, enclosing, _ => false, null))
                        return false;
                }
            }
            return true;
        }
    }
}
