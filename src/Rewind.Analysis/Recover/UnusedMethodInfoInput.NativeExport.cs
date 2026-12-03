using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // The cached Exports dictionary alone is not the original API identity. Bind
    // its unique current ELF64 callable symbol and all raw lookup metadata. Hash
    // the bounded tables once per contract instead of copying them per alias.
    private sealed class NativeRuntimeExport(ElfImage image, string name, ulong entry,
        ImageSection symbols, ImageSection strings, ImageSection[] sections, byte[] symbolHash, byte[] stringHash,
        Func<bool> dynamicBinding)
    {
        internal ulong Entry => entry;

        internal static NativeRuntimeExport? Capture(ElfImage image, string name)
        {
            if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
                !image.Exports.TryGetValue(name, out ulong entry) || entry == 0 || (entry & 3) != 0) return null;
            ImageSection[] syms = image.Sections.Where(s => s.Name == ".dynsym").Take(2).ToArray();
            ImageSection[] strs = image.Sections.Where(s => s.Name == ".dynstr").Take(2).ToArray();
            if (syms.Length != 1 || strs.Length != 1 || syms[0].Size is < 48 or > 1_572_864 ||
                syms[0].Size % 24 != 0 || strs[0].Size is 0 or > 2_097_152 ||
                !NativeMetadataReadOnly(image, syms[0].Va, syms[0].Size) ||
                !NativeMetadataReadOnly(image, strs[0].Va, strs[0].Size) ||
                !image.TrySpan(syms[0].Va, checked((int)syms[0].Size), out var table) ||
                !image.TrySpan(strs[0].Va, checked((int)strs[0].Size), out var names)) return null;
            if (CaptureDynamicTable(image, syms[0], strs[0]) is not { } dynamicBinding) return null;
            byte[] needle = Encoding.ASCII.GetBytes(name + "\0");
            int matches = 0;
            for (int at = 0; at < table.Length; at += 24)
            {
                ReadOnlySpan<byte> row = table.Slice(at, 24);
                uint offset = BinaryPrimitives.ReadUInt32LittleEndian(row);
                if (offset >= (uint)names.Length) return null;
                if (needle.Length > names.Length - (int)offset || !names.Slice((int)offset, needle.Length).SequenceEqual(needle)) continue;
                ushort section = BinaryPrimitives.ReadUInt16LittleEndian(row[6..]);
                // GLOBAL FUNC, default visibility and a defined ordinary section.
                // The public entry in this contract is the complete one-B thunk.
                if (++matches != 1 || row[4] != 0x12 || row[5] != 0 || section is 0 or >= 0xFF00 ||
                    BinaryPrimitives.ReadUInt64LittleEndian(row[8..]) != entry ||
                    BinaryPrimitives.ReadUInt64LittleEndian(row[16..]) != 4) return null;
            }
            return matches == 1 ? new(image, name, entry, syms[0], strs[0], image.Sections.ToArray(),
                SHA256.HashData(table), SHA256.HashData(names), dynamicBinding) : null;
        }

        private static Func<bool>? CaptureDynamicTable(ElfImage image, ImageSection symbols, ImageSection strings)
        {
            ImageSection[] named = image.Sections.Where(s => s.Name == ".dynamic").Take(2).ToArray();
            if (named.Length != 1 || named[0].Size is < 16 or > 65536 || named[0].Size % 16 != 0 ||
                !ReadableDynamic(image, named[0]) ||
                !image.TrySpan(named[0].Va, checked((int)named[0].Size), out var bytes)) return null;
            var tags = new Dictionary<ulong, ulong>(); bool terminated = false;
            for (int at = 0; at < bytes.Length; at += 16)
            {
                ulong tag = BinaryPrimitives.ReadUInt64LittleEndian(bytes[at..]);
                if (tag == 0) { terminated = true; break; }
                if (tag is 5 or 6 or 10 or 11 &&
                    !tags.TryAdd(tag, BinaryPrimitives.ReadUInt64LittleEndian(bytes[(at + 8)..]))) return null;
            }
            if (!terminated || tags.Count != 4 || tags[6] != symbols.Va || tags[5] != strings.Va ||
                tags[11] != 24 || tags[10] != strings.Size) return null;
            byte[] snapshot = bytes.ToArray();
            return () => ReadableDynamic(image, named[0]) && image.TrySpan(named[0].Va, snapshot.Length, out var current) &&
                current.SequenceEqual(snapshot);
        }

        private static bool ReadableDynamic(ElfImage image, ImageSection dynamic)
        {
            if (dynamic.Va > ulong.MaxValue - dynamic.Size) return false;
            // ELF .dynamic is commonly SHF_WRITE inside RELRO. Its contents are
            // retained and frozen, not treated as executable or as a writable API body.
            foreach (ImageSection section in image.Sections)
                if (section.Size != 0 && section.Va < dynamic.End && section.End > dynamic.Va &&
                    ((section.Flags & SectionFlags.Read) == 0 ||
                     (section.Flags & (SectionFlags.Execute | SectionFlags.ZeroFill)) != 0)) return false;
            return true;
        }

        internal bool Unchanged() => dynamicBinding() && image.Exports.TryGetValue(name, out ulong current) && current == entry &&
            image.Sections.Count == sections.Length && image.Sections.Zip(sections).All(p => ReferenceEquals(p.First, p.Second)) &&
            NativeMetadataReadOnly(image, symbols.Va, symbols.Size) && NativeMetadataReadOnly(image, strings.Va, strings.Size) &&
            image.TrySpan(symbols.Va, checked((int)symbols.Size), out var table) &&
            SHA256.HashData(table).AsSpan().SequenceEqual(symbolHash) &&
            image.TrySpan(strings.Va, checked((int)strings.Size), out var names) &&
            SHA256.HashData(names).AsSpan().SequenceEqual(stringHash);
    }
}
