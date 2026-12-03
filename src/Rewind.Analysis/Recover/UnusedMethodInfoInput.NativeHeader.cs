using System.Buffers.Binary;
using System.Security.Cryptography;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // One hash/section epoch is shared by every function in a single proof.
    // Do not copy the large raw index once for every nested native call.
    private sealed class NativeUnwindHeader(ElfImage image, ulong address, int count,
        int length, ImageSection[] sections, byte[] hash)
    {
        internal static NativeUnwindHeader? Capture(ElfImage image)
        {
            ImageSection[] named = image.Sections.Where(s => s.Name == ".eh_frame_hdr").Take(2).ToArray();
            if (named.Length != 1 || named[0].Va > (ulong)long.MaxValue - int.MaxValue ||
                named[0].Size < 12 || !image.TrySpan(named[0].Va, 12, out var header) ||
                header[0] != 1 || header[1] != 0x1B || header[2] != 3 || header[3] != 0x3B) return null;
            uint n = BinaryPrimitives.ReadUInt32LittleEndian(header[8..]);
            if (n is 0 or > 1_000_000) return null;
            int size = checked(12 + (int)n * 8);
            if ((ulong)size > named[0].Size || !NativeMetadataReadOnly(image, named[0].Va, (ulong)size) ||
                !image.TrySpan(named[0].Va, size, out var bytes)) return null;
            long previous = -1;
            for (int i = 0; i < (int)n; i++)
            {
                long start = (long)named[0].Va + BinaryPrimitives.ReadInt32LittleEndian(bytes[(12 + i * 8)..]);
                // Strict order independently proves uniqueness, including duplicates
                // silently omitted by the parser's cached dictionaries/range list.
                if (start <= 0 || start <= previous) return null;
                previous = start;
            }
            return new NativeUnwindHeader(image, named[0].Va, (int)n, size,
                image.Sections.ToArray(), SHA256.HashData(bytes));
        }

        internal bool Maps(ElfImage expectedImage, ulong start, ulong fde) =>
            TryFde(expectedImage, start, out ulong mapped) && mapped == fde;

        internal bool TryFde(ElfImage expectedImage, ulong start, out ulong fde)
        {
            fde = 0;
            if (!ReferenceEquals(expectedImage, image) || start > (ulong)long.MaxValue ||
                !image.TrySpan(address, length, out var bytes)) return false;
            int lo = 0, hi = count;
            while (lo < hi)
            {
                int mid = lo + (hi - lo) / 2;
                long found = (long)address + BinaryPrimitives.ReadInt32LittleEndian(bytes[(12 + mid * 8)..]);
                if (found < (long)start) lo = mid + 1; else hi = mid;
            }
            if (lo == count) return false;
            int at = 12 + lo * 8;
            long mappedStart = (long)address + BinaryPrimitives.ReadInt32LittleEndian(bytes[at..]);
            long mappedFde = (long)address + BinaryPrimitives.ReadInt32LittleEndian(bytes[(at + 4)..]);
            if (mappedStart != (long)start || mappedFde <= 0) return false;
            fde = (ulong)mappedFde;
            return true;
        }

        internal bool Unchanged() => image.Sections.Count == sections.Length &&
            image.Sections.Zip(sections).All(p => ReferenceEquals(p.First, p.Second)) &&
            NativeMetadataReadOnly(image, address, (ulong)length) &&
            image.TrySpan(address, length, out var current) && SHA256.HashData(current).AsSpan().SequenceEqual(hash);
    }

    private static bool NativeMetadataReadOnly(NativeImage image, ulong at, ulong size)
    {
        if (size == 0 || at > ulong.MaxValue - size) return false;
        bool covered = false;
        foreach (ImageSection section in image.Sections)
        {
            if (section.Size == 0) continue;
            if (section.Va > ulong.MaxValue - section.Size) return false;
            if (section.Va >= at + size || section.End <= at) continue;
            if ((section.Flags & SectionFlags.Read) == 0 ||
                (section.Flags & (SectionFlags.Write | SectionFlags.Execute | SectionFlags.ZeroFill)) != 0)
                return false;
            covered |= section.Va <= at && section.End >= at + size;
        }
        return covered;
    }
}
