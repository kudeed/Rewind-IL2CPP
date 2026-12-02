using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>Complete, unambiguous, file-backed ARM64 function bodies for contract proofs.</summary>
internal sealed class Arm64CompleteHelperBodies
{
    private readonly NativeImage _image;
    private readonly Dictionary<ulong, A64Instruction[]> _decoded = [];
    internal Dictionary<ulong, int> Sizes { get; } = [];

    internal Arm64CompleteHelperBodies(NativeImage image, Func<ulong, bool> isManaged, IEnumerable<ulong>? knownEntries = null)
    {
        _image = image;
        if (image.Arch != CpuArch.Arm64) return;
        var ends = new Dictionary<ulong, ulong>();
        var rejected = new HashSet<ulong>();
        foreach (FunctionRange range in image.FunctionTable)
        {
            if (range.Chained || range.End <= range.Start || isManaged(range.Start)) { rejected.Add(range.Start); continue; }
            if (ends.TryGetValue(range.Start, out ulong old) && old != range.End) rejected.Add(range.Start);
            else if (!ends.ContainsKey(range.Start)) ends.Add(range.Start, range.End);
        }
        ulong[] entries = image.FunctionTable.Select(f => f.Start).Concat(image.Exports.Values).Concat(image.Symbols.Keys).Concat(knownEntries ?? []).Distinct().Order().ToArray();
        foreach (var (start, end) in ends)
        {
            if (rejected.Contains(start) || (start & 3) != 0 || end <= start || end - start > 0x10000 || (end - start) % 4 != 0 ||
                !image.IsMapped(start, (int)(end - start))) continue;
            int next = Array.BinarySearch(entries, start);
            next = next < 0 ? ~next : next + 1;
            if (next < entries.Length && entries[next] < end) continue;
            // A partially overlapping writable/zero-fill/executable alias is ambiguous too.
            var sections = image.Sections.Where(s => s.Va < end && start < s.End).ToArray();
            if (sections.Length != 1 || sections[0].Va > start || sections[0].End < end ||
                (sections[0].Flags & (SectionFlags.Read | SectionFlags.Execute)) != (SectionFlags.Read | SectionFlags.Execute) ||
                (sections[0].Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) != 0) continue;
            Sizes.Add(start, (int)(end - start));
        }
    }

    internal A64Instruction[] Body(ulong at)
    {
        if (_decoded.TryGetValue(at, out A64Instruction[]? cached)) return cached;
        if (!Sizes.TryGetValue(at, out int size) || !_image.TrySpan(at, size, out ReadOnlySpan<byte> bytes)) return [];
        var body = new A64Instruction[size / 4];
        for (int i = 0; i < body.Length; i++)
            body[i] = A64Decoder.Decode(System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(bytes[(i * 4)..]), at + (ulong)i * 4);
        _decoded.Add(at, body);
        return body;
    }

    internal static bool TailBranch(A64Instruction instruction) =>
        instruction.Op == A64Op.B && (instruction.Word & 0xFC000000U) == 0x14000000U;

    // BTI c is an entry guard, not an argument or return-address transformation.
    // Do not strip arbitrary A64Op.Nop instructions: PAC and other hints share that opcode.
    internal static ulong? BranchAlias(A64Instruction[] body)
    {
        int offset = body.Length == 2 && body[0].Word == 0xD503245FU ? 1 : 0;
        return body.Length == offset + 1 && TailBranch(body[offset]) ? body[offset].Target : null;
    }

    internal ulong ResolveBranch(ulong at)
    {
        var seen = new HashSet<ulong>();
        for (int depth = 0; depth < 8 && seen.Add(at); depth++)
        {
            if (!Sizes.TryGetValue(at, out int size)) return 0;
            A64Instruction[] body = Body(at);
            if (body.Length * 4 != size) return 0;
            if (BranchAlias(body) is not { } target) return at;
            at = target;
        }
        return 0;
    }

    internal bool ReadOnlyBytes(ulong at, ReadOnlySpan<byte> expected)
    {
        if (at > ulong.MaxValue - (ulong)expected.Length || !_image.TrySpan(at, expected.Length, out ReadOnlySpan<byte> actual)) return false;
        int size = expected.Length;
        var sections = _image.Sections.Where(s => s.Va < at + (ulong)size && at < s.End).ToArray();
        return sections.Length == 1 && sections[0].Va <= at && at + (ulong)size <= sections[0].End &&
            (sections[0].Flags & SectionFlags.Read) != 0 && !sections[0].IsExecutable &&
            (sections[0].Flags & (SectionFlags.Write | SectionFlags.ZeroFill)) == 0 && actual.SequenceEqual(expected);
    }
}
