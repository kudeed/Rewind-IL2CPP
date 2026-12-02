using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    internal sealed record Pattern(uint[] Words, int[] Links, int[] Pages, int[] Offsets);

    internal static A64Instruction[]? Body(ElfImage image, ulong address, Pattern pattern)
    {
        if (pattern.Words.Length == 0 || pattern.Links.Concat(pattern.Pages).Concat(pattern.Offsets)
                .Any(index => (uint)index >= (uint)pattern.Words.Length) ||
            pattern.Links.Concat(pattern.Pages).Concat(pattern.Offsets).Distinct().Count() !=
                pattern.Links.Length + pattern.Pages.Length + pattern.Offsets.Length)
            throw new ArgumentException("Native body pattern has empty words or invalid/overlapping relocation indices.", nameof(pattern));
        if ((address & 3) != 0 || image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) || range.Chained ||
            range.Start != address || range.End - address != (ulong)pattern.Words.Length * 4 ||
            image.SectionAt(address) is not { IsExecutable: true } section || range.End > section.End ||
            !image.TrySpan(address, pattern.Words.Length * 4, out _)) return null;
        var code = new A64Instruction[pattern.Words.Length];
        for (int i = 0; i < code.Length; i++)
        {
            uint actual = image.U32(address + (ulong)i * 4);
            uint mask = pattern.Links.Contains(i) ? 0xFC000000u : pattern.Pages.Contains(i) ? 0x9F00001Fu
                : pattern.Offsets.Contains(i) ? 0xFFC003FFu : uint.MaxValue;
            if ((actual & mask) != (pattern.Words[i] & mask)) return null;
            code[i] = A64Decoder.Decode(actual, address + (ulong)i * 4);
            if (pattern.Links.Contains(i))
            {
                if (code[i].Op is not (A64Op.Bl or A64Op.B) || !image.IsCodeAddress(code[i].Target)) return null;
            }
            else if (code[i].Op is A64Op.B or A64Op.BCond or A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz &&
                (code[i].Target < address || code[i].Target >= range.End)) return null;
        }
        return code;
    }

}
