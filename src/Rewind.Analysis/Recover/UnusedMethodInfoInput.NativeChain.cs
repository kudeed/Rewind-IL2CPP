using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    private static Func<bool>? CaptureNativeArgumentCode(ProgramAnalysis program, ulong start,
        byte register, uint returnMask, Func<ulong, bool> captureThrow, Func<ulong, bool> frozenThrow)
    {
        if (CaptureCode(program, start) is not { } rootCode || program.RangeOf(start) is not { } root)
            return null;
        // Preserve the old single-function contract, including its existing
        // accepted shapes. Only a failed entry proof tries the explicit call chain.
        if (Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(program.Context, root.Start, root.End,
                register, returnMask, captureThrow))
            return () => rootCode() &&
                Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(program.Context, root.Start, root.End,
                    register, returnMask, frozenThrow);

        var entries = new Dictionary<ulong, (FunctionRange Range, Func<bool> Code, Func<bool> Unwind)>();
        FunctionRange? CaptureRange(ulong at)
        {
            if (entries.TryGetValue(at, out var previous)) return previous.Range;
            if (entries.Count >= 32 || CaptureCode(program, at) is not { } code ||
                program.RangeOf(at) is not { } range ||
                CaptureNonLsdaFunctionUnwind(program.Model.Image, range) is not { } unwind) return null;
            entries.Add(at, (range, code, unwind));
            return range;
        }
        if (!Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(program.Context, root.Start, root.End,
                CaptureRange, register, returnMask, captureThrow)) return null;
        var captured = entries.ToArray();
        FunctionRange? FrozenRange(ulong at) =>
            entries.TryGetValue(at, out var entry) ? entry.Range : null;
        // No new target may be captured while validating. A changed child range,
        // body, FDE or CIE invalidates the proof before any input is removed.
        return () => entries.Count == captured.Length &&
            captured.All(e => entries.TryGetValue(e.Key, out var current) &&
                current.Range == e.Value.Range && ReferenceEquals(current.Code, e.Value.Code) &&
                ReferenceEquals(current.Unwind, e.Value.Unwind) && e.Value.Code() && e.Value.Unwind()) &&
            Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCalls(program.Context, root.Start, root.End,
                FrozenRange, register, returnMask, frozenThrow);
    }

    private static Func<bool>? CaptureNonLsdaFunctionUnwind(NativeImage image, FunctionRange range)
    {
        if (image is not ElfImage elf) return () => true;
        // The newly admitted chain is deliberately limited to the standard zR
        // non-LSDA profile. Do not borrow the receiver-only C++ unwind extension.
        // Bind raw FDE/CIE bytes as well as the cached FunctionRange: a stale
        // cached exception table cannot hide a changed augmentation or boundary.
        // Ordinary ELF FunctionTable rows intentionally carry UnwindInfo=0.
        // Resolve the FDE through the positive zR/no-LSDA validator instead of
        // interpreting that cached range field as a raw metadata address.
        if (range.Chained || !elf.TryGetLsdaFreeUnwindRange(range.Start, out FunctionRange unwind) ||
            unwind.Start != range.Start || unwind.End != range.End || unwind.Chained ||
            range.UnwindInfo != 0 && range.UnwindInfo != unwind.UnwindInfo) return null;
        ulong fde = unwind.UnwindInfo;
        if (fde == 0 || fde > (ulong)long.MaxValue - 8 || !image.TrySpan(fde, 17, out var header)) return null;
        uint length = BinaryPrimitives.ReadUInt32LittleEndian(header);
        uint displacement = BinaryPrimitives.ReadUInt32LittleEndian(header[4..]);
        if (length is < 13 or > 65532 || displacement == 0 || displacement > fde + 4 ||
            header[16] != 0 || fde > ulong.MaxValue - length - 4) return null;
        ulong cie = fde + 4 - displacement;
        byte[] cieProfile = [0x14, 0, 0, 0, 0, 0, 0, 0, 1, 0x7A, 0x52, 0, 1, 0x7C, 30, 1,
            0x1B, 0x0C, 31, 0, 0, 0, 0, 0];
        if (cie >= fde || fde - cie < (ulong)cieProfile.Length ||
            !image.TrySpan(cie, cieProfile.Length, out var actualCie) || !actualCie.SequenceEqual(cieProfile) ||
            !image.TrySpan(fde, checked((int)length + 4), out var actualFde)) return null;
        long begin;
        try { begin = checked((long)fde + 8 + BinaryPrimitives.ReadInt32LittleEndian(header[8..])); }
        catch (OverflowException) { return null; }
        if (begin < 0 || (ulong)begin != range.Start ||
            BinaryPrimitives.ReadUInt32LittleEndian(header[12..]) != range.End - range.Start) return null;
        byte[] fdeBytes = actualFde.ToArray();
        ImageSection[] sections = image.Sections.ToArray();
        if (!ReadOnly(cie, (ulong)cieProfile.Length) || !ReadOnly(fde, (ulong)fdeBytes.Length)) return null;
        return () => elf.TryGetLsdaFreeUnwindRange(range.Start, out FunctionRange currentUnwind) &&
            currentUnwind == unwind && image.Sections.Count == sections.Length &&
            image.Sections.Zip(sections).All(p => ReferenceEquals(p.First, p.Second)) &&
            ReadOnly(cie, (ulong)cieProfile.Length) && ReadOnly(fde, (ulong)fdeBytes.Length) &&
            image.TrySpan(cie, cieProfile.Length, out var currentCie) && currentCie.SequenceEqual(cieProfile) &&
            image.TrySpan(fde, fdeBytes.Length, out var currentFde) && currentFde.SequenceEqual(fdeBytes);

        bool ReadOnly(ulong at, ulong size)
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
}
