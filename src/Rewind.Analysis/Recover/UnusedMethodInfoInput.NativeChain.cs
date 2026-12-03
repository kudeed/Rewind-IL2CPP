using System.Buffers.Binary;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    private static Func<bool>? CaptureNativeArgumentCode(ProgramAnalysis program, ulong start,
        byte register, uint returnMask, Func<ulong, bool> captureThrow, Func<ulong, bool> frozenThrow,
        Action<string>? diagnostic = null, bool requireRootKill = false)
    {
        Func<bool>? Refuse(string reason) { diagnostic?.Invoke(reason); return null; }
        if (CaptureCode(program, start) is not { } rootCode || program.RangeOf(start) is not { } root)
            return Refuse("native-root-code-or-range-rejected");
        // Preserve the old single-function contract, including its existing
        // accepted shapes. Only a failed entry proof tries the explicit call chain.
        if (!requireRootKill && Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(program.Context, root.Start, root.End,
                register, returnMask, captureThrow))
            return () => rootCode() &&
                Arm64ReceiverProof.IsUnusedArgumentOutsideReturn(program.Context, root.Start, root.End,
                    register, returnMask, frozenThrow);

        // Pair results retain both GP lanes. Their metadata register is removable
        // only through actual root overwrite; no outside-return RET permission.
        bool Prove(Func<ulong, FunctionRange?> rangeOf, Func<ulong, bool> knownThrow,
            Func<ulong, bool>? unaryRuntimeCall = null)
        {
            if (register != 0 && unaryRuntimeCall != null)
                return requireRootKill
                    ? Arm64ReceiverProof.IsKilledArgumentThroughRuntimeCalls(program.Context, root.Start, root.End,
                        rangeOf, register, unaryRuntimeCall, knownThrow)
                    : Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughRuntimeCalls(program.Context, root.Start, root.End,
                        rangeOf, register, returnMask, unaryRuntimeCall, knownThrow);
            return requireRootKill
                ? Arm64ReceiverProof.IsKilledArgumentThroughCalls(program.Context, root.Start, root.End,
                    rangeOf, register, knownThrow)
                : Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughCallsAcyclic(program.Context, root.Start, root.End,
                    rangeOf, register, returnMask, knownThrow);
        }

        // This reject-only pass reads existing native ranges and helper contracts.
        // Do not scan the full ELF index for a body which already uses the argument.
        // A success grants nothing: capture and reprove the complete frozen closure below.
        bool PotentialThrow(ulong at) => program.Helpers.At(at) is
            { IntArgs: 0, FloatArgs: 0, NoReturn: true, ReturnsValue: false,
                Kind: HelperKind.ThrowNullReference or HelperKind.ThrowIndexOutOfRange };
        if (!Prove(program.RangeOf, PotentialThrow, at => PotentialUnaryRuntimeCall(program, at)))
            return Refuse("native-chain-precheck-rejected");

        NativeUnwindHeader? header = null;
        if (program.Model.Image is ElfImage elf)
        {
            header = NativeUnwindHeader.Capture(elf);
            if (header == null) return Refuse("native-raw-header-rejected");
        }
        var entries = new Dictionary<ulong, (FunctionRange Range, Func<bool> Code, Func<bool> Unwind)>();
        FunctionRange? CaptureRange(ulong at)
        {
            if (entries.TryGetValue(at, out var previous)) return previous.Range;
            if (entries.Count >= 32 || CaptureCode(program, at) is not { } code ||
                program.RangeOf(at) is not { } range)
            {
                diagnostic?.Invoke($"native-closure-code-or-range-rejected:0x{at:X}");
                return null;
            }
            if (CaptureNonLsdaFunctionUnwind(program.Model.Image, range, header) is not { } unwind)
            {
                diagnostic?.Invoke($"native-closure-unwind-rejected:0x{at:X}");
                return null;
            }
            entries.Add(at, (range, code, unwind));
            return range;
        }
        NativeClassInitApi? unaryApi = null;
        bool CaptureUnaryRuntimeCall(ulong at)
        {
            if (header == null || !PotentialUnaryRuntimeCall(program, at)) return false;
            unaryApi ??= NativeClassInitApi.Capture(program, header);
            return unaryApi?.CaptureCall(at) == true;
        }
        if (!Prove(CaptureRange, captureThrow, CaptureUnaryRuntimeCall))
            return Refuse("native-frozen-closure-rejected");
        Func<bool> runtimeEpoch = unaryApi?.Seal() ?? (() => true);
        bool FrozenUnaryRuntimeCall(ulong at) => unaryApi?.Allows(at) == true;
        var captured = entries.ToArray();
        FunctionRange? FrozenRange(ulong at) =>
            entries.TryGetValue(at, out var entry) ? entry.Range : null;
        // No new target may be captured while validating. A changed child range,
        // body, FDE or CIE invalidates the proof before any input is removed.
        return () => (header == null || header.Unchanged()) && runtimeEpoch() && entries.Count == captured.Length &&
            captured.All(e => entries.TryGetValue(e.Key, out var current) &&
                current.Range == e.Value.Range && ReferenceEquals(current.Code, e.Value.Code) &&
                ReferenceEquals(current.Unwind, e.Value.Unwind) && e.Value.Code() && e.Value.Unwind()) &&
            Prove(FrozenRange, frozenThrow, FrozenUnaryRuntimeCall);
    }

    private static Func<bool>? CaptureNonLsdaFunctionUnwind(NativeImage image, FunctionRange range,
        NativeUnwindHeader? sharedHeader = null)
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
        NativeUnwindHeader? headerBinding = sharedHeader ?? NativeUnwindHeader.Capture(elf);
        if (headerBinding == null || !headerBinding.Maps(elf, range.Start, fde)) return null;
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
        if (!NativeMetadataReadOnly(image, cie, (ulong)cieProfile.Length) ||
            !NativeMetadataReadOnly(image, fde, (ulong)fdeBytes.Length)) return null;
        return () => (sharedHeader != null || headerBinding.Unchanged()) &&
            elf.TryGetLsdaFreeUnwindRange(range.Start, out FunctionRange currentUnwind) &&
            currentUnwind == unwind && image.Sections.Count == sections.Length &&
            image.Sections.Zip(sections).All(p => ReferenceEquals(p.First, p.Second)) &&
            NativeMetadataReadOnly(image, cie, (ulong)cieProfile.Length) &&
            NativeMetadataReadOnly(image, fde, (ulong)fdeBytes.Length) &&
            image.TrySpan(cie, cieProfile.Length, out var currentCie) && currentCie.SequenceEqual(cieProfile) &&
            image.TrySpan(fde, fdeBytes.Length, out var currentFde) && currentFde.SequenceEqual(fdeBytes);
    }
}
