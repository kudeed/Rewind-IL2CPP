using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    internal static bool CouldCaptureCleanupGp1Native(ProgramAnalysis program, ulong start, bool noReturn)
    {
        if (program.RangeOf(start) is not { } range || range.Start != start ||
            !program.Model.Image.TrySpan(start, 4, out _)) return false;
        ulong size = range.End - start; uint first = program.Model.Image.U32(start);
        if (noReturn) return size == 12 && first == 0xF81F0FFE;
        return size is >= 32 and <= 512 && size % 4 == 0 &&
            first is 0xA9BF4FFE or 0xA9BE57FE or 0xA9BD5FFE or 0xF81E0FFE;
    }

    internal static Func<bool>? CaptureCleanupGp1Native(ProgramAnalysis program, ulong start, bool noReturn) =>
        noReturn ? CaptureTerminatingCleanupGp1(program, start) :
        CaptureCleanupGp1Native(program, start) ?? CaptureClassInitCleanupGp1(program, start);

    // Shared only by the two new input proofs. No frame extent, write-barrier
    // permission or managed MethodInfo identity is inferred by this binding.
    private sealed class CleanupNativeBinding(ProgramAnalysis program, ElfImage image, NativeUnwindHeader header)
    {
        internal ProgramAnalysis Program => program;
        internal ElfImage Image => image;
        internal NativeUnwindHeader Header => header;
        private readonly List<Func<bool>> _checks = [];
        private readonly HashSet<ulong> _bodies = [];

        internal static CleanupNativeBinding? Capture(ProgramAnalysis program, ulong root)
        {
            if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
                program.Abi is not Aapcs64Abi || program.Helpers.At(root) != null ||
                NativeUnwindHeader.Capture(image) is not { } header) return null;
            return new(program, image, header);
        }

        internal bool Bind(ulong at, int size, bool apiUnwind = false)
        {
            if (_bodies.Contains(at)) return false; // each complete extent has one role
            bool Managed() => program.Context.IsManaged(at) ||
                program.Model.MethodsByAddress.TryGetValue(at, out var defs) && defs.Count != 0 ||
                program.Model.InstsByAddress.TryGetValue(at, out var insts) && insts.Count != 0;
            if (size is <= 0 or > 65536 || Managed() || program.RangeOf(at) is not { } range ||
                range.Start != at || range.End - at != (ulong)size ||
                CaptureCode(program, at) is not { } bytes || !RuntimeCodeReadOnly(image, range)) return false;
            Func<bool>? unwind = apiUnwind ? CaptureApiUnwind(image, range, header) :
                CaptureNonLsdaFunctionUnwind(image, range, header);
            ulong next = program.Context.NextFunctionStart(at);
            if (unwind == null || next != 0 && next < range.End) return false;
            _bodies.Add(at);
            _checks.Add(() => !Managed() && bytes() && unwind() &&
                program.Context.NextFunctionStart(at) == next && RuntimeCodeReadOnly(image, range));
            return true;
        }

        internal void Add(Func<bool> check) => _checks.Add(check);

        internal Func<bool> Seal(ulong root)
        {
            Func<bool>[] checks = [.. _checks];
            return () => ReferenceEquals(program.Model.Image, image) && program.Abi is Aapcs64Abi &&
                program.Helpers.At(root) == null && header.Unchanged() && checks.All(check => check());
        }
    }

    private static Func<bool>? CaptureTerminatingCleanupGp1(ProgramAnalysis program, ulong start)
    {
        if (!CouldCaptureCleanupGp1Native(program, start, true) ||
            program.Model.Image.U32(start) != 0xF81F0FFE ||
            A64Decoder.Decode(program.Model.Image.U32(start + 4), start + 4) is not
                { Op: A64Op.Bl, Target: > 0 } begin ||
            A64Decoder.Decode(program.Model.Image.U32(start + 8), start + 8) is not
                { Op: A64Op.Bl, Target: > 0 } terminate ||
            begin.Target == terminate.Target || CleanupNativeBinding.Capture(program, start) is not { } binding ||
            !binding.Bind(start, 12) ||
            NativeCppExceptionImports.CaptureTermination(program, binding.Header, begin.Target, terminate.Target)
                is not { } imports) return null;
        // Itanium EH 2.5: __cxa_begin_catch(void*) then std::terminate(void).
        // Both calls remain effects. The original NoReturn flag and terminator
        // remain, and the caller independently rejects every observed result.
        binding.Add(imports);
        return binding.Seal(start);
    }

    private static Func<bool>? CaptureClassInitCleanupGp1(ProgramAnalysis program, ulong start)
    {
        if (!CouldCaptureCleanupGp1Native(program, start, false) ||
            program.RangeOf(start) is not { } root) return null;
        var classes = new HashSet<ulong>(); var throws = new HashSet<ulong>();
        bool PossibleClass(ulong at)
        {
            if (program.RangeOf(at) is not { } thunk || thunk.Start != at || thunk.End - at != 4 ||
                !program.Model.Image.TrySpan(at, 4, out _) ||
                A64Decoder.Decode(program.Model.Image.U32(at), at) is not { Op: A64Op.B, Target: > 0 } b ||
                program.RangeOf(b.Target) is not { } body || body.Start != b.Target ||
                body.End - body.Start != 1060 || !program.Model.Image.TrySpan(b.Target, 4, out _) ||
                program.Model.Image.U32(b.Target) != 0xD10203FF) return false;
            classes.Add(at); return true;
        }
        bool PossibleThrow(ulong at)
        {
            if (program.Helpers.At(at) is { Kind: HelperKind.ThrowNullReference, IntArgs: 0, FloatArgs: 0,
                    NoReturn: true, ReturnsValue: false }) { throws.Add(at); return true; }
            if (program.RangeOf(at) is not { } range || range.Start != at || range.End - at != 8 ||
                !program.Model.Image.TrySpan(at, 8, out _) || program.Model.Image.U32(at) != 0xF81F0FFE ||
                A64Decoder.Decode(program.Model.Image.U32(at + 4), at + 4) is not { Op: A64Op.Bl, Target: > 0 } b ||
                program.RangeOf(b.Target) is not { } body || body.Start != b.Target || body.End - body.Start != 36)
                return false;
            throws.Add(at); return true;
        }
        bool Prove(Func<ulong, bool> runtime, Func<ulong, bool> terminal) =>
            Arm64ReceiverProof.IsUnusedArgumentOutsideReturnThroughRuntimeCalls(program.Context,
                root.Start, root.End, at => at == root.Start ? root : null, 1, 0, runtime, terminal);

        // Reject-only shape pass. The success below additionally captures the
        // complete native/ELF closure; helper names and arity never license x1.
        if (!Prove(PossibleClass, PossibleThrow) || classes.Count != 1 || throws.Count > 2 ||
            CleanupNativeBinding.Capture(program, start) is not { } binding ||
            !binding.Bind(start, checked((int)(root.End - root.Start))) ||
            !CaptureClassInitGp1Closure(binding, classes.Single())) return null;
        foreach (ulong at in throws)
            if (!CaptureCleanupGp1Terminal(binding, at)) return null;
        ulong[] classTargets = [.. classes], throwTargets = [.. throws];
        binding.Add(() => Prove(classTargets.Contains, throwTargets.Contains));
        return binding.Seal(start);
    }

    private static bool CaptureCleanupGp1Terminal(CleanupNativeBinding binding, ulong at)
    {
        ProgramAnalysis program = binding.Program; ElfImage image = binding.Image;
        if (program.Helpers.At(at) is { Kind: HelperKind.ThrowNullReference, IntArgs: 0, FloatArgs: 0,
                NoReturn: true, ReturnsValue: false } contract)
        {
            if (program.RangeOf(at) is not { } range || range.End - range.Start is 0 or > 65536 ||
                !binding.Bind(at, checked((int)(range.End - range.Start)))) return false;
            binding.Add(() => ReferenceEquals(program.Helpers.At(at), contract) &&
                contract.Kind == HelperKind.ThrowNullReference && contract.IntArgs == 0 && contract.FloatArgs == 0 &&
                contract.NoReturn && !contract.ReturnsValue);
            return true;
        }
        if (!binding.Bind(at, 8) || image.U32(at) != 0xF81F0FFE ||
            A64Decoder.Decode(image.U32(at + 4), at + 4) is not { Op: A64Op.Bl, Target: > 0 } branch ||
            !binding.Bind(branch.Target, 36)) return false;
        ulong implementation = branch.Target;
        uint[] words = Enumerable.Range(0, 9).Select(i => image.U32(implementation + (ulong)i * 4)).ToArray();
        if (words[0] != 0xA9BF4FFE || words[1] != 0xAA0003F3 || words[2] != 0x52800100 ||
            (words[4] & 0x9F00001F) != 0x90000001 || (words[5] & 0xFFC003FF) != 0x91000021 ||
            words[6] != 0xAA1F03E2 || words[7] != 0xF9000013 ||
            A64Decoder.Decode(words[3], implementation + 12) is not { Op: A64Op.Bl, Target: > 0 } allocation ||
            A64Decoder.Decode(words[8], implementation + 32) is not { Op: A64Op.Bl, Target: > 0 } throwing ||
            allocation.Target == throwing.Target ||
            NativeCppExceptionImports.Capture(program, binding.Header, allocation.Target, throwing.Target) is not { } imports)
            return false;
        // Reuses the existing independent pending-exception contract: incoming
        // x1 survives allocation, then the original ADRP X1 kills it.
        binding.Add(imports);
        return true;
    }
}
