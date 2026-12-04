using System.Buffers.Binary;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // Shares only the existing conservative source-DAG and native epoch machinery.
    // This is a new incoming-register proof, independent of every frame-extent
    // witness. It neither identifies a managed MethodInfo nor grants memory bounds.
    internal static bool PureCleanupGpInput(Function function, Node root) => PureCapturedPhi(function, root);

    internal static Func<bool>? CaptureCleanupGp1Native(ProgramAnalysis program, ulong start)
    {
        if (program.Model.Image is not ElfImage image || image.Arch != CpuArch.Arm64 ||
            image.PointerSize != 8 || program.Abi is not Aapcs64Abi ||
            program.Helpers.At(start) != null || Managed(start)) return null;

        // Every incoming-live path is covered by this complete profile:
        // 0..16 do not read x1; 17 is MOVN W1,#0 (a complete GP overwrite).
        // The other branches reach 32..35 (no x1 read, ordinary RET), the
        // argumentless null throw at 36, or the independently proved throw at 37.
        // The caller separately rejects every observed x1 result of this call.
        // Nothing after the overwrite becomes pure: all five calls remain effects.
        uint[] shape =
        [
            0xA9BF4FFE, 0xF9400408, 0xAA0003F3, 0xB9400108, 0x36F80388,
            0xF9400A68, 0xF9400108, 0xF9401508, 0xB4000388, 0xF9400E69,
            0xF9400120, 0xB4000320, 0xB9401908, 0xB940B009, 0x6B09011F,
            0x54000221, 0x12800008, 0x12800001, 0x39032C1F, 0x3903241F,
            0xB900AC08, 0, 0xF9400E68, 0xF9400100, 0xB4000180,
            0xBD40A800, 0x5E21D800, 0, 0xF9400E68, 0xF9400100,
            0xB40000C0, 0, 0xF9400260, 0xB5000080, 0xA8C14FFE,
            0xD65F03C0, 0, 0
        ];
        // Reject by the bounded bytes before hashing any ELF metadata.
        if (!image.TrySpan(start, shape.Length * 4, out var raw)) return null;
        var targets = new List<ulong>();
        for (int i = 0; i < shape.Length; i++)
        {
            uint word = BinaryPrimitives.ReadUInt32LittleEndian(raw[(i * 4)..]);
            if (shape[i] != 0) { if (word != shape[i]) return null; }
            else
            {
                ulong pc = start + (ulong)i * 4;
                var instruction = A64Decoder.Decode(word, pc);
                if (instruction.Op != A64Op.Bl || instruction.Target == 0 ||
                    instruction.Target >= start && instruction.Target < start + 152 ||
                    !Arm64ReceiverProof.ExactDirectTransfer(image, pc, instruction.Target, false)) return null;
                targets.Add(instruction.Target);
            }
        }
        if (targets.Count != 5 || targets.Distinct().Count() != 5 ||
            NativeUnwindHeader.Capture(image) is not { } header) return null;
        var checks = new List<Func<bool>> { header.Unchanged };
        bool Managed(ulong at) => program.Context.IsManaged(at) ||
            program.Model.MethodsByAddress.TryGetValue(at, out var definitions) && definitions.Count != 0 ||
            program.Model.InstsByAddress.TryGetValue(at, out var instances) && instances.Count != 0;
        bool BindBody(ulong at, int size)
        {
            if (Managed(at) || program.RangeOf(at) is not { } range || range.End - at != (ulong)size ||
                CaptureCode(program, at) is not { } code || !RuntimeCodeReadOnly(image, range) ||
                CaptureNonLsdaFunctionUnwind(image, range, header) is not { } unwind) return false;
            ulong next = program.Context.NextFunctionStart(at);
            if (next != 0 && next < range.End) return false;
            checks.Add(() => !Managed(at) && code() && unwind() &&
                program.Context.NextFunctionStart(at) == next && RuntimeCodeReadOnly(image, range));
            return true;
        }
        if (!BindBody(start, 152)) return null;

        ulong nullThrow = targets[3], pending = targets[4];
        if (program.Helpers.At(nullThrow) is not
            { Kind: HelperKind.ThrowNullReference, IntArgs: 0, FloatArgs: 0,
              NoReturn: true, ReturnsValue: false } nullContract ||
            program.RangeOf(nullThrow) is not { } nullRange ||
            nullRange.End - nullRange.Start is 0 or > 65536 ||
            !BindBody(nullThrow, checked((int)(nullRange.End - nullRange.Start)))) return null;
        checks.Add(() => ReferenceEquals(program.Helpers.At(nullThrow), nullContract) &&
            nullContract.Kind == HelperKind.ThrowNullReference && nullContract.IntArgs == 0 &&
            nullContract.FloatArgs == 0 && nullContract.NoReturn && !nullContract.ReturnsValue);

        // The helper registry's broad Throw(2) signature is not permission to trim
        // x1. Follow the actual two-instruction thunk and the complete native body.
        if (!BindBody(pending, 8) || image.U32(pending) != 0xF81F0FFE ||
            A64Decoder.Decode(image.U32(pending + 4), pending + 4) is not
                { Op: A64Op.Bl, Target: > 0 } branch ||
            branch.Target == pending || !BindBody(branch.Target, 36)) return null;
        ulong implementation = branch.Target;
        uint[] words = Enumerable.Range(0, 9).Select(i => image.U32(implementation + (ulong)i * 4)).ToArray();
        if (words[0] != 0xA9BF4FFE || words[1] != 0xAA0003F3 || words[2] != 0x52800100 ||
            (words[4] & 0x9F00001F) != 0x90000001 || // ADRP X1: actual overwrite after allocation
            (words[5] & 0xFFC003FF) != 0x91000021 || // ADD X1,X1,#uimm12, no shift
            words[6] != 0xAA1F03E2 || words[7] != 0xF9000013 ||
            A64Decoder.Decode(words[3], implementation + 12) is not { Op: A64Op.Bl, Target: > 0 } allocation ||
            A64Decoder.Decode(words[8], implementation + 32) is not { Op: A64Op.Bl, Target: > 0 } throwing ||
            allocation.Target == throwing.Target ||
            NativeCppExceptionImports.Capture(program, header, allocation.Target, throwing.Target) is not { } imports)
            return null;
        // __cxa_allocate_exception(size_t) consumes x0 only. The call is retained;
        // its possible exception/termination remains an effect. x1 stays live until
        // the original ADRP. __cxa_throw is identified independently, never guessed.
        checks.Add(imports);
        Func<bool>[] frozen = checks.ToArray();
        return () => ReferenceEquals(program.Model.Image, image) && program.Abi is Aapcs64Abi &&
            program.Helpers.At(start) == null && frozen.All(check => check());
    }
}
