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

        if (program.RangeOf(start) is not { } rootRange || rootRange.Start != start) return null;
        // Exact complete cleanup profiles, independent of frame-extent permission.
        // 152 bytes: the original W1 kill at 17; alternate paths return at 35 or
        // reach the independently bound argumentless-null/pending throw tail.
        // 188 bytes: the two normal incoming-live arms kill X1 at 10 or 16.
        // The branch at 8 bypasses only the first arm; it must still pass 16.
        // 156 bytes: normal work first overwrites X1 with LDR [X8,#0x30] at 11.
        // None reads/saves incoming X1 before these kills. The remaining live
        // paths only return or reach the same independently bound throw tail.
        // Used caller x1 outputs still reject. Every original call/store remains.
        uint[] shape = (rootRange.End - start) switch
        {
            152 =>
            [
                0xA9BF4FFE, 0xF9400408, 0xAA0003F3, 0xB9400108, 0x36F80388,
                0xF9400A68, 0xF9400108, 0xF9401508, 0xB4000388, 0xF9400E69,
                0xF9400120, 0xB4000320, 0xB9401908, 0xB940B009, 0x6B09011F,
                0x54000221, 0x12800008, 0x12800001, 0x39032C1F, 0x3903241F,
                0xB900AC08, 0, 0xF9400E68, 0xF9400100, 0xB4000180,
                0xBD40A800, 0x5E21D800, 0, 0xF9400E68, 0xF9400100,
                0xB40000C0, 0, 0xF9400260, 0xB5000080, 0xA8C14FFE,
                0xD65F03C0, 0, 0
            ],
            188 =>
            [
                0xA9BF4FFE, 0xF9400408, 0xAA0003F3, 0xB9400108, 0x36F804A8,
                0xF9400A68, 0xF9400108, 0x3940E108, 0x34000088, 0x52800020,
                0xAA1F03E1, 0, 0xF9400E68, 0xF9400100, 0xB40003E0,
                0xF8020C1F, 0xAA1F03E1, 0, 0xF9400A68, 0xF9400108,
                0xF9401900, 0xB4000300, 0x2A1F03E1, 0xAA1F03E2, 0,
                0xF9400A68, 0xF9400108, 0xF9402100, 0, 0x90018188,
                0xF941ED08, 0xF9400100, 0, 0xB4000180, 0xF9400A68,
                0x90018189, 0xF9400108, 0xF941E929, 0x91010101, 0xF9400122,
                0, 0xF9400260, 0xB5000080, 0xA8C14FFE, 0xD65F03C0, 0, 0
            ],
            156 =>
            [
                0xA9BF4FFE, 0xF9400408, 0xAA0003F3, 0xB9400108, 0x36F803A8,
                0xF9400A68, 0xF9400108, 0xF9401509, 0xB40003A9, 0xF9400920,
                0xB4000360, 0xF9401901, 0x2A1F03E2, 0, 0xF9400E68,
                0xF9400100, 0xB40002A0, 0xF9400A68, 0xB9406009, 0xF9400108,
                0xB9403908, 0x6B09011F, 0x54000161, 0x2A1F03E1, 0,
                0xF9400E68, 0xF9400100, 0xB4000140, 0x39416408, 0x3901601F,
                0x35000068, 0x2A1F03E1, 0, 0xF9400260, 0xB5000080,
                0xA8C14FFE, 0xD65F03C0, 0, 0
            ],
            _ => []
        };
        if (shape.Length == 0) return null;
        int byteCount = shape.Length * 4;
        // Reject by the bounded bytes before hashing any ELF metadata.
        if (!image.TrySpan(start, byteCount, out var raw)) return null;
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
                    instruction.Target >= start && instruction.Target < start + (ulong)byteCount ||
                    !Arm64ReceiverProof.ExactDirectTransfer(image, pc, instruction.Target, false)) return null;
                targets.Add(instruction.Target);
            }
        }
        if (targets.Count != (byteCount == 188 ? 8 : 5) || targets.Distinct().Count() != targets.Count ||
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
        if (!BindBody(start, byteCount)) return null;

        ulong nullThrow = targets[^2], pending = targets[^1];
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
