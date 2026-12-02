using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Metadata;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// A complete ARM64 value-writer proof. Helper names and a sixteen-byte field size do not establish
/// the overload: all four GP inputs, the field-address call, the two-word store, the original typed
/// barrier, and the balanced native frame must have these meanings throughout the entire FDE.
/// </summary>
public static class Arm64RuntimeFieldValueWrites
{
    private enum Meaning { Unknown, Instance, Field, Low, High, Zero, Sixteen, Address, FieldType, Saved }
    private readonly record struct Word(Meaning Kind, int Register = -1);

    public static bool IsIntegerPairWrite(ProgramAnalysis program, ulong address, HelperInfo helper)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            program.Model.Version < MetaVersion.V29_0 || program.Context.IsManaged(address) ||
            program.Helpers.At(address) != helper ||
            !Abi(helper, HelperKind.WriteInstanceFieldData, 4, false) ||
            !CompleteBody(image, address, 256, out FunctionRange body) ||
            program.Context.NextFunctionStart(address) is var next && next != 0 && next < body.End)
            return false;

        var registers = new Word[31];
        registers[0] = new(Meaning.Instance); registers[1] = new(Meaning.Field);
        registers[2] = new(Meaning.Low); registers[3] = new(Meaning.High);
        for (int r = 19; r <= 30; r++) registers[r] = new(Meaning.Saved, r);
        var stack = new Dictionary<int, Word>();
        int sp = 0, phase = 0;

        Word Read(int register) => register == A64Instruction.Zr ? new(Meaning.Zero)
            : register is >= 0 and <= 30 ? registers[register] : default;
        bool Write(int register, Word value)
        {
            // X18 is platform-reserved. Unknown values cannot acquire a useful meaning by copying.
            if (register is < 0 or > 30 or 18 || value.Kind == Meaning.Unknown) return false;
            registers[register] = value;
            return true;
        }
        bool External(ulong target) => target != 0 && (target < body.Start || target >= body.End) &&
            !program.Context.IsManaged(target) && image.SectionAt(target) is { IsExecutable: true };
        void Clobber()
        {
            for (int r = 0; r <= 18; r++) registers[r] = default;
            registers[30] = default;
        }
        bool FrameMemory(A64Instruction instruction)
        {
            bool load = instruction.Op is A64Op.Ldr or A64Op.Ldp;
            bool pair = instruction.Op is A64Op.Stp or A64Op.Ldp;
            int count = pair ? 2 : 1;
            if (instruction.Rn != A64Instruction.Sp || instruction.Size != 8 ||
                instruction.Vector || instruction.Signed || !instruction.Is64 ||
                instruction.Mode == A64Mode.RegOffset || instruction.Imm is < -512 or > 512 ||
                (instruction.Imm & 7) != 0 ||
                instruction.Rd is < 19 or > 30 || pair && (instruction.Ra is < 19 or > 30 ||
                    instruction.Ra == instruction.Rd))
                return false;
            // The decoder also names non-temporal pairs and unprivileged scalar accesses with
            // these operations. Keep this proof on ordinary LDR/STR and temporal LDP/STP encodings.
            if (pair && ((instruction.Word >> 23) & 3) == 0) return false;
            if (!pair && !(instruction.Op == A64Op.Str &&
                    ((instruction.Word & 0xFFC00000U) == 0xF9000000U ||
                     (instruction.Word & 0xFFE00C00U) == 0xF8000C00U) ||
                instruction.Op == A64Op.Ldr &&
                    ((instruction.Word & 0xFFC00000U) == 0xF9400000U ||
                     (instruction.Word & 0xFFE00C00U) == 0xF8400400U)))
                return false;
            int delta = (int)instruction.Imm;
            if (instruction.Mode == A64Mode.PreIndex)
            {
                if (load || delta >= 0 || (delta & 15) != 0 || sp + delta < -512) return false;
                sp += delta;
            }
            else if (instruction.Mode == A64Mode.PostIndex &&
                     (!load || delta <= 0 || (delta & 15) != 0 || sp + delta > 0))
                return false;
            int at = sp + (instruction.Mode == A64Mode.Offset ? delta : 0);
            if (at < sp || at + count * 8 > 0) return false;
            for (int part = 0; part < count; part++)
            {
                int register = part == 0 ? instruction.Rd : instruction.Ra, slot = at + part * 8;
                if (load)
                {
                    if (!stack.Remove(slot, out Word saved) ||
                        saved != new Word(Meaning.Saved, register) || !Write(register, saved)) return false;
                }
                else
                {
                    Word value = Read(register);
                    if (value != new Word(Meaning.Saved, register) || !stack.TryAdd(slot, value)) return false;
                }
            }
            if (instruction.Mode == A64Mode.PostIndex)
            {
                sp += delta;
                if (stack.Keys.Any(slot => slot < sp)) return false;
            }
            return true;
        }

        for (ulong pc = body.Start; pc < body.End; pc += 4)
        {
            A64Instruction instruction = A64Decoder.Decode(image.U32(pc), pc);
            if (instruction.Vector || instruction.SetFlags) return false;
            switch (instruction.Op)
            {
                case A64Op.Orr when instruction.Is64 && instruction.Rn == A64Instruction.Zr &&
                    instruction.Shift == A64Shift.Lsl && instruction.Amount == 0:
                    if (!Write(instruction.Rd, Read(instruction.Rm))) return false;
                    break;
                case A64Op.MovZ when instruction.Amount == 0 && instruction.Imm is 0 or 16:
                    if (!Write(instruction.Rd, new(instruction.Imm == 0 ? Meaning.Zero : Meaning.Sixteen)))
                        return false;
                    break;
                case A64Op.Str or A64Op.Stp or A64Op.Ldr or A64Op.Ldp
                    when instruction.Rn == A64Instruction.Sp:
                    if (!FrameMemory(instruction)) return false;
                    break;
                case A64Op.Bl:
                    if ((sp & 15) != 0 || !External(instruction.Target)) return false;
                    if (phase == 0 && Read(0).Kind == Meaning.Field && Read(1).Kind == Meaning.Sixteen &&
                        CompleteBody(image, instruction.Target, 4, out FunctionRange assertion) &&
                        assertion.End - assertion.Start == 4 && image.U32(assertion.Start) == 0xD65F03C0U)
                    {
                        // The complete size-assertion callee is RET. No unexamined assertion body
                        // or extra effect is skipped. Conservatively forget caller-saved registers.
                        Clobber(); phase = 1;
                    }
                    else if (phase == 1 && Read(0).Kind == Meaning.Instance && Read(1).Kind == Meaning.Field &&
                        program.Helpers.At(instruction.Target) is { } pointer &&
                        Abi(pointer, HelperKind.GetInstanceFieldDataPointer, 2, true))
                    {
                        Clobber(); registers[0] = new(Meaning.Address); phase = 2;
                    }
                    else return false;
                    break;
                case A64Op.Stp when phase == 2 && instruction.Is64 && !instruction.Signed &&
                    instruction.Size == 8 && instruction.Mode == A64Mode.Offset && instruction.Imm == 0 &&
                    (instruction.Word & 0xFFC00000U) == 0xA9000000U &&
                    Read(instruction.Rn).Kind == Meaning.Address &&
                    Read(instruction.Rd).Kind == Meaning.Low && Read(instruction.Ra).Kind == Meaning.High:
                    phase = 3;
                    break;
                case A64Op.Ldr when phase == 3 && instruction.Is64 && !instruction.Signed &&
                    instruction.Size == 8 && instruction.Mode == A64Mode.Offset && instruction.Imm == 8 &&
                    (instruction.Word & 0xFFC00000U) == 0xF9400000U &&
                    Read(instruction.Rn).Kind == Meaning.Field:
                    // FieldInfo.type follows its name pointer in the supported LP64 metadata layout.
                    if (!Write(instruction.Rd, new(Meaning.FieldType))) return false;
                    phase = 4;
                    break;
                case A64Op.B when pc + 4 == body.End && phase == 4 && External(instruction.Target) &&
                    Read(0).Kind == Meaning.FieldType && Read(1).Kind == Meaning.Address &&
                    Read(2).Kind == Meaning.Zero && sp == 0 && stack.Count == 0 &&
                    program.Helpers.At(instruction.Target) is { } barrier &&
                    Abi(barrier, HelperKind.WriteBarrierForType, 3, false):
                    for (int r = 19; r <= 30; r++)
                        if (registers[r] != new Word(Meaning.Saved, r)) return false;
                    // The original barrier tail remains part of the proved native helper. A managed
                    // assignment supplies target-runtime GC field semantics; this is no no-op claim.
                    return true;
                default:
                    return false;
            }
        }
        return false;
    }

    private static bool Abi(HelperInfo helper, HelperKind kind, int integers, bool returnsValue) =>
        helper.Kind == kind && helper.IntArgs == integers && helper.FloatArgs == 0 &&
        !helper.NoReturn && helper.ReturnsValue == returnsValue && !helper.BufferFirst && !helper.IsDouble;

    private static bool CompleteBody(ElfImage image, ulong address, int limit, out FunctionRange range)
    {
        range = default;
        if ((address & 3) != 0 || !image.TryGetLsdaFreeUnwindRange(address, limit, out FunctionRange exact) ||
            exact.Chained || exact.Start != address || exact.End <= address ||
            ((exact.End - address) & 3) != 0 ||
            image.SectionAt(address) is not { IsExecutable: true } section || exact.End > section.End ||
            !image.TrySpan(address, checked((int)(exact.End - address)), out _)) return false;
        range = exact;
        return true;
    }
}
