using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

/// <summary>
/// The statically linked LLVM libunwind resume entry, authenticated by its complete native
/// body, read-only function/abort identities, context saver, and libc reporting imports.
/// This is an unwinding ABI identity, not a claim that its entry registers are unread.
/// </summary>
internal static class NativeUnwindResume
{
    // The declaration and the body are in LLVM libunwind's UnwindLevel1.c:
    // _Unwind_Resume(_Unwind_Exception*), unw_getcontext, private_1 selection of phase2/
    // forced phase2, then _LIBUNWIND_ABORT("_Unwind_Resume() can't return").
    // https://llvm.googlesource.com/llvm-project/+/refs/tags/llvmorg-7.1.0/libunwind/src/UnwindLevel1.c
    internal static bool Proves(NativeImage image, ulong address)
    {
        if ((address & 3) != 0 || image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } elf ||
            !elf.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) ||
            range.Start != address || range.Chained || range.End - address != 132 ||
            !image.TrySpan(address, 132, out _) || image.SectionAt(address) is not { IsExecutable: true } section ||
            range.End > section.End) return false;
        var c = new A64Instruction[33];
        for (int i = 0; i < c.Length; i++) c[i] = A64Decoder.Decode(image.U32(address + (ulong)i * 4), address + (ulong)i * 4);
        bool Mem(int n, A64Op op, byte to, byte from, long offset, A64Mode mode = A64Mode.Offset, byte pair = 0) =>
            c[n].Op == op && c[n].Rd == to && c[n].Rn == from && c[n].Imm == offset &&
            c[n].Mode == mode && c[n].Size == 8 && !c[n].Vector && !c[n].Signed &&
            (op is not (A64Op.Stp or A64Op.Ldp) || c[n].Ra == pair);
        bool Add(int n, byte to, byte from, long immediate) => c[n].Op == A64Op.AddImm && c[n].Is64 &&
            !c[n].SetFlags && c[n].Rd == to && c[n].Rn == from && c[n].Imm == immediate;
        bool Mov(int n, byte to, byte from) => c[n].Op == A64Op.Orr && c[n].Is64 && !c[n].SetFlags &&
            c[n].Rn == A64Instruction.Zr && c[n].Rm == from && c[n].Rd == to &&
            c[n].Amount == 0 && c[n].Shift == A64Shift.Lsl;
        bool Call(int n) => c[n].Op == A64Op.Bl && c[n].Target != 0;
        if (c[0].Word != 0xD503233F || // PACIASP, matched rather than accepting an arbitrary system instruction
            !Mem(1, A64Op.Stp, 29, A64Instruction.Sp, -32, A64Mode.PreIndex, 30) ||
            !Mem(2, A64Op.Stp, 28, A64Instruction.Sp, 16, pair: 19) ||
            !Add(3, 29, A64Instruction.Sp, 0) ||
            c[4].Op != A64Op.SubImm || !c[4].Is64 || c[4].SetFlags ||
            c[4].Rd != A64Instruction.Sp || c[4].Rn != A64Instruction.Sp || c[4].Imm != 1152 ||
            !Mov(5, 19, 0) || !Add(6, 0, A64Instruction.Sp, 624) || !Call(7) ||
            !Mem(8, A64Op.Ldr, 3, 19, 16) ||
            c[9].Op != A64Op.Cbnz || !c[9].Is64 || c[9].Rd != 3 || c[9].Target != address + 60 ||
            !Add(10, 0, A64Instruction.Sp, 624) || !Add(11, 1, A64Instruction.Sp, 0) ||
            !Mov(12, 2, 19) || !Call(13) || c[14].Op != A64Op.B || c[14].Target != address + 80 ||
            !Mem(15, A64Op.Ldr, 4, 19, 24) || !Add(16, 0, A64Instruction.Sp, 624) ||
            !Add(17, 1, A64Instruction.Sp, 0) || !Mov(18, 2, 19) || !Call(19) ||
            c[20].Op != A64Op.Adrp || c[20].Rd != 19 ||
            c[21].Op != A64Op.Adrp || c[21].Rd != 1 || !Add(22, 1, 1, c[22].Imm) ||
            !Mem(23, A64Op.Ldr, 19, 19, c[23].Imm) ||
            c[24].Op != A64Op.Adrp || c[24].Rd != 2 || !Add(25, 2, 2, c[25].Imm) ||
            c[26].Op != A64Op.Adrp || c[26].Rd != 3 || !Add(27, 3, 3, c[27].Imm) ||
            !Add(28, 0, 19, 304) || !Call(29) || !Add(30, 0, 19, 304) || !Call(31) || !Call(32)) return false;
        bool Import(ulong target, string name) => elf.ImportStubs.TryGetValue(target, out string? actual) && actual == name;
        if (!Import(c[29].Target, "fprintf") || !Import(c[31].Target, "fflush") || !Import(c[32].Target, "abort") ||
            !DataAddress(c[20], c[23].Imm, out ulong standardFiles) ||
            !elf.SlotSymbols.TryGetValue(standardFiles, out string? symbol) || symbol != "__sF" ||
            !Text(image, c[21], c[22].Imm, "libunwind: %s - %s\n") ||
            !Text(image, c[24], c[25].Imm, "_Unwind_Resume") ||
            !Text(image, c[26], c[27].Imm, "_Unwind_Resume() can't return") ||
            !ContextSaver(image, c[7].Target) || c[13].Target == c[19].Target ||
            !PhaseEntry(elf, c[13].Target, false, [c[29].Target, c[31].Target, c[32].Target], out ulong[] regular) ||
            !PhaseEntry(elf, c[19].Target, true, [c[29].Target, c[31].Target, c[32].Target], out ulong[] forced) ||
            !regular.SequenceEqual(forced)) return false;
        return true;
    }

    private static bool DataAddress(A64Instruction page, long offset, out ulong address)
    {
        address = 0;
        if (offset is < 0 or > 4095 || page.Target > ulong.MaxValue - (ulong)offset) return false;
        address = page.Target + (ulong)offset;
        return true;
    }

    private static bool Text(NativeImage image, A64Instruction page, long offset, string value)
    {
        if (!DataAddress(page, offset, out ulong address) || !image.IsMapped(address, value.Length + 1) ||
            image.SectionAt(address) is not { IsWritable: false, IsExecutable: false } section ||
            address + (ulong)value.Length + 1 > section.End) return false;
        return image.TryCString(address, value.Length + 1) == value;
    }

    private static bool ContextSaver(NativeImage image, ulong address)
    {
        // The complete leaf writes exactly the AArch64 unw_context_t: x0-x30/SP/PC,
        // d0-d31, then returns zero. It has no branch, call, load or hidden input.
        // Unlike an ordinary callee it deliberately reads volatile registers too.
        if ((address & 3) != 0 || !image.TrySpan(address, 156, out _) || image.SectionAt(address) is not { IsExecutable: true } section ||
            address + 156 > section.End || image.U32(address) != 0xD503245F) return false; // BTI c
        A64Instruction At(int n) => A64Decoder.Decode(image.U32(address + (ulong)n * 4), address + (ulong)n * 4);
        bool Store(int n, byte register, long offset, bool vector, bool pair)
        {
            A64Instruction i = At(n);
            return i.Op == (pair ? A64Op.Stp : A64Op.Str) && i.Rn == 0 && i.Rd == register &&
                i.Imm == offset && i.Size == 8 && i.Mode == A64Mode.Offset && i.Vector == vector &&
                !i.Signed && (!pair || i.Ra == register + 1);
        }
        for (byte r = 0; r < 30; r += 2)
            if (!Store(1 + r / 2, r, 8L * r, vector: false, pair: true)) return false;
        if (!Store(16, 30, 240, vector: false, pair: false) ||
            At(17).Word != 0x910003E1 || // mov x1, sp
            !Store(18, 1, 248, vector: false, pair: false) ||
            !Store(19, 30, 256, vector: false, pair: false)) return false;
        for (byte r = 0; r < 30; r += 2)
            if (!Store(20 + r / 2, r, 272 + 8L * r, vector: true, pair: true)) return false;
        return Store(35, 30, 512, vector: true, pair: false) && Store(36, 31, 520, vector: true, pair: false) &&
            At(37).Word == 0xD2800000 && At(38).Word == 0xD65F03C0;
    }

    private static bool PhaseEntry(ElfImage image, ulong address, bool forced, ulong[] reporting, out ulong[] roles)
    {
        roles = [];
        if ((address & 3) != 0 || !image.TryGetLsdaFreeUnwindRange(address, out FunctionRange range) || range.Start != address ||
            range.Chained || range.End - address != (forced ? 244UL : 308UL) ||
            image.SectionAt(address) is not { IsExecutable: true } section || range.End > section.End ||
            !image.TrySpan(address, (int)(range.End - address), out _)) return false;
        // Complete instruction templates for the two phase2 bodies. Only link-time call/page
        // relocations and the offsets of the independently checked reporting literals vary.
        // These words contain no game target, method address, or input-image hash.
        uint[] words = forced
            ? [
            0xD503233F,0xD10203FF,0xA9057BFD,0xA90657F6,0xA9074FF4,0x910143FD,0xAA0103F5,0xAA0003E1,
            0xAA0403F4,0xAA1503E0,0xAA0303F3,0xAA0203F6,0x94000000,0xAA1503E0,0x94000000,0x7100041F,
            0x5400024A,0xF94002C2,0x52800020,0x52800341,0xAA1603E3,0xAA1503E4,0xAA1403E5,0xD63F0260,
            0xA9474FF4,0xA94657F6,0xA9457BFD,0x910203FF,0xD50323BF,0xD65F03C0,0xAA1503E0,0x94000000,
            0x7100001F,0x54FFFE0D,0x910023E1,0xAA1503E0,0x94000000,0x35FFFE60,0xF94002C2,0x52800020,
            0x52800141,0xAA1603E3,0xAA1503E4,0xAA1403E5,0xD63F0260,0x35FFFD60,0xF94013E8,0xB4FFFDE8,
            0xF94002C2,0x52800020,0x52800141,0xAA1603E3,0xAA1503E4,0xD63F0100,0x7100201F,0x54FFFCE0,
            0x71001C1F,0x54FFFBE1,0xAA1503E0,0x94000000,0x17FFFFE2]
            : [
            0xD503233F,0xD10203FF,0xA9057BFD,0xA90657F6,0xA9074FF4,0x910143FD,0xAA0103F3,0xAA0003E1,
            0xAA0203F4,0xAA1303E0,0x94000000,0xAA1303E0,0x94000000,0x340005C0,0x52800055,0x528000D6,
            0x14000004,0xAA1303E0,0x94000000,0x34000500,0x37F80640,0xD10023A2,0xAA1303E0,0x12800021,
            0x94000000,0x910003E1,0xAA1303E0,0x94000000,0x35000540,0xF9400FE8,0xB4FFFE68,0xF85F83A9,
            0xF9400E8A,0x52800020,0xF9400282,0xAA1403E3,0xAA1303E4,0xEB0A013F,0x1A9502C1,0xD63F0100,
            0x7100201F,0x54000321,0xF85F83A8,0xF9400E89,0xEB09011F,0x54FFFC81,0x90000013,0x90000001,
            0x91000021,0xF9400273,0x90000002,0x91000042,0x90000003,0x91000063,0x9104C260,0x94000000,
            0x9104C260,0x94000000,0x94000000,0x528000A0,0xA9474FF4,0xA94657F6,0xA9457BFD,0x910203FF,
            0xD50323BF,0xD65F03C0,0x71001C1F,0x54000061,0xAA1303E0,0x94000000,0x52800040,0xA9474FF4,
            0xA94657F6,0xA9457BFD,0x910203FF,0xD50323BF,0xD65F03C0];
        var code = new A64Instruction[words.Length];
        for (int n = 0; n < words.Length; n++)
        {
            ulong at = address + 4UL * (ulong)n;
            uint actual = image.U32(at);
            uint mask = words[n] == 0x94000000 ? 0xFC000000
                : !forced && (n is 46 or 47 or 50 or 52) ? 0x9F00001F
                : !forced && (n is 48 or 49 or 51 or 53) ? 0xFFC003FF : uint.MaxValue;
            if ((actual & mask) != (words[n] & mask)) return false;
            code[n] = A64Decoder.Decode(actual, at);
            if (code[n].IsBranch && code[n].Op != A64Op.Ret &&
                (code[n].Target < address || code[n].Target >= range.End)) return false;
            if (code[n].Op == A64Op.Bl && !image.IsCodeAddress(code[n].Target)) return false;
        }
        if (forced)
        {
            if (code[14].Target != code[31].Target) return false;
            roles = [code[12].Target, code[14].Target, code[36].Target, code[59].Target];
        }
        else
        {
            if (code[12].Target != code[18].Target || code[55].Target != reporting[0] ||
                code[57].Target != reporting[1] || code[58].Target != reporting[2] ||
                !DataAddress(code[46], code[49].Imm, out ulong files) ||
                !image.SlotSymbols.TryGetValue(files, out string? name) || name != "__sF" ||
                !Text(image, code[47], code[48].Imm, "libunwind: %s - %s\n") ||
                !Text(image, code[50], code[51].Imm, "unwind_phase2") ||
                !Text(image, code[52], code[53].Imm,
                    "during phase1 personality function said it would stop here, but now in phase2 it did not stop here")) return false;
            roles = [code[10].Target, code[12].Target, code[27].Target, code[69].Target];
        }
        return roles.Distinct().Count() == roles.Length;
    }
}
