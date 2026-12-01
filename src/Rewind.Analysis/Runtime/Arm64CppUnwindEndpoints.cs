using Rewind.Analysis.Arm64;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Binds the hidden unwind endpoints through the public C++ rethrow ABI. This is endpoint identity,
/// not a claim to recover the whole libunwind implementation. No-FDE assembly getcontext is only
/// named by the ABI-anchored call relationship; no invented extent or adjacent function is read.
/// </summary>
internal static class Arm64CppUnwindEndpoints
{
    internal sealed record Contract(ulong Context, ulong Phase2, ulong InitLocal, ulong Step,
        ulong ProcInfo, ulong InstallContext);

    internal static Contract? FromExports(Func<string, ulong?> export, Func<ulong, A64Instruction[]> body,
        Func<ulong, string?> import, Func<ulong, string?> symbolAtSlot, Func<ulong, string?> text,
        Func<ulong, bool> executable)
    {
        if (export("__cxa_rethrow") is not { } entry) return null;
        A64Instruction[] rethrow = body(entry);
        // The public entry obtains the current exception, forms its underlying unwind-exception
        // pointer at +0x60, updates the catch bookkeeping and passes that same pointer in x0.
        if (!Words(rethrow, RethrowWords) ||
            !Named(rethrow[6], "__cxa_get_globals", import) ||
            !Named(rethrow[9], "_ZSt9terminatev", import) ||
            !Named(rethrow[30], "__cxa_get_globals", import) ||
            rethrow[6].Target != rethrow[30].Target || rethrow[28].Op != A64Op.Bl ||
            rethrow[57].Op != A64Op.Bl || body(rethrow[57].Target).Length == 0 ||
            !Named(rethrow[58], "__cxa_call_unexpected", import)) return null;
        A64Instruction[] raise = body(rethrow[28].Target);
        if (!Words(raise, RaiseWords)) return null;
        int[] links = [7, 11, 13, 18, 23, 40, 46];
        if (links.Any(i => raise[i].Op != A64Op.Bl || !executable(raise[i].Target)) ||
            raise[13].Target != raise[18].Target ||
            links.Select(i => raise[i].Target).Distinct().Count() != 6) return null;
        // Raise and resume use the same captured context and phase-two entry. The first call
        // is a leaf assembly endpoint without an FDE in the original Android image.
        A64Instruction[] phase = body(raise[46].Target);
        if (!Words(phase, PhaseWords) || !Call(phase[10], raise[11].Target) ||
            !Call(phase[12], raise[13].Target) || !Call(phase[18], raise[13].Target) ||
            !Call(phase[24], raise[40].Target) || !Call(phase[27], raise[23].Target) ||
            phase[65].Op != A64Op.Bl || !executable(phase[65].Target) ||
            !PhaseDiagnostic(phase, import, symbolAtSlot, text)) return null;
        return new Contract(raise[7].Target, raise[46].Target, raise[11].Target,
            raise[13].Target, raise[23].Target, phase[65].Target);
    }

    internal static bool Forced(A64Instruction[] code, Contract known) =>
        Words(code, ForcedWords) && Call(code[12], known.InitLocal) && Call(code[14], known.Step) &&
        Call(code[19], known.ProcInfo) && Call(code[42], known.InstallContext);

    private static bool PhaseDiagnostic(A64Instruction[] code, Func<ulong, string?> import,
        Func<ulong, string?> symbolAtSlot, Func<ulong, string?> text) =>
        Slot(code[46], code[47], 8, 8) is { } stream && symbolAtSlot(stream) == "__sF" &&
        Literal(code[48], code[52], 1) is { } format && text(format) == "libunwind: %s - %s\n" &&
        Literal(code[49], code[53], 2) is { } name && text(name) == "unwind_phase2" &&
        Literal(code[50], code[54], 3) is { } failure &&
        text(failure) == "during phase1 personality function said it would stop here, but now in phase2 it did not stop here" &&
        Named(code[56], "fprintf", import) && Named(code[58], "fflush", import) && Named(code[59], "abort", import);

    private static bool Named(A64Instruction call, string name, Func<ulong, string?> import) =>
        call.Op == A64Op.Bl && import(call.Target) == name;
    private static bool Call(A64Instruction call, ulong target) => call.Op == A64Op.Bl && call.Target == target;
    private static bool Words(A64Instruction[] code, uint[] words) =>
        code.Length == words.Length && words.Select((word, i) => word == 0 || code[i].Word == word).All(x => x);

    private static ulong? Slot(A64Instruction page, A64Instruction load, byte pageRegister, byte valueRegister) =>
        page.Op == A64Op.Adrp && page.Rd == pageRegister && load.Op == A64Op.Ldr &&
        !load.Vector && !load.Signed && load.Mode == A64Mode.Offset && load.Rn == pageRegister &&
        load.Rd == valueRegister && load.Size == 8 && load.Imm >= 0 &&
        page.Target <= ulong.MaxValue - (ulong)load.Imm ? page.Target + (ulong)load.Imm : null;

    private static ulong? Literal(A64Instruction page, A64Instruction add, byte register) =>
        page.Op == A64Op.Adrp && page.Rd == register && add.Op == A64Op.AddImm && add.Is64 && !add.SetFlags &&
        add.Rd == register && add.Rn == register && add.Imm >= 0 &&
        page.Target <= ulong.MaxValue - (ulong)add.Imm ? page.Target + (ulong)add.Imm : null;

    // Linked calls and immutable diagnostic literals are the zero entries. All instruction
    // schedules, exception fields, phase flags, branches and direct endpoint relationships are exact.
    private static readonly uint[] RethrowWords =
    [
        0xD503233F, 0xA9BC7BFD, 0xF9000BF7, 0xA90257F6, 0xA9034FF4, 0x910003FD, 0, 0xF9400014,
        0xB5000054, 0, 0xAA1403F3, 0xF8460E68, 0xD2856015, 0xF2A86575, 0xF2C9C8F5, 0xF2E86995,
        0x9278DD16, 0xEB1502DF, 0x54000101, 0xB9403A88, 0x4B0803E8, 0xB9003A88, 0xB9400808, 0x11000508,
        0xB9000808, 0x14000002, 0xF900001F, 0xAA1303E0, 0, 0xF9400277, 0, 0x9278DEE8,
        0xEB15011F, 0xD1018268, 0x54000221, 0xB85D8269, 0x7100013F, 0x5A895529, 0x11000529, 0xB81D8269,
        0xF9400009, 0xEB08013F, 0x54000060, 0xF81D0269, 0xF9000008, 0xB9400808, 0x51000508, 0xB9000808,
        0xEB1502DF, 0x54FFFB01, 0x14000006, 0xF9400009, 0xB5FFFAA9, 0xF9000008, 0xEB1502DF, 0x54FFFA41,
        0xF9401680, 0, 0,
    ];
    private static readonly uint[] RaiseWords =
    [
        0xD503233F, 0xA9BE7BFD, 0xA9014FFC, 0x910003FD, 0xD11343FF, 0xAA0003F3, 0x9109C3E0, 0,
        0x910003E0, 0x9109C3E1, 0xA9017E7F, 0, 0x910003E0, 0, 0x350000C0, 0x528000A0,
        0x14000021, 0x910003E0, 0, 0x34FFFF80, 0x37F80380, 0x910003E0, 0xD10123A1, 0,
        0x35000300, 0xF85D03A8, 0xB4FFFEE8, 0xF9400262, 0x910003E4, 0x52800020, 0x52800021, 0xAA1303E3,
        0xD63F0100, 0x7100201F, 0x54FFFDE0, 0x7100181F, 0x54000181, 0x910003E0, 0xD10143A2, 0x12800021,
        0, 0xF85B03A8, 0x9109C3E0, 0x910003E1, 0xAA1303E2, 0xF9000E68, 0, 0x14000002,
        0x52800060, 0x911343FF, 0xA9414FFC, 0xA8C27BFD, 0xD50323BF, 0xD65F03C0,
    ];
    private static readonly uint[] PhaseWords =
    [
        0xD503233F, 0xD10203FF, 0xA9057BFD, 0xA90657F6, 0xA9074FF4, 0x910143FD, 0xAA0103F3, 0xAA0003E1,
        0xAA1303E0, 0xAA0203F4, 0, 0xAA1303E0, 0, 0x340005E0, 0x52800055, 0x528000D6,
        0x14000004, 0xAA1303E0, 0, 0x34000520, 0x37F805C0, 0xD10023A2, 0x12800021, 0xAA1303E0,
        0, 0x910003E1, 0xAA1303E0, 0, 0x350004C0, 0xF9400FE8, 0xB4FFFE68, 0xF85F83A9,
        0xF9400E8A, 0xF9400282, 0x52800020, 0xAA1403E3, 0xEB0A013F, 0x1A9502C1, 0xAA1303E4, 0xD63F0100,
        0x7100201F, 0x540002A1, 0xF85F83A8, 0xF9400E89, 0xEB09011F, 0x54FFFC81, 0, 0,
        0, 0, 0, 0x9104C113, 0, 0, 0, 0xAA1303E0,
        0, 0xAA1303E0, 0, 0, 0x528000A0, 0x14000006, 0x71001C1F, 0x54000061,
        0xAA1303E0, 0, 0x52800040, 0xA9474FF4, 0xA94657F6, 0xA9457BFD, 0x910203FF, 0xD50323BF,
        0xD65F03C0,
    ];
    private static readonly uint[] ForcedWords =
    [
        0xD503233F, 0xD10203FF, 0xA9057BFD, 0xA90657F6, 0xA9074FF4, 0x910143FD, 0xAA0103F5, 0xAA0003E1,
        0xAA1503E0, 0xAA0403F4, 0xAA0303F3, 0xAA0203F6, 0, 0xAA1503E0, 0, 0x7100001F,
        0x5400038D, 0x910023E1, 0xAA1503E0, 0, 0x350003E0, 0xF94002C2, 0x52800020, 0x52800141,
        0xAA1603E3, 0xAA1503E4, 0xAA1403E5, 0xD63F0260, 0x350002E0, 0xF94013E8, 0xB4FFFDE8, 0xF94002C2,
        0x52800020, 0x52800141, 0xAA1603E3, 0xAA1503E4, 0xD63F0100, 0x7100201F, 0x54FFFCE0, 0x71001C1F,
        0x54000161, 0xAA1503E0, 0, 0x17FFFFE2, 0xF94002C2, 0x52800020, 0x52800341, 0xAA1603E3,
        0xAA1503E4, 0xAA1403E5, 0xD63F0260, 0xA9474FF4, 0xA94657F6, 0xA9457BFD, 0x910203FF, 0xD50323BF,
        0xD65F03C0,
    ];
}
