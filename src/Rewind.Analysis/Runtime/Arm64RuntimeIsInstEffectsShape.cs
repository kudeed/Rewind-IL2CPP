using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// The full Unity 2022.3 Android ARM64 Object::IsInst contract, including its RCW cache,
/// QueryInterface/Release, allocator callback and C++ cleanup paths. It enables an effectful
/// managed operation, never deletion of these paths or an inference that Android has no COM.
/// </summary>
internal static class Arm64RuntimeIsInstEffectsShape
{
    internal sealed record Anchors(ulong Enter, ulong Exit, ulong Callbacks)
    {
        internal Arm64CppUnwindEndpoints.Contract? Unwind { get; init; }
    }
    internal sealed record CppUnwind(ItaniumExceptionTable Table, byte[] Cfi, byte[] RawLsda);

    internal static Anchors? FromExports(Func<string, ulong?> export,
        Func<ulong, A64Instruction[]> body, Func<ulong, string?> import,
        Func<ulong, string?> symbolAtSlot, Func<ulong, string?> text, Func<ulong, bool> executable)
    {
        ulong? Target(string name)
        {
            if (export(name) is not { } at) return null;
            A64Instruction[] code = body(at);
            return code is [{ Op: A64Op.B } branch] && branch.Target != at && body(branch.Target).Length != 0
                ? branch.Target : null;
        }
        if (Target("il2cpp_monitor_enter") is not { } enter ||
            Target("il2cpp_monitor_exit") is not { } exit || enter == exit ||
            Target("il2cpp_set_memory_callbacks") is not { } setter ||
            Target("il2cpp_alloc") is not { } alloc || Target("il2cpp_free") is not { } free) return null;
        A64Instruction[] set = body(setter);
        if (set.Length != 9 || !Words(set,
                [0xAD408002, 0xF9401808, 0x3DC00001, 0, 0, 0xF9001928, 0xAD008122, 0x3D800121, 0xD65F03C0]) ||
            Literal(set[3], set[4], 9) is not { } callbacks || callbacks > ulong.MaxValue - 56 ||
            !Callback(body(alloc), callbacks, 0, 1) || !Callback(body(free), callbacks, 16, 1)) return null;
        Arm64CppUnwindEndpoints.Contract? unwind = Arm64CppUnwindEndpoints.FromExports(
            export, body, import, symbolAtSlot, text, executable);
        return unwind == null ? null : new Anchors(enter, exit, callbacks) { Unwind = unwind };
    }

    internal static bool Matches(A64Instruction[] code, Arm64ManagedIsInstShape.Contract ordinary, Anchors known,
        Func<ulong, A64Instruction[]> body, Func<ulong, ulong?> pointer, Func<ulong, string?> import,
        Func<ulong, string?> symbolAtSlot, Func<ulong, string?> text,
        Func<ulong, ulong, CppUnwind?> unwind)
    {
        if (known.Unwind == null || !Arm64ManagedIsInstShape.Matches(code, ordinary, body, pointer)) return false;
        A64Instruction[] get = body(code[28].Target), put = body(code[41].Target);
        if (!Words(get, LookupWords) || !Words(put, InsertWords) ||
            !Call(get[4], known.Enter) || !Call(get[30], known.Exit) ||
            !Call(put[6], known.Enter) || !Call(put[51], known.Exit) || !Call(put[65], known.Exit) ||
            get[35].Op != A64Op.Bl || !Call(put[68], get[35].Target) || !Call(put[69], get[35].Target) ||
            !Terminate(body(get[35].Target), import) ||
            put[38].Op != A64Op.Bl || !Callback(body(put[38].Target), known.Callbacks, 40, 2) ||
            put[67].Op != A64Op.Bl || !UnwindResume(body(put[67].Target), known.Unwind, body, import, symbolAtSlot, text)) return false;
        // Both normal and exceptional Monitor::Exit calls are retained. The allocator can
        // unwind through Exit; exceptions from the noexcept destructor terminate, as in RCW.cpp.
        return Unwind(get, unwind, "480E20930294049E08000000000000",
                   "FF9C1501090074000074088C010101000000000000000000",
                   [(0, 116, 0, 0, false), (116, 8, 140, 1, true)]) &&
               Unwind(put, unwind, "4C0E309302940495069608970A9E0C",
                   "FF9C29011C0098010000980104FC0100C8010894020180020890020188021000000100000000000000000000",
                   [(0, 152, 0, 0, false), (152, 4, 252, 0, false),
                    (200, 8, 276, 1, true), (256, 8, 272, 1, true), (264, 16, 0, 0, false)]);
    }

    private static bool Unwind(A64Instruction[] code, Func<ulong, ulong, CppUnwind?> read, string cfi, string lsda,
        (int Start, int Length, int Pad, int Action, bool CatchAll)[] expected)
    {
        ulong start = code[0].Address, end = code[^1].Address + 4;
        CppUnwind? actual = read(start, end);
        if (actual == null || !actual.Cfi.AsSpan().SequenceEqual(Convert.FromHexString(cfi)) ||
            !actual.RawLsda.AsSpan().SequenceEqual(Convert.FromHexString(lsda)) ||
            actual.Table.CallSites.Count != expected.Length) return false;
        for (int i = 0; i < expected.Length; i++)
        {
            var e = expected[i]; CallSite site = actual.Table.CallSites[i];
            if (site.Start != start + (ulong)e.Start || site.End != start + (ulong)(e.Start + e.Length) ||
                site.LandingPad != (e.Pad == 0 ? 0 : start + (ulong)e.Pad) ||
                site.Action != e.Action || site.Filter != (e.CatchAll ? 1 : 0) || site.CatchAll != e.CatchAll) return false;
        }
        return true;
    }

    private static bool Terminate(A64Instruction[] code, Func<ulong, string?> import) =>
        code.Length == 3 && code[0].Word == 0xF81F0FFE &&
        code[1].Op == A64Op.Bl && import(code[1].Target) == "__cxa_begin_catch" &&
        code[2].Op == A64Op.Bl && import(code[2].Target) == "_ZSt9terminatev";

    private static bool UnwindResume(A64Instruction[] code, Arm64CppUnwindEndpoints.Contract known,
        Func<ulong, A64Instruction[]> body,
        Func<ulong, string?> import, Func<ulong, string?> slotSymbol, Func<ulong, string?> text)
    {
        // The complete libunwind ABI entry preserves the exception object, selects ordinary/forced
        // phase two from its private words and cannot return. The public C++ rethrow ABI
        // independently binds its context and normal phase-two endpoints; the forced phase
        // must implement the full ABI schedule using the same cursor operations. Diagnostics
        // are additional identity evidence, not substitutes for these endpoint relationships.
        if (!Words(code, ResumeWords) || !Call(code[7], known.Context) || !Call(code[13], known.Phase2) ||
            code[19].Op != A64Op.Bl || !Arm64CppUnwindEndpoints.Forced(body(code[19].Target), known) ||
            Slot(code[20], code[21], 8, 8) is not { } stderr || slotSymbol(stderr) != "__sF" ||
            Literal(code[22], code[26], 1) is not { } format || text(format) != "libunwind: %s - %s\n" ||
            Literal(code[23], code[27], 2) is not { } name || text(name) != "_Unwind_Resume" ||
            Literal(code[24], code[28], 3) is not { } failure || text(failure) != "_Unwind_Resume() can't return") return false;
        return code[30].Op == A64Op.Bl && import(code[30].Target) == "fprintf" &&
            code[32].Op == A64Op.Bl && import(code[32].Target) == "fflush" &&
            code[33].Op == A64Op.Bl && import(code[33].Target) == "abort";
    }

    private static bool Callback(A64Instruction[] code, ulong callbacks, ulong offset, byte tailRegister) =>
        code.Length == 3 && Slot(code[0], code[1], 8, tailRegister) == callbacks + offset &&
        code[2].Op == A64Op.Br && code[2].Rn == tailRegister;

    private static ulong? Slot(A64Instruction page, A64Instruction load, byte pageRegister, byte valueRegister) =>
        page.Op == A64Op.Adrp && page.Rd == pageRegister &&
        load.Op == A64Op.Ldr && !load.Vector && !load.Signed && load.Mode == A64Mode.Offset &&
        load.Rn == pageRegister && load.Rd == valueRegister && load.Size == 8 && load.Imm >= 0 &&
        page.Target <= ulong.MaxValue - (ulong)load.Imm ? page.Target + (ulong)load.Imm : null;

    private static ulong? Literal(A64Instruction page, A64Instruction add, byte register) =>
        page.Op == A64Op.Adrp && page.Rd == register && add.Op == A64Op.AddImm && add.Is64 && !add.SetFlags &&
        add.Rd == register && add.Rn == register && add.Imm >= 0 &&
        page.Target <= ulong.MaxValue - (ulong)add.Imm ? page.Target + (ulong)add.Imm : null;

    private static bool Call(A64Instruction instruction, ulong target) =>
        instruction.Op == A64Op.Bl && instruction.Target == target;

    private static bool Words(A64Instruction[] code, uint[] words) =>
        code.Length == words.Length && words.Select((word, i) => word == 0 || code[i].Word == word).All(x => x);

    // Zero entries are linked calls/literals constrained above. All branches and data accesses
    // are exact, including post-return cold cleanup blocks inside the FDE.
    private static readonly uint[] LookupWords =
    [
        0xF81E0FFE, 0xA9014FF4, 0xAA0103F4, 0xAA0003F3, 0, 0xB940A268, 0x7100051F, 0x5400010B,
        0x91008269, 0xF85F812A, 0xEB14015F, 0x54000220, 0xF1000508, 0x91004129, 0x54FFFF61, 0xB940A668,
        0x7100051F, 0x5400012B, 0xF9404E69, 0x91002129, 0xF85F812A, 0xEB14015F, 0x540000C0, 0xF1000508,
        0x91004129, 0x54FFFF61, 0xAA1F03F4, 0x14000002, 0xF9400134, 0xAA1303E0, 0, 0xAA1403E0,
        0xA9414FF4, 0xF84207FE, 0xD65F03C0, 0,
    ];
    private static readonly uint[] InsertWords =
    [
        0xA9BD5FFE, 0xA90157F6, 0xA9024FF4, 0xAA0203F4, 0xAA0103F5, 0xAA0003F3, 0, 0xB940A268,
        0x7100051F, 0x5400042B, 0x91006269, 0xAA0803EA, 0xF940012B, 0xEB15017F, 0x54000460, 0xF100054A,
        0x91004129, 0x54FFFF61, 0x7100211F, 0x540002E1, 0xB940A668, 0x7100051F, 0x5400012B, 0xF9404E69,
        0xAA0803EA, 0xF940012B, 0xEB15017F, 0x540002C0, 0xF100054A, 0x91004129, 0x54FFFF61, 0xB940AA69,
        0x93407D16, 0x6B0902DF, 0x540002E1, 0xF9404E60, 0x531F7917, 0x937C7EE1, 0, 0xF9004E60,
        0xB900AA77, 0x14000011, 0x93407D08, 0x8B081269, 0x11000508, 0xA901D135, 0xB900A268, 0x52800034,
        0x14000002, 0x2A1F03F4, 0xAA1303E0, 0, 0x2A1403E0, 0xA9424FF4, 0xA94157F6, 0xA8C35FFE,
        0xD65F03C0, 0xF9404E60, 0x8B161008, 0x110006C9, 0xA9005115, 0xB900A669, 0x17FFFFF1, 0xAA0003F4,
        0xAA1303E0, 0, 0xAA1403E0, 0, 0, 0,
    ];
    private static readonly uint[] ResumeWords =
    [
        0xD503233F, 0xA9BE7BFD, 0xA9014FFC, 0x910003FD, 0xD11203FF, 0xAA0003F3, 0x9109C3E0, 0,
        0xF9400A63, 0xB50000C3, 0x9109C3E0, 0x910003E1, 0xAA1303E2, 0, 0x14000006, 0xF9400E64,
        0x9109C3E0, 0x910003E1, 0xAA1303E2, 0, 0, 0, 0, 0,
        0, 0x9104C113, 0, 0, 0, 0xAA1303E0, 0, 0xAA1303E0, 0, 0,
    ];
}
