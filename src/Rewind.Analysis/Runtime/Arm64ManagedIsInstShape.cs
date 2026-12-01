using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// An API-anchored IsInst implementation, registered separately from unrestricted IsInst.
/// Its COM/interface arm is real code, not an Android no-op. The consumer must prove
/// either an ordinary class target or an interface target with a non-COM source. The separately
/// proven RuntimeIsInstEffects flag permits a closed interface consumer that preserves all effects.
/// </summary>
internal static class Arm64ManagedIsInstShape
{
    internal sealed record Contract(ulong Assignable, ulong Defaults, int Flags, int TypeCode);

    internal static int Add(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers)
    {
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.PointerSize != 8 ||
            model.UnityVersion is not { Major: 2022, Minor: 3 }) return 0;
        var layout = KlassLayout.For(model.Version, 8, model.UnityVersion);
        var bodies = new Arm64RuntimeDispatchShapes.CompleteBodies(model.Image, context.FunctionStarts, context.IsManaged);
        ulong? Export(string name) => model.Image.Exports.TryGetValue(name, out ulong address) ? address : null;
        ulong? ReadPointer(ulong address) => model.Image.IsReadOnlyAfterLoad(address) &&
            model.Image.TryPtr(address, out ulong value) && model.Image.IsDataAddress(value) ? value : null;
        Contract? contract = FromExports(Export, bodies.Read, ReadPointer,
            at => ReadOnlyAnchorText(model.Image, at), layout);
        if (contract == null) return 0;
        // The old non-COM consumer remains available on its own. The additional flag requires
        // the entire Android runtime operation, including the cache helpers' exceptional paths.
        Arm64RuntimeIsInstEffectsShape.Anchors? effects =
            model.Image.Os == TargetOs.Android && model.Image is ElfImage
                ? Arm64RuntimeIsInstEffectsShape.FromExports(Export, bodies.Read, Import, Symbol,
                    at => ReadOnlyAnchorText(model.Image, at),
                    at => !context.IsManaged(at) && model.Image.SectionAt(at) is { IsExecutable: true } &&
                        model.Image.TrySpan(at, 4, out _)) : null;
        Arm64RuntimeIsInstEffectsShape.CppUnwind? Unwind(ulong start, ulong end) =>
            model.Image is ElfImage elf && elf.TryGetCanonicalArm64CppUnwind(start, end, out var table, out var cfi, out var lsda)
                ? new Arm64RuntimeIsInstEffectsShape.CppUnwind(table!, cfi, lsda) : null;
        string? Import(ulong at) => (model.Image as ElfImage)?.ImportStubs.GetValueOrDefault(at);
        string? Symbol(ulong at) => (model.Image as ElfImage)?.SlotSymbols.GetValueOrDefault(at);
        var found = new HashSet<ulong>();
        var full = new HashSet<ulong>();
        foreach (ulong start in bodies.StartsOfSize(252))
        {
            A64Instruction[] code = bodies.Read(start);
            if (!Matches(code, contract, bodies.Read, ReadPointer)) continue;
            found.Add(start);
            if (effects != null && Arm64RuntimeIsInstEffectsShape.Matches(code, contract, effects, bodies.Read,
                    ReadPointer, Import, Symbol, at => ReadOnlyAnchorText(model.Image, at), Unwind)) full.Add(start);
        }
        // Entire B-only FDEs are aliases; argument-changing wrappers and interior addresses are not.
        bool changed;
        do
        {
            changed = false;
            foreach (ulong start in bodies.StartsOfSize(4))
            {
                A64Instruction[] code = bodies.Read(start);
                if (code is [{ Op: A64Op.B } branch] && found.Contains(branch.Target) && found.Add(start))
                {
                    if (full.Contains(branch.Target)) full.Add(start);
                    changed = true;
                }
            }
        } while (changed);
        int added = 0;
        foreach (ulong start in found)
        {
            // Replace a previous broad classification of this exact contract, never another helper kind.
            if (helpers.At(start) is { Kind: not (HelperKind.IsInst or HelperKind.ManagedClassIsInst) }) continue;
            bool retainsEffects = full.Contains(start);
            if (helpers.At(start) is { Kind: HelperKind.ManagedClassIsInst } existing &&
                existing.RuntimeIsInstEffects == retainsEffects) continue;
            helpers.Add(start, new HelperInfo(HelperKind.ManagedClassIsInst, 2, false, true,
                "IsInst (complete ARM64 API anchors; caller target/source proof required)")
                { RuntimeIsInstEffects = retainsEffects });
            added++;
        }
        return added;
    }

    // Runtime::Init passes the empty locale literal to setlocale. The shared
    // helper-name reader deliberately rejects empty names; only this contract
    // may also accept an actual NUL byte in immutable, file-backed data. The
    // System/Object anchors below still require their exact nonempty names.
    internal static string? ReadOnlyAnchorText(NativeImage image, ulong at)
    {
        if (at == ulong.MaxValue) return null;
        if (Arm64ExportHelperShapes.ReadOnlyText(image, at) is { } text) return text;
        ImageSection? section = image.SectionAt(at);
        if (section == null || (section.Flags & SectionFlags.Read) == 0 ||
            (section.Flags & (SectionFlags.Write | SectionFlags.Execute | SectionFlags.ZeroFill)) != 0 ||
            !image.TrySpan(at, 1, out ReadOnlySpan<byte> bytes) || bytes[0] != 0) return null;
        if (image.Sections.Any(s => s.Va < at + 1 && s.End > at &&
            (s.Flags & (SectionFlags.Write | SectionFlags.Execute | SectionFlags.ZeroFill)) != 0)) return null;
        return string.Empty;
    }

    internal static Contract? FromExports(Func<string, ulong?> export, Func<ulong, A64Instruction[]> body,
        Func<ulong, ulong?> pointer, Func<ulong, string?> text, KlassLayout layout)
    {
        ulong? BranchTarget(string name)
        {
            if (export(name) is not { } entry) return null;
            A64Instruction[] code = body(entry);
            return code is [{ Op: A64Op.B } branch] && branch.Target != entry && body(branch.Target).Length != 0
                ? branch.Target : null;
        }
        if (BranchTarget("il2cpp_class_is_assignable_from") is not { } assignable ||
            BranchTarget("il2cpp_get_corlib") is not { } getCorlib ||
            BranchTarget("il2cpp_class_from_name") is not { } fromName ||
            export("il2cpp_class_is_interface") is not { } isInterface ||
            export("il2cpp_init") is not { } init) return null;
        if (layout.Flags != 0x118 || layout.ByvalArg + 10 != 0x2A || layout.Bitflags + 1 != 0x136) return null;
        A64Instruction[] iface = body(isInterface);
        // Exported predicate: Flags.Interface OR VAR/MVAR. Closed ordinary class targets
        // cannot enter the interface cache/query arm, independently of the source object's type.
        if (iface.Length != 11 || !Words(iface,
                (0, 0x39446008), (1, 0x37280108), (2, 0x3940A808), (3, 0x71004D1F),
                (4, 0x1A9F17E9), (5, 0x7100791F), (6, 0x1A9F17E8), (7, 0x2A080120),
                (8, 0xD65F03C0), (9, 0x52800020), (10, 0xD65F03C0))) return null;
        A64Instruction[] corlib = body(getCorlib);
        if (corlib.Length != 4 || !Words(corlib, (2, 0xF9400100), (3, 0xD65F03C0)) ||
            Got(corlib[0], corlib[1], 8, pointer) is not { } defaults) return null;
        A64Instruction[] wrapper = body(init);
        if (wrapper.Length != 11 || !Words(wrapper, (0, 0xA9BF4FFE), (2, 0xAA0003F3),
                (4, 0x528000C0), (6, 0xAA1303E0), (8, 0x12000000),
                (9, 0xA8C14FFE), (10, 0xD65F03C0)) ||
            Literal(wrapper[1], wrapper[3], 1) is not { } locale || text(locale) == null ||
            wrapper[5].Op != A64Op.Bl || wrapper[7].Op != A64Op.Bl ||
            wrapper[5].Target == wrapper[7].Target ||
            !ObjectSlot(body(wrapper[7].Target), fromName, defaults, text)) return null;
        return new Contract(assignable, defaults, layout.Flags, layout.ByvalArg + 10);
    }

    internal static bool ObjectSlot(A64Instruction[] init, ulong fromName, ulong defaults, Func<ulong, string?> text)
    {
        // A whole public-init FDE is required by the caller. Bind the actual slot to
        // class_from_name(*(defaults + 0), "System", "Object"), not a guessed defaults layout.
        int matches = 0;
        for (int i = 0; i + 9 < init.Length; i++)
        {
            if (!WordsAt(init, i, (0, 0xF9400288), (1, 0xF9000680), (6, 0xAA0803E0),
                    (8, 0xF9400288), (9, 0xF9000A80)) ||
                Literal(init[i + 2], init[i + 4], 1) is not { } ns ||
                Literal(init[i + 3], init[i + 5], 2) is not { } name ||
                text(ns) != "System" || text(name) != "Object" ||
                init[i + 7].Op != A64Op.Bl || init[i + 7].Target != fromName) continue;
            bool root = false;
            for (int j = i - 1; j >= 0; j--)
            {
                if (!A64Cfg.Writes(init[j], 20)) continue;
                root = j > 0 && Literal(init[j - 1], init[j], 20) == defaults;
                if (root)
                {
                    // The literal root must dominate the lookup slice: no local branch skips
                    // its definition or any of the argument/slot operations. Calls preserve x20
                    // by the ARM64 ABI; other writes have already stopped the backward search.
                    ulong start = init[j - 1].Address, end = init[i + 9].Address;
                    for (int k = j + 1; k <= i + 9 && root; k++)
                        if (ControlTransfer(init[k])) root = false;
                    if (init.Any(x => ControlTransfer(x) && x.Target > start && x.Target <= end)) root = false;
                }
                break;
            }
            if (root) matches++;
        }
        return matches == 1;
    }

    internal static bool Matches(A64Instruction[] code, Contract contract, Func<ulong, A64Instruction[]> body,
        Func<ulong, ulong?> pointer)
    {
        if (contract.Flags != 0x118 || contract.TypeCode != 0x2A || code.Length != 63) return false;
        // Every instruction is constrained; only linked call/literal displacements relocate.
        // The query/cache arm is recognized; the consumer may replace only calls
        // for which its target/source proof makes this entire arm unreachable.
        if (!Words(code,
            (0, 0xD100C3FF), (1, 0xA90157FE), (2, 0xA9024FF4), (3, 0xAA0003F3),
            (4, 0xB40006C0), (5, 0xF9400275), (6, 0xAA0103F4), (7, 0xAA0103E0),
            (8, 0xAA1503E1), (10, 0x37000600), (11, 0x3944DAA8), (12, 0x37200068),
            (13, 0xAA1F03F3), (14, 0x1400002C), (15, 0x39446288), (16, 0x372800C8),
            (17, 0x3940AA88), (18, 0x7100791F), (19, 0x54000060), (20, 0x71004D1F),
            (21, 0x54000401), (22, 0xF9403A88), (23, 0xB40003C8), (24, 0xF9401515),
            (25, 0xB4000395), (26, 0xAA1303E0), (27, 0xAA1503E1), (29, 0xF90007E0),
            (30, 0xB5000380), (31, 0xF9400A60), (32, 0x910023E2), (33, 0xAA1503E1),
            (34, 0xF9400008), (35, 0xF9400108), (36, 0xD63F0100), (37, 0x37F80200),
            (38, 0xF94007E2), (39, 0xAA1303E0), (40, 0xAA1503E1), (42, 0xF94007E8),
            (43, 0x37000120), (44, 0xF9400109), (45, 0xAA0803E0), (46, 0xF9400929),
            (47, 0xD63F0120), (48, 0xAA1303E0), (49, 0xAA1503E1), (51, 0xAA0003E8),
            (52, 0xB50000C8), (55, 0xF9400908), (56, 0xEB14011F), (57, 0x9A9F0273),
            (58, 0xAA1303E0), (59, 0xA9424FF4), (60, 0xA94157FE), (61, 0x9100C3FF),
            (62, 0xD65F03C0))) return false;
        if (code[9].Op != A64Op.Bl || code[9].Target != contract.Assignable ||
            code[28].Op != A64Op.Bl || code[41].Op != A64Op.Bl || code[50].Op != A64Op.Bl ||
            code[28].Target != code[50].Target || code[28].Target == code[41].Target ||
            body(code[28].Target).Length == 0 || body(code[41].Target).Length == 0 ||
            Got(code[53], code[54], 8, pointer) != contract.Defaults) return false;
        return true;
    }

    private static bool ControlTransfer(A64Instruction ins) => ins.Op is A64Op.B or A64Op.BCond or
        A64Op.Cbz or A64Op.Cbnz or A64Op.Tbz or A64Op.Tbnz or A64Op.Br or A64Op.Ret;

    private static ulong? Got(A64Instruction page, A64Instruction load, byte register, Func<ulong, ulong?> pointer) =>
        page.Op == A64Op.Adrp && page.Rd == register && load.Op == A64Op.Ldr && !load.Vector && !load.Signed &&
        load.Mode == A64Mode.Offset && load.Rd == register && load.Rn == register && load.Size == 8 &&
        load.Imm >= 0 && page.Target <= ulong.MaxValue - (ulong)load.Imm
            ? pointer(page.Target + (ulong)load.Imm) : null;

    private static ulong? Literal(A64Instruction page, A64Instruction add, byte register) =>
        page.Op == A64Op.Adrp && page.Rd == register && add.Op == A64Op.AddImm && add.Is64 && !add.SetFlags &&
        add.Rd == register && add.Rn == register && add.Imm >= 0 && page.Target <= ulong.MaxValue - (ulong)add.Imm
            ? page.Target + (ulong)add.Imm : null;

    private static bool Words(A64Instruction[] code, params (int Index, uint Word)[] words) =>
        words.All(w => code[w.Index].Word == w.Word);
    private static bool WordsAt(A64Instruction[] code, int start, params (int Index, uint Word)[] words) =>
        words.All(w => code[start + w.Index].Word == w.Word);
}
