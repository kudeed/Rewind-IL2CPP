using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// The result-bearing form behind an already identified metadata initializer. A slot-shaped argument
/// alone never identifies a helper. The complete native chain proves both the address argument and result.
/// </summary>
internal static class Arm64MetadataInitializerShapes
{
    internal static int Add(NativeImage image, Func<ulong, bool> isManaged, RuntimeHelpers helpers, IEnumerable<ulong>? knownEntries = null)
    {
        if (image.Arch != CpuArch.Arm64) return 0;
        var native = new Arm64CompleteHelperBodies(image, isManaged, knownEntries);
        var found = new HashSet<ulong>();
        foreach (var (at, info) in helpers.ByAddress.ToArray())
        {
            if (info is not { Kind: HelperKind.MetadataInit, IntArgs: 1, NoReturn: false, ReturnsValue: false }) continue;
            A64Instruction[] wrapper = native.Body(at);
            if (wrapper.Length != 5 || wrapper[0].Word != 0xF81F0FFEU || wrapper[1].Op != A64Op.Bl ||
                wrapper[2].Word != 0xD5033BBFU || wrapper[3].Word != 0xF84107FEU || wrapper[4].Word != 0xD65F03C0U) continue;
            ulong unary = native.ResolveBranch(wrapper[1].Target);
            A64Instruction[] flag = native.Body(unary);
            if (flag.Length != 2 || flag[0].Word != 0x52800021U || !Arm64CompleteHelperBodies.TailBranch(flag[1])) continue;
            ulong core = native.ResolveBranch(flag[1].Target);
            if (core == 0 || !ReturnsInitializedSlot(native, core)) continue;
            // The two-argument core is deliberately not registered as a unary helper. The fixed flag is
            // part of the contract, as are the complete wrapper and return-value proof.
            found.Add(unary);
        }
        for (int pass = 0; pass < 8; pass++)
        {
            int before = found.Count;
            foreach (var (at, size) in native.Sizes)
            {
                if (found.Contains(at) || size != 4) continue;
                A64Instruction[] body = native.Body(at);
                if (body.Length == 1 && Arm64CompleteHelperBodies.TailBranch(body[0]) && found.Contains(body[0].Target)) found.Add(at);
            }
            if (found.Count == before) break;
        }
        int added = 0;
        foreach (ulong at in found)
        {
            if (helpers.At(at) != null) continue;
            helpers.Add(at, new HelperInfo(HelperKind.MetadataInitInline, 1, false, true,
                "metadata slot initialization result (complete known-wrapper and native return proof)"));
            added++;
        }
        return added;
    }

    private static bool ReturnsInitializedSlot(Arm64CompleteHelperBodies native, ulong at)
    {
        A64Instruction[] body = native.Body(at);
        if (body.Length != CoreWords.Length) return false;
        for (int i = 0; i < body.Length; i++)
            if ((body[i].Word & Mask(i)) != CoreWords[i]) return false;
        // The seven entries may only dispatch to the proved blocks in this complete function.
        // ADRP x9; ADD x9,x9,#lo12 are the sole link-dependent table address.
        ulong table = body[13].Target + (ulong)body[14].Imm;
        return native.ReadOnlyBytes(table, DispatchTable);
    }

    // Exact ARM64 token decoder family: atomic read of *x19 (the original x0 slot), initialized fast
    // return, decoded slow paths, conditional write-back of x0, and one common RET preserving x0.
    // BL destinations and global page relocations are not semantic identities; the already known
    // metadata initializer anchors the callees. Local control flow, result/store registers and the
    // dispatch table are fixed. Other compiler families remain unresolved.
    private static readonly uint[] CoreWords =
    [
        0xF81D0FFEU, 0xA90157F6U, 0xA9024FF4U, 0xAA0003F3U, 0xC85FFE60U, 0xC808FE60U,
        0x35FFFFC8U, 0xD5033BBFU, 0x36000A80U, 0xD35D7C08U, 0x51000508U, 0x7100191FU,
        0x54000148U, 0x90000009U, 0x91000129U, 0x100000AAU, 0x3868692BU, 0x8B0B094AU,
        0x53017008U, 0xD61F0140U, 0x94000000U, 0x14000044U, 0xAA1F03E0U, 0x14000045U,
        0x12000021U, 0x2A0803E0U, 0x94000000U, 0x1400003EU, 0x90000009U, 0xF9400129U,
        0xF9401D29U, 0xF8685920U, 0x14000039U, 0x90000009U, 0xF9400129U, 0x9000000AU,
        0xF940014AU, 0x52800021U, 0xB980B929U, 0x8B090149U, 0x8B284D34U, 0xB9400280U,
        0x94000000U, 0xF9404008U, 0xB9800689U, 0x8B091500U, 0x1400002BU, 0x90000015U,
        0xF94002A9U, 0xF8685920U, 0xB50004E0U, 0x90000009U, 0xF9400129U, 0x9000000AU,
        0xF940014AU, 0x2A0803F6U, 0xB980092BU, 0xB9801129U, 0x8B0B0148U, 0x8B160D08U,
        0x29402D01U, 0x8B090148U, 0x93407D6BU, 0x8B0B0100U, 0x94000000U, 0xF942A2A8U,
        0xAA0003F4U, 0x8B160D09U, 0xC85FFD28U, 0xB5000368U, 0xC80AFD34U, 0x35FFFFAAU,
        0x52800029U, 0x14000019U, 0x90000009U, 0xF9400129U, 0x9000000AU, 0xF940014AU,
        0x52800021U, 0xB980B929U, 0x8B090149U, 0x8B284D34U, 0xB9400280U, 0x94000000U,
        0xF9404008U, 0xB9800689U, 0x910023E1U, 0x8B091500U, 0x94000000U, 0xB4000060U,
        0xD5033BBFU, 0xF9000260U, 0xA9424FF4U, 0xA94157F6U, 0xF84307FEU, 0xD65F03C0U,
        0xD5033F5FU, 0x2A1F03E9U, 0xD5033BBFU, 0x7100013FU, 0x9A8813E0U, 0xB5FFFE80U,
        0xF942A2A8U, 0x8B160D00U, 0x94000000U, 0xAA1403E0U, 0x17FFFFEFU,
    ];
    private static readonly byte[] DispatchTable = [0x04, 0x08, 0x00, 0x0D, 0x1B, 0x00, 0x36];
    private static uint Mask(int index) => index switch
    {
            13 => 0x9F00001FU,
            14 => 0xFFC003FFU,
            20 => 0xFC000000U,
            26 => 0xFC000000U,
            28 => 0x9F00001FU,
            29 => 0xFFC003FFU,
            33 => 0x9F00001FU,
            34 => 0xFFC003FFU,
            35 => 0x9F00001FU,
            36 => 0xFFC003FFU,
            42 => 0xFC000000U,
            47 => 0x9F00001FU,
            48 => 0xFFC003FFU,
            51 => 0x9F00001FU,
            52 => 0xFFC003FFU,
            53 => 0x9F00001FU,
            54 => 0xFFC003FFU,
            64 => 0xFC000000U,
            74 => 0x9F00001FU,
            75 => 0xFFC003FFU,
            76 => 0x9F00001FU,
            77 => 0xFFC003FFU,
            83 => 0xFC000000U,
            88 => 0xFC000000U,
            104 => 0xFC000000U,
        _ => uint.MaxValue,
    };
}
