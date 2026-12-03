using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>A complete AAPCS64 interface adapter with three GP and six single-precision argument registers.</summary>
public sealed record Arm64InterfaceInvoker(int IntegerArguments, int SingleArguments)
{
    // Every instruction is checked, including the failed-search edge, loop bound, all callee-saved
    // registers and LR. Only the layout-dependent operands and the independently identified slow
    // helper's relocation vary. This is not an entry-address or partial fingerprint alias.
    private static readonly uint[] Body =
    [
        0x6DBA33EDu, 0x6D012BEBu, 0x6D0223E9u, 0xF9001BFEu, 0xA90457F6u, 0xA9054FF4u,
        0x1E2040A8u, 0x1E204089u, 0xF9400048u, 0x1E20406Au, 0x1E20404Bu, 0xAA0503F3u,
        0x1E20402Cu, 0x1E20400Du, 0, 0xAA0403F4u, 0xAA0303F5u, 0xAA0203F6u,
        0x2A0003E2u, 0xB4000129u, 0, 0x9100214Au, 0xF85F814Bu, 0xEB01017Fu,
        0x540000E0u, 0xF1000529u, 0x9100414Au, 0x54FFFF61u, 0xAA1603E0u, 0,
        0x14000005u, 0xB9400149u, 0x0B222129u, 0x8B29D108u, 0, 0xA9401005u,
        0xAA1603E0u, 0x1E204162u, 0x1E204143u, 0x1E204124u, 0x1E204105u, 0xAA1503E1u,
        0xAA1403E2u, 0xAA1303E3u, 0xA9454FF4u, 0xA94457F6u, 0xF9401BFEu, 0x6D4223E9u,
        0x1E2041A0u, 0x6D412BEBu, 0x1E204181u, 0x6CC633EDu, 0xD61F00A0u,
    ];

    public static Arm64InterfaceInvoker? Recognize(ProgramAnalysis program, ulong start)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            (start & 3) != 0 || program.Context.IsManaged(start) || program.Helpers.At(start) != null ||
            !image.TryGetLsdaFreeUnwindRange(start, out FunctionRange range) ||
            range.End - range.Start != (ulong)Body.Length * 4 ||
            image.SectionAt(start) is not { IsExecutable: true } section || range.End > section.End ||
            program.Context.NextFunctionStart(start) is var next && next != 0 && next < range.End ||
            !image.TrySpan(start, Body.Length * 4, out ReadOnlySpan<byte> bytes)) return null;
        KlassLayout klass = program.Klass;
        if (klass.InterfaceOffsetsCount is < 0 or > 8190 || (klass.InterfaceOffsetsCount & 1) != 0 ||
            klass.InterfaceOffsets is < 0 or > 32760 || (klass.InterfaceOffsets & 7) != 0 ||
            klass.VTable is < 0 or > 4095) return null;
        for (int index = 0; index < Body.Length; index++)
        {
            if (index == 29) continue;
            uint expected = index switch
            {
                14 => 0x79400109u | (uint)(klass.InterfaceOffsetsCount / 2) << 10,
                20 => 0xF940010Au | (uint)(klass.InterfaceOffsets / 8) << 10,
                34 => 0x91000100u | (uint)klass.VTable << 10,
                _ => Body[index],
            };
            if (BitConverter.ToUInt32(bytes[(index * 4)..]) != expected) return null;
        }
        A64Instruction slow = A64Decoder.Decode(BitConverter.ToUInt32(bytes[(29 * 4)..]), start + 29 * 4);
        if (slow.Op != A64Op.Bl || slow.Target >= start && slow.Target < range.End ||
            program.Helpers.At(slow.Target) is not { Kind: HelperKind.InterfaceInvokeDataSlow,
                IntArgs: 3, FloatArgs: 0, NoReturn: false, ReturnsValue: true, BufferFirst: false }) return null;

        // x0=slot, x1=interface, x2=object. Both entry paths yield {code, MethodInfo}; the tail
        // presents object in x0, original x3..x5 in x1..x3, and its own MethodInfo in x4.
        // s0..s5 retain exactly their original 32 bits. There is no x8 result-buffer forwarding.
        return new Arm64InterfaceInvoker(3, 6);
    }
}
