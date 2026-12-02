using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    internal static bool PltTarget(ElfImage image, ulong stub, out string? symbol, out ulong target)
    {
        symbol = null; target = 0;
        if ((stub & 3) != 0 || image.Arch != CpuArch.Arm64 || image.PointerSize != 8 ||
            !image.TrySpan(stub, 16, out _) || image.SectionAt(stub) is not { Name: ".plt", IsExecutable: true } section ||
            section.End - stub < 16 || !image.ImportStubs.TryGetValue(stub, out symbol) ||
            !image.Exports.TryGetValue(symbol, out target) || !image.IsCodeAddress(target)) return false;
        A64Instruction page = A64Decoder.Decode(image.U32(stub), stub);
        A64Instruction load = A64Decoder.Decode(image.U32(stub + 4), stub + 4);
        A64Instruction add = A64Decoder.Decode(image.U32(stub + 8), stub + 8);
        return page.Op == A64Op.Adrp && page.Rd == 16 && load.Op == A64Op.Ldr && load.Is64 &&
            !load.Vector && load.Mode == A64Mode.Offset && load.Rn == 16 && load.Rd == 17 &&
            add.Op == A64Op.AddImm && add.Is64 && !add.SetFlags && add.Rn == 16 && add.Rd == 16 &&
            add.Imm == load.Imm && image.U32(stub + 12) == 0xD61F0220u &&
            image.SlotSymbols.TryGetValue(page.Target + (ulong)load.Imm, out string? relocated) && relocated == symbol;
    }

    internal static MetadataUsage? Usage(ProgramAnalysis program, A64Instruction page, A64Instruction load)
    {
        NativeImage image = program.Model.Image;
        if (page.Op != A64Op.Adrp || load.Op != A64Op.Ldr || !load.Is64 || load.Vector ||
            load.Mode != A64Mode.Offset || load.Rn != page.Rd || load.Imm < 0) return null;
        ulong got = page.Target + (ulong)load.Imm;
        if (!image.TrySpan(got, 8, out _) || !image.IsReadOnlyAfterLoad(got) ||
            !image.IsReadOnlyAfterLoad(got + 7)) return null;
        return program.Model.ResolveUsageSlot(image.U64(got));
    }

    internal static bool Helper(ProgramAnalysis program, A64Instruction call, HelperKind kind, int inputs) =>
        call.Op == A64Op.Bl && program.Helpers.At(call.Target) is { FloatArgs: 0 } helper &&
        helper.Kind == kind && helper.IntArgs == inputs;

}
