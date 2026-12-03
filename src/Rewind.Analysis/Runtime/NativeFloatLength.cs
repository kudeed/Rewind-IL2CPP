using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>A complete native three-float length operation, including its real class initializer.</summary>
internal sealed record NativeFloatLength(TypeSig InitializedType)
{
    // All instructions are checked. Only relocations, the private metadata flag, and the actual
    // class-layout operand vary. No game address, SDK method name, or prefix identifies this body.
    private static readonly uint[] Body =
    [
        0x6DBD23E9u, 0xF9000BFEu, 0xA9024FF4u, 0, 0xAA0003F3u, 0,
        0x350000C8u, 0, 0, 0, 0x52800028u, 0,
        0, 0, 0xBD400268u, 0xFC404269u, 0xF9400100u, 0,
        0x35000048u, 0, 0x1E280900u, 0x2E29DD21u, 0xF9400BFEu, 0xA9424FF4u,
        0x1E212800u, 0x5E0C0421u, 0x1E212800u, 0x1E21C000u, 0x6CC323E9u, 0xD65F03C0u,
    ];

    internal static NativeFloatLength? Recognize(ProgramAnalysis program, ulong start)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image ||
            program.Context.IsManaged(start) || program.Helpers.At(start) != null ||
            !image.TryGetLsdaFreeUnwindRange(start, out FunctionRange range) ||
            range.Start != start || range.Chained || range.End - start != (ulong)Body.Length * 4 ||
            image.SectionAt(start) is not { IsExecutable: true } section || range.End > section.End ||
            program.Context.NextFunctionStart(start) is var next && next != 0 && next < range.End ||
            !image.TrySpan(start, Body.Length * 4, out _)) return null;
        var code = new A64Instruction[Body.Length];
        for (int i = 0; i < code.Length; i++)
        {
            uint word = image.U32(start + (ulong)i * 4);
            if (Body[i] != 0 && Body[i] != word) return null;
            code[i] = A64Decoder.Decode(word, start + (ulong)i * 4);
        }
        static bool Page(in A64Instruction instruction, byte to) =>
            instruction.Op == A64Op.Adrp && instruction.Is64 && instruction.Rd == to;
        static bool Add(in A64Instruction instruction, byte to, byte from) =>
            instruction.Op == A64Op.AddImm && instruction.Is64 && !instruction.SetFlags &&
            instruction.Rd == to && instruction.Rn == from && instruction.Imm is >= 0 and <= 4095;
        static bool ByteAccess(in A64Instruction instruction, A64Op op) =>
            instruction.Op == op && instruction.Rd == 8 && instruction.Rn == 20 &&
            !instruction.Vector && !instruction.Signed && instruction.Size == 1 &&
            instruction.Mode == A64Mode.Offset && instruction.Imm is >= 0 and <= 4095 &&
            (instruction.Word & 0xFFC00000u) == (op == A64Op.Ldr ? 0x39400000u : 0x39000000u);
        if (!Page(code[3], 20) || !ByteAccess(code[5], A64Op.Ldr) ||
            !ByteAccess(code[11], A64Op.Str) || code[5].Imm != code[11].Imm ||
            !Page(code[7], 0) || !Add(code[8], 0, 0) ||
            !Page(code[12], 8) || !Add(code[13], 8, 8)) return null;
        ulong flag = code[3].Target + (ulong)code[5].Imm;
        ulong metadata = code[7].Target + (ulong)code[8].Imm;
        if (flag < code[3].Target || metadata < code[7].Target ||
            metadata != code[12].Target + (ulong)code[13].Imm || (metadata & 7) != 0 ||
            image.SectionAt(flag) is not { IsExecutable: false, IsWritable: true } data ||
            (data.Flags & SectionFlags.ZeroFill) == 0 || !image.IsMapped(flag, 1) || image.U8(flag) != 0 ||
            program.Model.ResolveUsageSlot(flag) != null ||
            program.Model.ResolveUsageSlot(metadata) is not { Kind: UsageKind.TypeInfo, Type: { } type } ||
            type.ContainsGenericParameter || type.Definition is not { GenericParameters.Length: 0 } ||
            !image.IsDataAddress(metadata)) return null;
        if (code[9].Op != A64Op.Bl || program.Helpers.At(code[9].Target) is not
            { Kind: HelperKind.MetadataInit or HelperKind.MetadataInitInline, IntArgs: 1, FloatArgs: 0, NoReturn: false } ||
            code[17].Op != A64Op.Ldr || code[17].Rd != 8 || code[17].Rn != 0 ||
            code[17].Vector || code[17].Signed || code[17].Size != 4 || code[17].Mode != A64Mode.Offset ||
            (code[17].Word & 0xFFC00000u) != 0xB9400000u || code[17].Imm != program.Klass.CctorFinished ||
            code[19].Op != A64Op.Bl || program.Helpers.At(code[19].Target) is not
            { Kind: HelperKind.ClassInit, IntArgs: 1, FloatArgs: 0, NoReturn: false, ReturnsValue: false, BufferFirst: false }) return null;
        return new NativeFloatLength(type);
    }
}
