using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>Complete InitFromCodegen leaves, including the class-ready fast path.</summary>
public static class Arm64ClassInitializers
{
    public static HelperInfo? Match(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers, ulong start, int bitflags)
    {
        NativeImage image = model.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 || model.Version < MetaVersion.V29_0 ||
            (start & 3) != 0 || image.SectionAt(start) is not { IsExecutable: true } section ||
            !image.TrySpan(start, 4, out ReadOnlySpan<byte> first)) return null;
        uint head = BitConverter.ToUInt32(first);
        bool hasAddress = (head & 0xFFC00000u) == 0x91000000u; // ADD Xtmp, X0, #byte-offset
        if (!hasAddress && (head & 0xFFC00000u) is not (0x39400000u or 0x79400000u)) return null;
        int length = hasAddress ? 20 : 16;
        ulong next = context.NextFunctionStart(start);
        if (section.End - start < (ulong)length || next != 0 && (next <= start || next - start < (ulong)length) ||
            !image.TrySpan(start, length, out ReadOnlySpan<byte> body)) return null;
        int at = 0, basis = 0, offset = 0;
        if (hasAddress)
        {
            basis = Rd(head);
            if (Rn(head) != 0 || basis is < 1 or > 17) return null;
            offset = Displacement(head, 1);
            at = 4;
        }
        // Ordinary LDRB/LDRH only. The load consumes class flags and may clobber a scratch register,
        // but never X0, SP, LR or a preserved register. No acquiring/atomic read is erased.
        uint load = BitConverter.ToUInt32(body[at..]);
        int size = (load & 0xFFC00000u) switch { 0x39400000u => 1, 0x79400000u => 2, _ => 0 };
        if (size == 0 || Rn(load) != basis || Rd(load) is < 1 or > 17 ||
            offset + Displacement(load, size) != bitflags) return null;
        A64Instruction test = A64Decoder.Decode(BitConverter.ToUInt32(body[(at + 4)..]), start + (ulong)at + 4);
        A64Instruction slow = A64Decoder.Decode(BitConverter.ToUInt32(body[(at + 8)..]), start + (ulong)at + 8);
        if (test.Op != A64Op.Tbnz || test.Imm != 0 || test.Rd != Rd(load) || test.Target != start + (ulong)length - 4 ||
            slow.Op != A64Op.B || slow.Target >= start && slow.Target < start + (ulong)length ||
            BitConverter.ToUInt32(body[(at + 12)..]) != 0xD65F03C0u ||
            helpers.At(slow.Target) is not { Kind: HelperKind.ClassInitSlow, IntArgs: 1, FloatArgs: 0,
                NoReturn: false, ReturnsValue: true, BufferFirst: false, IsDouble: false } proven) return null;
        // ClassInlines::InitFromCodegen: initialized_and_no_error is bit zero. Both fast RET and
        // the proved tail helper return the original class; this is not a void cctor wrapper.
        return proven with { Name = proven.Name + " (class-ready fast path)" };
    }

    private static int Rd(uint word) => (int)(word & 31);
    private static int Rn(uint word) => (int)((word >> 5) & 31);
    private static int Displacement(uint word, int scale) => (int)((word >> 10) & 4095) * scale;
}
