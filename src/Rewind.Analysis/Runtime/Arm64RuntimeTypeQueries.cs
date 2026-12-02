using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>Complete runtime type queries anchored by exported type conversion and initialized class layout.</summary>
public static class Arm64RuntimeTypeQueries
{
    public static int Identify(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers)
    {
        NativeImage image = model.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || model.Version < MetaVersion.V29_0 ||
            !ClassFromType(image, context, out ulong fromType)) return 0;
        int bitflags = KlassLayout.For(model.Version, 8, model.UnityVersion).Bitflags;
        if (bitflags is < 0 or > 4095) return 0;
        int added = 0;
        foreach (ulong start in context.FunctionStarts)
        {
            if (context.IsManaged(start) || helpers.At(start) != null ||
                !Body(image, context, start, 4, out ReadOnlySpan<byte> head) ||
                BitConverter.ToUInt32(head) != 0xA9BF4FFEu ||
                !ReferenceQuery(image, context, helpers, start, fromType, bitflags)) continue;
            helpers.Add(start, new HelperInfo(HelperKind.IsReferenceOrContainsReferences, 1, false, true,
                "il2cpp_codegen_is_reference_or_contains_references (complete ARM64 body)"));
            added++;
        }
        return added;
    }

    private static bool ReferenceQuery(NativeImage image, ModelCodeContext context, RuntimeHelpers helpers,
        ulong start, ulong fromType, int bitflags)
    {
        if (!Body(image, context, start, 80, out ReadOnlySpan<byte> body) ||
            image is ElfImage elf && elf.ExceptionTableOf(start)?.HasLandingPads == true) return false;
        // MethodInfo.genericMethod -> GenericMethod.context -> method_inst -> type_argv[0].
        // Every fixed instruction is checked, including both paths, stack balance and LR/X19 restoration.
        // In particular no extra incoming argument, atomic access, barrier or unaccounted store survives.
        if (Word(body, 0) != 0xA9BF4FFEu || Word(body, 4) != 0xF9402000u ||
            Word(body, 12) != 0xF9400408u || Word(body, 16) != 0xF9400508u ||
            Word(body, 20) != 0xF9400100u || Word(body, 24) != 0xB9400808u ||
            Word(body, 28) != 0x37F80068u || // !Il2CppType.valuetype -> true; value types enter +40
            Word(body, 32) != 0x52800020u || Word(body, 36) != 0x14000009u ||
            Word(body, 40) != 0x52800021u ||
            Word(body, 48) != (0x91000013u | (uint)bitflags << 10) ||
            Word(body, 52) != 0x79400268u || Word(body, 56) != 0x37000068u ||
            Word(body, 64) != 0x79400268u || Word(body, 68) != 0x53051500u || // has_references bit 5
            Word(body, 72) != 0xA8C14FFEu || Word(body, 76) != 0xD65F03C0u) return false;
        A64Instruction contextCall = A64Decoder.Decode(Word(body, 8), start + 8);
        A64Instruction typeCall = A64Decoder.Decode(Word(body, 44), start + 44);
        A64Instruction initCall = A64Decoder.Decode(Word(body, 60), start + 60);
        if (contextCall.Op != A64Op.Bl || typeCall.Op != A64Op.Bl || typeCall.Target != fromType ||
            initCall.Op != A64Op.Bl ||
            contextCall.Target >= start && contextCall.Target < start + 80 ||
            typeCall.Target >= start && typeCall.Target < start + 80 ||
            initCall.Target >= start && initCall.Target < start + 80 ||
            context.IsManaged(contextCall.Target) || !Body(image, context, contextCall.Target, 8, out ReadOnlySpan<byte> getContext) ||
            Word(getContext, 0) != 0x91002000u || Word(getContext, 4) != 0xD65F03C0u ||
            helpers.At(initCall.Target) is not { Kind: HelperKind.ClassInitSlow, IntArgs: 1, FloatArgs: 0,
                NoReturn: false, ReturnsValue: true, BufferFirst: false, IsDouble: false }) return false;
        // GetContext is exactly ADD X0,X0,#8; RET. The other call is not named by shape:
        // the exported class-from-type API independently identifies its actual target.
        return true;
    }

    private static bool ClassFromType(NativeImage image, ModelCodeContext context, out ulong target)
    {
        target = 0;
        foreach (string name in new[] { "il2cpp_class_from_il2cpp_type", "il2cpp_class_from_type" })
        {
            if (!image.Exports.TryGetValue(name, out ulong entry)) continue;
            if (context.IsManaged(entry) || !Body(image, context, entry, 8, out ReadOnlySpan<byte> body) ||
                Word(body, 0) != 0x52800021u) return false; // throwOnError = true
            A64Instruction branch = A64Decoder.Decode(Word(body, 4), entry + 4);
            if (branch.Op != A64Op.B || branch.Target >= entry && branch.Target < entry + 8 ||
                context.IsManaged(branch.Target) || image.SectionAt(branch.Target) is not { IsExecutable: true } ||
                target != 0 && target != branch.Target) return false;
            target = branch.Target;
        }
        return target != 0;
    }

    private static bool Body(NativeImage image, ModelCodeContext context, ulong start, int length,
        out ReadOnlySpan<byte> bytes)
    {
        bytes = default;
        if ((start & 3) != 0 || image.SectionAt(start) is not { IsExecutable: true } section ||
            section.End - start < (ulong)length) return false;
        ulong next = context.NextFunctionStart(start);
        return (next == 0 || next > start && next - start >= (ulong)length) &&
            image.TrySpan(start, length, out bytes);
    }

    private static uint Word(ReadOnlySpan<byte> body, int offset) => BitConverter.ToUInt32(body[offset..]);
}
