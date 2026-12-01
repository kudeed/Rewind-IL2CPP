using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Complete ARM64 runtime-constrained bridge. Discovery is local to a caller proof: it does not register a
/// helper signature, shorten captured inputs or discard physical result lanes for unresolved callers.
/// </summary>
internal static class Arm64RuntimeConstrainedCallContract
{
    internal sealed record Contract(ulong Address, ulong GetVirtualMethod, ulong Box,
        ulong ClassInit, ulong ThrowNull);

    private static readonly ConditionalWeakTable<ProgramAnalysis, Provider> Providers = new();

    internal static Contract? At(ProgramAnalysis program, ulong address)
    {
        if (program.Model.Image is not ElfImage || program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.PointerSize != 8 ||
            program.Model.UnityVersion is not { Major: 2022, Minor: 3 } ||
            // This is only a cheap rejection filter. Acceptance below requires the complete unwind extent,
            // every instruction, the record layout and independent public API anchors.
            !program.Model.Image.TrySpan(address, 16, out ReadOnlySpan<byte> prefix) ||
            System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(prefix) != Words[0] ||
            System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(prefix[12..]) != Words[3])
            return null;
        return Providers.GetValue(program, p => new Provider(p)).At(address);
    }

    private sealed class Provider(ProgramAnalysis program)
    {
        private readonly Arm64CompleteHelperBodies _native = new(program.Model.Image,
            program.Context.IsManaged, program.Context.FunctionStarts);
        private readonly Dictionary<ulong, Contract?> _cache = [];
        private readonly object _lock = new();

        internal Contract? At(ulong address)
        {
            lock (_lock)
            {
                if (!_cache.TryGetValue(address, out Contract? result))
                    _cache[address] = result = Match(address, _native, program.Model.Image, program.Klass,
                        at => ((ElfImage)program.Model.Image).ImportStubs.GetValueOrDefault(at),
                        at => program.Helpers.At(at) is { Kind: HelperKind.ThrowNullReference, NoReturn: true });
                return result;
            }
        }
    }

    internal static Contract? Match(ulong address, Arm64CompleteHelperBodies native, NativeImage image,
        KlassLayout layout, Func<ulong, string?> import, Func<ulong, bool> throwsNull)
    {
        // The bit/field schedule is specific to the checked Unity 2022.3 record family. The method owner
        // offset is additionally anchored by il2cpp_method_get_class, not an offset guessed in the caller.
        if (layout.ByvalArg != 0x20 || layout.ElementClass != 0x40 || layout.GenericClass != 0x60 ||
            layout.CctorFinished != 0xE0 || layout.StackSlotSize != 0xFC || layout.Flags != 0x118 ||
            layout.Bitflags != 0x135) return null;
        A64Instruction[] body = native.Body(address);
        if (body.Length != Words.Length) return null;
        for (int i = 0; i < body.Length; i++)
        {
            uint mask = i is 13 or 29 or 43 or 61 or 67 ? 0xFC000000U : uint.MaxValue;
            if ((body[i].Word & mask) != Words[i]) return null;
        }

        ulong PublicTail(string name)
        {
            if (!image.Exports.TryGetValue(name, out ulong at)) return 0;
            A64Instruction[] wrapper = native.Body(at);
            return wrapper.Length == 1 && Arm64CompleteHelperBodies.TailBranch(wrapper[0])
                ? native.ResolveBranch(at) : 0;
        }
        ulong getVirtual = PublicTail("il2cpp_object_get_virtual_method");
        ulong box = PublicTail("il2cpp_value_box");
        ulong initialize = PublicTail("il2cpp_runtime_class_init");
        ulong owner = PublicTail("il2cpp_method_get_class");
        if (getVirtual == 0 || box == 0 || initialize == 0 || owner == 0 ||
            new[] { getVirtual, box, initialize, owner }.Distinct().Count() != 4 ||
            native.Body(owner) is not [var ownerLoad, var ownerReturn] ||
            ownerLoad.Word != 0xF9401000U || ownerReturn.Word != 0xD65F03C0U ||
            body[13].Target != getVirtual || body[29].Target != box || body[43].Target != initialize ||
            import(body[61].Target) != "memcpy" ||
            !throwsNull(body[67].Target) || native.Body(body[67].Target).Length == 0)
            return null;
        return new(address, getVirtual, box, initialize, body[67].Target);
    }

    // All 68 instructions, including reference-null, class-init, boxing, nullable and fake-box branches.
    // Only the five external BL displacements are variable; each target has a separate role check above.
    // The internal branches, saved registers, x0..x5 schedule and final invoker tail BR are exact.
    private static readonly uint[] Words =
    [
        0xA9BD5FFEU, 0xA90157F6U, 0xA9024FF4U, 0xB9402808U, 0xAA0503F3U, 0xAA0403F4U,
        0xAA0303F6U, 0xAA0103F5U, 0x37F80148U, 0xF94002D6U, 0xB4000736U, 0xAA1603E0U,
        0xAA1503E1U, 0x94000000U, 0xAA0003E1U, 0xA9409400U, 0xAA1603E2U, 0x14000012U,
        0xF94012A8U, 0xEB00011FU, 0x540002A0U, 0x39446109U, 0x372800C9U, 0x3940A908U,
        0x7100791FU, 0x54000060U, 0x71004D1FU, 0x540002A1U, 0xAA1603E1U, 0x94000000U,
        0xF94002A8U, 0xF9400AA5U, 0xAA0003E2U, 0xAA1503E1U, 0xAA0803E0U, 0xAA1403E3U,
        0xAA1303E4U, 0xA9424FF4U, 0xA94157F6U, 0xA8C35FFEU, 0xD61F00A0U, 0xB940E008U,
        0x35000048U, 0x94000000U, 0xF9400AA5U, 0xF94002A0U, 0xAA1503E1U, 0x17FFFFE1U,
        0xF9403008U, 0xAA0203F7U, 0xB40000C8U, 0x3944D408U, 0x36180088U, 0x394002C8U,
        0x340001A8U, 0xF9402000U, 0x92800008U, 0xA90022E0U, 0xB940FC02U, 0x910042E0U,
        0xAA1603E1U, 0x94000000U, 0xF9400AA5U, 0xF94002A0U, 0xAA1503E1U, 0xAA1703E2U,
        0x17FFFFE1U, 0x94000000U,
    ];
}
