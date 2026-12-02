using Rewind.Binary;
using Rewind.Metadata;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>Exact complete leaf accessors over the runtime's FieldInfo layout.</summary>
public static class Arm64RuntimeFields
{
    public static int Identify(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers)
    {
        NativeImage image = model.Image;
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 || image.PointerSize != 8 || model.Version < MetaVersion.V29_0) return 0;
        KlassLayout klass = KlassLayout.For(model.Version, 8, model.UnityVersion);
        int added = 0;
        foreach (ulong start in context.FunctionStarts)
        {
            if (context.IsManaged(start) || helpers.At(start) != null || (start & 3) != 0 ||
                image.SectionAt(start) is not { IsExecutable: true } section || section.End - start < 20 ||
                !image.TrySpan(start, 20, out ReadOnlySpan<byte> bytes)) continue;
            ulong next = context.NextFunctionStart(start);
            if (next != 0 && (next <= start || next - start < 20)) continue;
            if (!StaticFieldAddress(bytes, klass.StaticFields)) continue;
            uint writes = 0;
            for (int offset = 0; offset < 16; offset += 4)
                writes |= 1u << (int)(BitConverter.ToUInt32(bytes[offset..]) & 31);
            helpers.Add(start, new HelperInfo(HelperKind.GetStaticFieldDataPointer, 1, false, true,
                "il2cpp_codegen_get_static_field_data_pointer (exact ARM64 leaf)")
                { Arm64Clobbers = new Rewind.Analysis.Arm64.A64CallClobbers(writes, 0, false) });
            added++;
        }
        return added;
    }

    private static bool StaticFieldAddress(ReadOnlySpan<byte> body, int staticFields)
    {
        if (body.Length < 20 || staticFields < 0 || (staticFields & 7) != 0) return false;
        // field->parent; sign-extended field->offset; parent->static_fields; sum; return.
        // All loads are ordinary unsigned-immediate LDR X / LDRSW. No calls, stores, writeback,
        // acquire/atomic operations, barriers or extra incoming arguments can hide in this leaf.
        uint parent = BitConverter.ToUInt32(body), offset = BitConverter.ToUInt32(body[4..]),
            fields = BitConverter.ToUInt32(body[8..]), sum = BitConverter.ToUInt32(body[12..]),
            ret = BitConverter.ToUInt32(body[16..]);
        static int Rd(uint word) => (int)(word & 31);
        static int Rn(uint word) => (int)((word >> 5) & 31);
        static int Rm(uint word) => (int)((word >> 16) & 31);
        static int Displacement(uint word, int scale) => (int)((word >> 10) & 4095) * scale;
        if ((parent & 0xFFC00000u) != 0xF9400000u || Rn(parent) != 0 || Displacement(parent, 8) != 16 ||
            Rd(parent) is < 1 or > 17 ||
            (offset & 0xFFC00000u) != 0xB9800000u || Rn(offset) != 0 || Displacement(offset, 4) != 24 ||
            Rd(offset) > 17 || Rd(offset) == Rd(parent) ||
            (fields & 0xFFC00000u) != 0xF9400000u || Rn(fields) != Rd(parent) || Displacement(fields, 8) != staticFields ||
            Rd(fields) > 17 || Rd(fields) == Rd(offset) ||
            (sum & 0xFFE0FC00u) != 0x8B000000u || Rd(sum) != 0 || ret != 0xD65F03C0u) return false;
        return Rn(sum) == Rd(fields) && Rm(sum) == Rd(offset) || Rm(sum) == Rd(fields) && Rn(sum) == Rd(offset);
    }
}
