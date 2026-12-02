using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Exact metadata-based field-address and 4/8-byte field-store operations. Independent
/// public field/class/object APIs establish every metadata offset and the unboxed adjustment.
/// A typed caller must still prove its field, receiver, value and observable return lanes.
/// </summary>
internal static class Arm64MetadataFieldHelperShape
{
    internal const int FieldsOffset = 0x80, FieldStride = 0x20, HeaderSize = 0x10;
    internal static readonly A64CallClobbers AddressClobbers =
        new((1U << 0) | (1U << 8) | (1U << 9) | (1U << 10), 0, true);
    internal static readonly A64CallClobbers StoreClobbers =
        new((1U << 0) | (1U << 1) | (1U << 2) |
            (1U << 8) | (1U << 9) | (1U << 10) | (1U << 11) | (1U << 12), 0, true);

    internal static int Add(NativeImage image, Func<ulong, bool> isManaged, RuntimeHelpers helpers,
        IEnumerable<ulong>? knownEntries = null)
    {
        if (image.Format != ImageFormat.Elf || image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return 0;
        var bodies = new Arm64CompleteHelperBodies(image, isManaged, knownEntries);
        if (!MetadataContract(image.Exports, bodies.Body, bodies.ResolveBranch)) return 0;
        var addresses = bodies.Sizes.Where(p => p.Value == 32 && helpers.At(p.Key) == null &&
            AddressBody(bodies.Body(p.Key))).Select(p => p.Key).ToHashSet();
        if (addresses.Count == 0) return 0;

        ulong? mark = Arm64MarkOnlyWriteBarrierShape.Identify(image.Exports, bodies.Body);
        bool MarkAdapter(ulong at)
        {
            A64Instruction[] body = bodies.Body(at);
            return mark != null && body.Length == 2 && body[0].Word == 0xAA0103E0 &&
                Arm64CompleteHelperBodies.TailBranch(body[1]) &&
                bodies.ResolveBranch(body[1].Target) == mark &&
                helpers.At(mark.Value) is { Kind: HelperKind.WriteBarrier, IntArgs: 1,
                    NoReturn: false, ReturnsValue: false, ManagedStoreBarrierOnly: true,
                    Arm64Clobbers: { } clobbers } && clobbers == Arm64MarkOnlyWriteBarrierShape.Clobbers;
        }
        bool Address(ulong at) => addresses.Contains(bodies.ResolveBranch(at));
        bool Empty(ulong at) => Words(bodies.Body(at), [0xD65F03C0]);
        var setters = new Dictionary<ulong, int>();
        foreach (var (at, size) in bodies.Sizes)
        {
            if (size != 72 || helpers.At(at) != null) continue;
            int width = StoreBody(bodies.Body(at), Address, Empty, MarkAdapter);
            if (width != 0) setters.Add(at, width);
        }

        int added = 0;
        foreach (ulong at in bodies.Sizes.Keys)
        {
            if (helpers.At(at) != null) continue;
            ulong root = bodies.ResolveBranch(at);
            if (addresses.Contains(root))
                helpers.Add(at, new HelperInfo(HelperKind.GetInstanceFieldDataPointer, 2, false, true,
                    "complete ARM64 metadata field address (typed caller proof required)")
                { MetadataFieldCallerProof = true, Arm64Clobbers = AddressClobbers });
            else if (setters.TryGetValue(root, out int width))
                helpers.Add(at, new HelperInfo(HelperKind.WriteInstanceFieldData, 3, false, false,
                    "complete ARM64 metadata field store (typed caller proof required)")
                { MetadataFieldCallerProof = true, MetadataFieldStoreWidth = width, Arm64Clobbers = StoreClobbers });
            else continue;
            added++;
        }
        return added;
    }

    internal static bool MetadataContract(IReadOnlyDictionary<string, ulong> exports,
        Func<ulong, A64Instruction[]> body, Func<ulong, ulong> resolve)
    {
        A64Instruction[] Api(string name) =>
            exports.TryGetValue(name, out ulong at) && resolve(at) is > 0 and var target ? body(target) : [];
        // Exact APIs, not a guessed Il2CppClass version or inferred field name.
        if (!Words(Api("il2cpp_field_get_parent"), [0xF9400800, 0xD65F03C0]) ||
            !Words(Api("il2cpp_field_get_offset"), [0xB9801800, 0xD65F03C0]) ||
            !Words(Api("il2cpp_field_get_type"), [0xF9400400, 0xD65F03C0]) ||
            !Words(Api("il2cpp_class_is_valuetype"), [0xB9402808, 0x531F7D00, 0xD65F03C0]) ||
            !Words(Api("il2cpp_object_header_size"), [0x52800200, 0xD65F03C0]) ||
            !Words(Api("il2cpp_object_unbox"), [0x91004000, 0xD65F03C0])) return false;
        A64Instruction[] fields = Api("il2cpp_class_get_fields");
        uint[] exact = [
            0xF81E0FFE, 0xA9014FF4, 0xB40002A1, 0xF9400028,
            0xAA0103F3, 0xAA0003F4, 0xB4000128, 0xF9404289,
            0x79424A8A, 0x91008100, 0x8B0A1528, 0xEB00011F,
            0x54000169, 0xF9000260, 0x1400000A, 0xAA1403E0,
            0, 0x79424A88, 0x340000A8, 0xF9404288,
            0xF9000268, 0xF9404280, 0x14000002, 0xAA1F03E0,
            0xA9414FF4, 0xF84207FE, 0xD65F03C0
        ];
        if (!Schedule(fields, exact, 16) || body(fields[16].Target).Length == 0) return false;
        // This API establishes fields +0x80 and 32-byte record order/count. The
        // setup call is not removed from any caller; we only interpret an already
        // loaded table for the exact typed class, as the original code does.
        return true;
    }

    internal static bool AddressBody(A64Instruction[] body) => Words(body, [
        0xF9400828, 0xB9801829, 0xB9402908, 0x8B090009,
        0xD100412A, 0x7100011F, 0x9A8AA120, 0xD65F03C0
    ]);

    internal static int StoreBody(A64Instruction[] body, Func<ulong, bool> address,
        Func<ulong, bool> empty, Func<ulong, bool> mark)
    {
        if (body.Length != 18) return 0;
        int width = body[4].Word switch { 0x52800101 => 8, 0x52800081 => 4, _ => 0 };
        if (width == 0) return 0;
        uint[] exact = [
            0xA9BE57FE, 0xA9014FF4, 0xAA0103F4, 0xAA0003F5,
            width == 8 ? 0x52800101U : 0x52800081U, 0xAA1403E0,
            width == 8 ? 0xAA0203F3U : 0x2A0203F3U, 0,
            0xAA1503E0, 0xAA1403E1, 0,
            width == 8 ? 0xF9000013U : 0xB9000013U,
            0xAA0003E1, 0xF9400680, 0xA9414FF4, 0xAA1F03E2,
            0xA8C257FE, 0
        ];
        if (!Schedule(body, exact, 7, 10, 17) ||
            !empty(body[7].Target) || !address(body[10].Target) ||
            !mark(body[17].Target)) return 0;
        return width;
    }

    private static bool Words(A64Instruction[] body, uint[] exact) =>
        Schedule(body, exact);

    private static bool Schedule(A64Instruction[] body, uint[] exact, params int[] transfers)
    {
        if (body.Length != exact.Length || body.Length == 0 || (body[0].Address & 3) != 0) return false;
        for (int i = 0; i < exact.Length; i++)
        {
            if (body[i].Address != body[0].Address + (ulong)i * 4) return false;
            if (!transfers.Contains(i)) { if (body[i].Word != exact[i]) return false; }
            else if (i == 17 && exact.Length == 18)
            { if (!Arm64CompleteHelperBodies.TailBranch(body[i])) return false; }
            else if (body[i].Op != A64Op.Bl || (body[i].Word & 0xFC000000U) != 0x94000000U ||
                     body[i].Target == body[i].Address) return false;
        }
        return true;
    }
}
