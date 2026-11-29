using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// A dispatch-entry producer anchored by the complete public virtual-method API. This identifies
/// an effectful native lookup, not a pure expression or a managed invocation. Its variance, RCW,
/// initialization and failure callees remain opaque effects until a separate caller proof applies.
/// </summary>
internal static class Arm64InterfaceInvokeDataShape
{
    internal sealed record Contract(ulong PublicApi, ulong PublicBody, ulong ObjectEntry, ulong ClassEntry,
        ulong Variance, ulong Rcw, ulong MetadataInitialize, ulong Failure);

    internal static int Add(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers)
    {
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.PointerSize != 8 ||
            model.UnityVersion is not { Major: 2022, Minor: 3 }) return 0;
        return Add(model.Image, context.IsManaged, helpers,
            KlassLayout.For(model.Version, 8, model.UnityVersion), context.FunctionStarts);
    }

    internal static int Add(NativeImage image, Func<ulong, bool> isManaged, RuntimeHelpers helpers,
        KlassLayout layout, IEnumerable<ulong>? knownEntries = null)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return 0;
        var native = new Arm64CompleteHelperBodies(image, isManaged, knownEntries);
        Contract? contract = FromExports(image.Exports, native, layout);
        if (contract == null) return 0;
        var found = new HashSet<ulong> { contract.ObjectEntry };
        // Only complete, unchanged-argument B-only functions inherit this contract. In particular,
        // do not register the nullable class overload, the public two-argument API, or a BL/RET prefix.
        for (int pass = 0; pass < 8; pass++)
        {
            int before = found.Count;
            foreach (var (at, size) in native.Sizes)
            {
                if (size != 4 || found.Contains(at)) continue;
                A64Instruction[] alias = native.Body(at);
                if (alias.Length == 1 && Arm64CompleteHelperBodies.TailBranch(alias[0]) &&
                    found.Contains(alias[0].Target)) found.Add(at);
            }
            if (found.Count == before) break;
        }
        int added = 0;
        foreach (ulong at in found)
        {
            HelperInfo? previous = helpers.At(at);
            if (previous is { Kind: not (HelperKind.InterfaceInvokeDataSlow or HelperKind.InterfaceInvokeDataEntry) }) continue;
            if (previous?.Kind == HelperKind.InterfaceInvokeDataEntry) continue;
            helpers.Add(at, new HelperInfo(HelperKind.InterfaceInvokeDataEntry, 3, false, true,
                "interface invoke-data entry (complete public virtual-method API; effectful)"));
            added++;
        }
        return added;
    }

    internal static Contract? FromExports(IReadOnlyDictionary<string, ulong> exports,
        Arm64CompleteHelperBodies native, KlassLayout layout)
    {
        // Exact record family, additionally checked by three independent public accessors below.
        // Other Unity/compiler layouts are unresolved rather than guessed from nearby offsets.
        if (layout.Flags != 0x118 || layout.ByvalArg + 10 != 0x2A || layout.GenericClass != 0x60 ||
            layout.InterfaceOffsets != 0xB0 || layout.InterfaceOffsetsCount != 0x12E ||
            layout.Bitflags + 1 != 0x136 || layout.VTable != 0x138 || layout.VTableEntrySize != 16) return null;
        ulong PublicTail(string name)
        {
            if (!exports.TryGetValue(name, out ulong at)) return 0;
            A64Instruction[] wrapper = native.Body(at);
            return wrapper.Length == 1 && Arm64CompleteHelperBodies.TailBranch(wrapper[0])
                ? native.ResolveBranch(at) : 0;
        }
        ulong apiBody = PublicTail("il2cpp_object_get_virtual_method"), methodClass = PublicTail("il2cpp_method_get_class");
        if (!exports.TryGetValue("il2cpp_object_get_virtual_method", out ulong api) || apiBody == 0 || methodClass == 0 ||
            !Words(native.Body(methodClass), MethodClassWords) ||
            !exports.TryGetValue("il2cpp_class_is_interface", out ulong interfaceApi) ||
            !Words(native.Body(interfaceApi), InterfaceWords) ||
            !exports.TryGetValue("il2cpp_method_get_flags", out ulong flagsApi)) return null;
        A64Instruction[] flags = native.Body(flagsApi);
        if (!Words(flags, FlagsApiWords, 6, 11) ||
            !Words(native.Body(native.ResolveBranch(flags[6].Target)), ImplementationFlagsWords) ||
            !Words(native.Body(native.ResolveBranch(flags[11].Target)), MethodFlagsWords)) return null;

        A64Instruction[] get = native.Body(apiBody);
        if (!Words(get, VirtualMethodWords, 27, 36, 42)) return null;
        // The predicate inspects the same method flags/context and has no unknown calls. The
        // generic result-building branch is separate from the entry producer being identified.
        if (!Words(native.Body(native.ResolveBranch(get[36].Target)), GenericPredicateWords)) return null;
        A64Instruction[] inflate = native.Body(native.ResolveBranch(get[42].Target));
        if (!Words(inflate, GenericResultWords, 14) || !CompleteCallee(native, inflate[14].Target)) return null;
        ulong objectEntry = native.ResolveBranch(get[27].Target);
        A64Instruction[] obj = native.Body(objectEntry);
        if (!Words(obj, ObjectWords, 8, 18, 23, 32)) return null;
        ulong classEntry = native.ResolveBranch(obj[8].Target);
        A64Instruction[] klass = native.Body(classEntry);
        if (!Words(klass, ClassWords, 17)) return null;
        ulong variance = native.ResolveBranch(klass[17].Target), rcw = native.ResolveBranch(obj[18].Target),
            metadata = native.ResolveBranch(obj[23].Target), failure = native.ResolveBranch(obj[32].Target);
        ulong[] roles = [apiBody, objectEntry, classEntry, variance, rcw, metadata, failure];
        if (roles.Any(at => at == 0 || !CompleteCallee(native, at)) || roles.Distinct().Count() != roles.Length) return null;

        // The public API proves the role, not the transitive callees' managed equivalence:
        // MethodInfo.klass / ushort slot feed both the exact-interface loop and this miss call;
        // both arms yield an entry whose +8 word is the selected MethodInfo. The normal return
        // of the object wrapper is that same entry, including the RCW case. All local control
        // flow, stores/restores, register widths and result offsets above are exact. Link-time
        // BL targets are followed only to complete native entries; their effects are not erased.
        return new Contract(api, apiBody, objectEntry, classEntry, variance, rcw, metadata, failure);
    }

    private static bool CompleteCallee(Arm64CompleteHelperBodies native, ulong at) =>
        at != 0 && native.Body(at).Length != 0;

    private static bool Words(A64Instruction[] actual, uint[] expected, params int[] linkIndices)
    {
        if (actual.Length != expected.Length) return false;
        for (int i = 0; i < actual.Length; i++)
        {
            uint mask = Array.IndexOf(linkIndices, i) >= 0 ? 0xFC000000U : uint.MaxValue;
            if ((actual[i].Word & mask) != expected[i]) return false;
        }
        return true;
    }

    private static readonly uint[] MethodClassWords =
    [
        0xF9401000U, 0xD65F03C0U,
    ];

    private static readonly uint[] InterfaceWords =
    [
        0x39446008U, 0x37280108U, 0x3940A808U, 0x71004D1FU, 0x1A9F17E9U, 0x7100791FU,
        0x1A9F17E8U, 0x2A080120U, 0xD65F03C0U, 0x52800020U, 0xD65F03C0U,
    ];

    private static readonly uint[] FlagsApiWords =
    [
        0xF81E0FFEU, 0xA9014FF4U, 0xAA0003F3U, 0xB40000A1U, 0xAA1303E0U, 0xAA0103F4U,
        0x94000000U, 0xB9000280U, 0xAA1303E0U, 0xA9414FF4U, 0xF84207FEU, 0x14000000U,
    ];

    private static readonly uint[] ImplementationFlagsWords =
    [
        0x79409C00U, 0xD65F03C0U,
    ];

    private static readonly uint[] MethodFlagsWords =
    [
        0x79409800U, 0xD65F03C0U,
    ];

    private static readonly uint[] VirtualMethodWords =
    [
        0xF81E0FFEU, 0xA9014FF4U, 0x79409828U, 0xAA0103F3U, 0x121B0508U, 0x7101011FU,
        0x540004C1U, 0xF9401261U, 0x39446028U, 0x372800C8U, 0x3940A828U, 0x7100791FU,
        0x54000060U, 0x71004D1FU, 0x54000441U, 0xF9400008U, 0x7940A262U, 0x79425D09U,
        0xB4000129U, 0xF940590AU, 0x9100214AU, 0xF85F814BU, 0xEB01017FU, 0x540000C0U,
        0xF1000529U, 0x9100414AU, 0x54FFFF61U, 0x94000000U, 0x14000005U, 0xB9400149U,
        0x0B020129U, 0x8B29D108U, 0x9104E100U, 0x91002008U, 0xF9400114U, 0xAA1303E0U,
        0x94000000U, 0x360000C0U, 0xAA1403E0U, 0xAA1303E1U, 0xA9414FF4U, 0xF84207FEU,
        0x14000000U, 0xAA1403F3U, 0xAA1303E0U, 0xA9414FF4U, 0xF84207FEU, 0xD65F03C0U,
        0xF9400008U, 0x7940A269U, 0x8B091108U, 0x91050108U, 0x17FFFFEEU,
    ];

    private static readonly uint[] GenericPredicateWords =
    [
        0x39414C08U, 0x12000508U, 0x7100091FU, 0x540000C1U, 0xF9402008U, 0xF9400908U,
        0xF100011FU, 0x1A9F07E0U, 0xD65F03C0U, 0x2A1F03E0U, 0xD65F03C0U,
    ];

    private static readonly uint[] GenericResultWords =
    [
        0xD100C3FFU, 0xF90013FEU, 0x39414C08U, 0x37080068U, 0xAA1F03E8U, 0x14000003U,
        0xF9402009U, 0xA9402120U, 0xF9402029U, 0x52800021U, 0xF9400929U, 0xA900A3E0U,
        0x910023E0U, 0xF9000FE9U, 0x94000000U, 0xF94013FEU, 0x9100C3FFU, 0xD65F03C0U,
    ];

    private static readonly uint[] ObjectWords =
    [
        0xA9BD5FFEU, 0xA90157F6U, 0xA9024FF4U, 0xF9400015U, 0xAA0003F6U, 0x2A0203F3U,
        0xAA0103F4U, 0xAA1503E0U, 0x94000000U, 0xAA0003F7U, 0xB50001C0U, 0x3944DAA8U,
        0x36200228U, 0xF9400AC8U, 0xB40001E8U, 0xAA1603E0U, 0xAA1403E1U, 0x2A1303E2U,
        0x94000000U, 0xB4000140U, 0xF9400408U, 0xAA0003F7U, 0xF9401100U, 0x94000000U,
        0xA9424FF4U, 0xA94157F6U, 0xAA1703E0U, 0xA8C35FFEU, 0xD65F03C0U, 0xAA1503E0U,
        0xAA1403E1U, 0x2A1303E2U, 0x94000000U,
    ];

    private static readonly uint[] ClassWords =
    [
        0xF81C0FFEU, 0xA9015FF8U, 0xA90257F6U, 0xA9034FF4U, 0xF9403028U, 0xB4000268U,
        0x79425C08U, 0xAA0003F4U, 0x34000208U, 0x2A0203F3U, 0xAA0103F5U, 0xAA1F03F6U,
        0xAA1F03F7U, 0xF9405A98U, 0xAA1503E0U, 0xAA1403E2U, 0xF8766B01U, 0x94000000U,
        0x37000180U, 0x79425E88U, 0x910006F7U, 0x910042D6U, 0xEB0802FFU, 0x54FFFEC3U,
        0xAA1F03E0U, 0xA9434FF4U, 0xA94257F6U, 0xA9415FF8U, 0xF84407FEU, 0xD65F03C0U,
        0x8B160308U, 0xB9400908U, 0x0B332108U, 0x8B28D288U, 0x9104E100U, 0x17FFFFF6U,
    ];

}
