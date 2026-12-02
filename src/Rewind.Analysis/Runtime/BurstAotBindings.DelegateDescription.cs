using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

internal static partial class BurstAotBindings
{
    // The only caller has already proved a fresh, zero-initialized unicast delegate whose
    // complete constructor stores the selected static MethodInfo at +40. This proof does
    // not apply to arbitrary delegate instances or a user-defined reflection getter.
    internal static bool UnityDelegateDescription(ProgramAnalysis program, ElfImage unity,
        A64Instruction[] describe, TypeDef delegateType)
    {
        if (program.FrozenUnityInput() is not { } supplied || !ReferenceEquals(supplied.Image, unity) ||
            ReferenceEquals(program.Model.Image, unity) || describe.Length != UnityDescribeDelegate.Words.Length ||
            Body(unity, describe[0].Address, UnityDescribeDelegate) is not { } actual) return false;
        describe = actual;
        if (program.Model.Image is not ElfImage primary ||
            !UnityProjectionApi(primary, unity, describe[13].Target, "il2cpp_object_get_class", DelegateClassRead) ||
            !UnityProjectionApi(primary, unity, describe[56].Target,
                "il2cpp_method_get_from_reflection", DelegateMethodRead) ||
            PageOffset(describe[14], describe[15]) is not { } name ||
            ReadOnlyCString(unity, name, 32) != "get_Method" ||
            Body(unity, describe[17].Target, DelegateLookupEntry) is not { } lookupEntry ||
            Body(unity, lookupEntry[2].Target, UnityFindMethod) is not { } lookup ||
            lookup[116].Target != lookup[0].Address ||
            !Imported(unity, lookup[35].Target, "strcmp") ||
            Body(unity, lookup[79].Target, DelegateLookupFlags) == null ||
            Body(unity, lookup[97].Target, DelegateLookupArguments) == null ||
            !DelegateClassContract(program, primary, delegateType)) return false;

        // Full lookup: exact method name, non-generic declaration, real class parent links.
        // The actual wrapper passes count=-1, flags=0 and no parameter-type array.
        (int Page, int Load, string Api)[] lookupApis =
        [
            (7, 10, "il2cpp_class_get_methods"), (62, 64, "il2cpp_class_get_methods"),
            (93, 95, "il2cpp_class_get_methods"), (19, 23, "il2cpp_method_get_name"),
            (21, 25, "il2cpp_method_get_param"), (22, 27, "il2cpp_type_equals"),
            (39, 41, "il2cpp_method_get_param_count"), (86, 89, "il2cpp_method_get_param_count"),
            (66, 68, "il2cpp_method_is_inflated"), (72, 74, "il2cpp_method_is_generic"),
            (81, 83, "il2cpp_method_is_instance"), (106, 108, "il2cpp_class_get_parent"),
        ];
        foreach (var api in lookupApis)
            if (!DelegateBoundApi(unity, lookup, api.Page, api.Load, api.Api)) return false;

        if (Body(unity, describe[22].Target, UnityPrepareGetter) is not { } prepare ||
            Body(unity, prepare[6].Target, UnityClearInvokeArguments) == null ||
            ReadOnlyPointer(unity, prepare[8], prepare[10]) is not { } objectSlot ||
            !UnityManagedObjectSlot(program, unity, objectSlot) ||
            Body(unity, describe[27].Target, UnityInvokeGetter) is not { } invoke ||
            ReadOnlyPointer(unity, invoke[4], invoke[7]) != objectSlot ||
            Body(unity, invoke[28].Target, UnityInvokeMethod) is not { } core ||
            Body(unity, core[11].Target, DelegateArgumentCount) == null ||
            ReadOnlyPointer(unity, core[28], core[31]) != objectSlot ||
            ReadOnlyPointer(unity, core[43], core[46]) != objectSlot) return false;

        // The prepared method and the original object remain in their separate cells.
        // flags=0 selects runtime_invoke with the cleared argument vector. Only its
        // successful reflection result reaches method_get_from_reflection; the complete
        // outer body keeps both exception cells and all original failure exits.
        return DelegateBoundApi(unity, core, 12, 15, "il2cpp_method_get_param_count") &&
            DelegateBoundApi(unity, core, 19, 22, "il2cpp_runtime_invoke_convert_args") &&
            DelegateBoundApi(unity, core, 35, 38, "il2cpp_runtime_invoke");
    }

    private static bool DelegateBoundApi(ElfImage unity, A64Instruction[] body, int page, int load, string name) =>
        ReadOnlyPointer(unity, body[page], body[load]) is { } slot && UnityBoundApi(unity, slot, name);

    private static bool UnityProjectionApi(ElfImage primary, ElfImage unity, ulong wrapper,
        string name, Pattern projection) =>
        UnityApiThunk(unity, wrapper, name, 1) && primary.Exports.TryGetValue(name, out ulong entry) &&
        Body(primary, entry, DelegateApiTail) is { } api &&
        Body(primary, api[0].Target, projection) != null;

    private static bool DelegateClassContract(ProgramAnalysis program, ElfImage primary, TypeDef type)
    {
        bool Core(TypeDef t, string name) => t.Namespace == "System" && t.Name == name &&
            t.Assembly.Name is "mscorlib" or "System.Private.CoreLib" &&
            t.GenericParameters.Length == 0 && !t.IsValueType && !t.IsInterface;
        MethodDef? Sole(TypeDef t, string name)
        {
            MethodDef[] methods = t.Methods.Where(m => m.Name == name).ToArray();
            return methods is [{ IsStatic: false, IsAbstract: false, Parameters.Length: 0,
                GenericParameters.Length: 0 } method] && method.Address != 0 ? method : null;
        }

        if (!type.IsDelegate || !type.IsSealed || type.GenericParameters.Length != 0 ||
            type.BaseType is not { ContainsGenericParameter: false, Definition: { } multi } || !Core(multi, "MulticastDelegate") ||
            multi.BaseType is not { ContainsGenericParameter: false, Definition: { } basis } || !Core(basis, "Delegate") ||
            basis.BaseType is not { ContainsGenericParameter: false, Definition: { } obj } || !Core(obj, "Object") ||
            !ReferenceEquals(multi.Assembly, basis.Assembly) || !ReferenceEquals(obj.Assembly, basis.Assembly) ||
            obj.BaseType != null || type.Methods.Any(m => m.Name is "get_Method" or "GetMethodImpl") ||
            multi.Methods.Any(m => m.Name == "get_Method") ||
            obj.Methods.Any(m => m.Name is "get_Method" or "GetMethodImpl") ||
            Sole(basis, "get_Method") is not { IsVirtual: false } getter ||
            Sole(basis, "GetMethodImpl") is not { IsVirtual: true } baseImpl ||
            Sole(multi, "GetMethodImpl") is not { IsVirtual: true } multiImpl ||
            !baseImpl.HasSlot || multiImpl.Slot != baseImpl.Slot ||
            getter.ReturnType.Definition is not { Namespace: "System.Reflection", Name: "MethodInfo" } result ||
            !ReferenceEquals(result.Assembly, basis.Assembly) ||
            baseImpl.ReturnType.Key != getter.ReturnType.Key || multiImpl.ReturnType.Key != getter.ReturnType.Key ||
            type.VTable.Length <= multiImpl.Slot) return false;
        var actual = program.Model.DecodeVTableEntry(type.VTable[multiImpl.Slot]);
        if (actual.Inst != null || !ReferenceEquals(actual.Method, multiImpl) ||
            Body(primary, getter.Address, DelegateGetMethod) is not { } get ||
            get[1].Imm != program.Klass.VTable + multiImpl.Slot * program.Klass.VTableEntrySize ||
            program.Klass.VTableEntrySize != 16 ||
            Body(primary, multiImpl.Address, DelegateMulticastMethod) is not { } multicast ||
            multicast[15].Target != baseImpl.Address ||
            Body(primary, baseImpl.Address, DelegateBaseMethod) is not { } impl ||
            !Helper(program, impl[8], HelperKind.MetadataInit, 1) ||
            !Helper(program, impl[54], HelperKind.WriteBarrier, 2) ||
            !Helper(program, impl[61], HelperKind.ThrowInvalidCast, 2) ||
            PageOffset(impl[2], impl[4]) is not { } initialized ||
            initialized != PageOffset(impl[2], impl[10]) ||
            Usage(program, impl[6], impl[7])?.Type?.Definition is not
                { Namespace: "System.Reflection", Name: "RuntimeMethodInfo" } reflected ||
            !ReferenceEquals(reflected.Assembly, basis.Assembly) ||
            !ReferenceEquals(Usage(program, impl[30], impl[31])?.Type?.Definition, reflected) ||
            Body(primary, impl[15].Target, DelegateCachedMethodTest) == null ||
            Body(primary, impl[27].Target, DelegateMethodHandle) is not { } handle ||
            Body(primary, handle[2].Target, DelegateMethodHandleCore) is not { } conversion ||
            !primary.Exports.TryGetValue("il2cpp_method_get_object", out ulong objectApi)) return false;

        // With the wrapper's reflectedType=null and checkGeneric=false, this complete
        // native core follows its null branch directly to the original method + declaring
        // class. Its actual PLT relocation names the public IL2CPP method-object API.
        // That SDK contract and the independently proved +16 read above are inverse;
        // no nominal similarly named private conversion is substituted.
        return PltTarget(primary, conversion[75].Target, out string? symbol, out ulong target) &&
            symbol == "il2cpp_method_get_object" && target == objectApi;
    }

    private static readonly Pattern DelegateLookupEntry = new(
        [0x2A1F03E3u, 0xAA1F03E4u, 0x14000001u], [2], [], []);
    private static readonly Pattern DelegateApiTail = new([0x14000000u], [0], [], []);
    private static readonly Pattern DelegateClassRead = new([0xF9400000u, 0xD65F03C0u], [], [], []);
    private static readonly Pattern DelegateMethodRead = new([0xF9400800u, 0xD65F03C0u], [], [], []);

    private static readonly Pattern DelegateGetMethod = new(
        [
            0xF9400008u, 0xA95B8502u, 0xD61F0040u,
        ], [], [], []);
    private static readonly Pattern DelegateMulticastMethod = new(
        [
            0xF81F0FFEu, 0xF9403C08u, 0xB4000188u, 0xB9401909u, 0xB4000189u, 0xB2607FEAu, 0x8B098149u, 0x8B897508u,
            0xF9401100u, 0xB4000100u, 0xF9400008u, 0xA95B8502u, 0xF84107FEu, 0xD61F0040u, 0xF84107FEu, 0x17FFECCFu,
            0x972E7110u, 0x972E710Du,
        ], [15, 16, 17], [], []);
    private static readonly Pattern DelegateBaseMethod = new(
        [
            0xF81E0FFEu, 0xA9014FF4u, 0xB000DCB3u, 0xAA0003F4u, 0x39496668u, 0x370000C8u, 0xB000B320u, 0xF942A800u,
            0x972E838Eu, 0x52800028u, 0x39096668u, 0xAA1403F3u, 0xAA1F03E1u, 0xAA1F03E2u, 0xF8458E60u, 0x97FBE05Au,
            0x370004E0u, 0xF9401680u, 0xB40004A0u, 0x3941C288u, 0x340000C8u, 0xAA1403E0u, 0x972ED2E5u, 0xAA0003E1u,
            0xF9000260u, 0x1400001Cu, 0xAA1F03E1u, 0x97FC160Au, 0xAA0003E1u, 0xB4FFFF60u, 0xB000B328u, 0xF942A908u,
            0xF940002Au, 0xF9400108u, 0x3944C14Bu, 0x3944C109u, 0x6B09017Fu, 0x540002C3u, 0xF940654Au, 0x8B090D4Au,
            0xF85F814Au, 0xEB08015Fu, 0x54000221u, 0xF9000261u, 0xF940002Au, 0x3944C14Bu, 0x6B09017Fu, 0x54000183u,
            0xF940654Au, 0x8B090D49u, 0xF85F8129u, 0xEB08013Fu, 0x540000E1u, 0xAA1303E0u, 0x972E834Bu, 0xF9400260u,
            0xA9414FF4u, 0xF84207FEu, 0xD65F03C0u, 0xAA0103E0u, 0xAA0803E1u, 0x972E84E3u,
        ], [8, 15, 22, 27, 54, 61], [2, 6, 30], [4, 7, 10, 31]);
    private static readonly Pattern DelegateCachedMethodTest = new(
        [
            0xEB01001Fu, 0x54000160u, 0x52800028u, 0xB4000140u, 0xB4000121u, 0xF81F0FFEu, 0xF9400008u, 0xA9538909u,
            0xD63F0120u, 0x52000008u, 0xF84107FEu, 0x14000002u, 0x2A1F03E8u, 0x12000100u, 0xD65F03C0u,
        ], [], [], []);
    private static readonly Pattern DelegateMethodHandle = new(
        [
            0xAA1F03E1u, 0x2A1F03E2u, 0x17328BDFu,
        ], [2], [], []);
    private static readonly Pattern DelegateMethodHandleCore = new(
        [
            0xD100C3FFu, 0xA90157FEu, 0xA9024FF4u, 0xAA0003F3u, 0xB4000281u, 0x36000262u, 0xAA0103E0u, 0x95147EC8u,
            0xF9401275u, 0xAA0003F4u, 0xF94032A8u, 0xB4000088u, 0xAA0803E0u, 0x94010BB0u, 0xAA0003F5u, 0xF9403288u,
            0xAA1403E0u, 0xB4000068u, 0xAA0803E0u, 0x94010BAAu, 0xEB0002BFu, 0x54000140u, 0xAA1F03E0u, 0x14000035u,
            0xB40000A1u, 0xAA0103E0u, 0x95147EB5u, 0xAA0003F4u, 0x1400002Du, 0xF9401274u, 0x1400002Bu, 0xF9401260u,
            0xEB14001Fu, 0x54000500u, 0x39414E68u, 0x360801A8u, 0xAA1303E0u, 0x94014248u, 0xF9400408u, 0xB4000108u,
            0xF940000Au, 0xF9403289u, 0xA90023EAu, 0xB40002E9u, 0xF9400528u, 0xF90003E8u, 0x14000016u, 0xF9401260u,
            0x94013350u, 0xF9401269u, 0x79424128u, 0xB4000128u, 0xF9404D29u, 0xAA1F03F5u, 0xF875792Au, 0xEB13015Fu,
            0x540000A0u, 0x910006B5u, 0xEB15011Fu, 0x54FFFF61u, 0x92800015u, 0xAA1403E0u, 0x94013342u, 0xF9404E88u,
            0xF8757913u, 0x14000007u, 0xAA1403E0u, 0x9401356Bu, 0x910003E1u, 0xAA1303E0u, 0x94004295u, 0xAA0003F3u,
            0xB4FFF9D3u, 0xAA1303E0u, 0xAA1403E1u, 0x95147E90u, 0xA9424FF4u, 0xA94157FEu, 0x9100C3FFu, 0xD65F03C0u,
        ], [7, 13, 19, 26, 37, 48, 62, 67, 70, 75], [], []);
    private static readonly Pattern DelegateLookupFlags = new(
        [
            0x7200081Fu, 0x1A9F07E0u, 0xD65F03C0u,
        ], [], [], []);
    private static readonly Pattern DelegateLookupArguments = new(
        [
            0x36080040u, 0x37000061u, 0x36000080u, 0x37000061u, 0x2A1F03E0u, 0xD65F03C0u, 0x721E001Fu, 0x7A411848u,
            0x1A9FA7E0u, 0xD65F03C0u,
        ], [], [], []);
    private static readonly Pattern DelegateArgumentCount = new(
        [
            0xB940F000u, 0xD65F03C0u,
        ], [], [], []);
}
