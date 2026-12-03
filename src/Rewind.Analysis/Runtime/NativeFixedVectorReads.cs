using System.Runtime.CompilerServices;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Complete native address-use contracts for fixed numeric vector inputs. The generated dispatcher,
/// its managed fallback and the actual AOT registration are all checked. Calls and their exceptions
/// stay in the recovered program; this proves only a finite access window and non-retention of the
/// supplied address. Neither an argument's nominal size nor a missing AOT symbol is a proof.
/// </summary>
internal static class NativeFixedVectorReads
{
    private sealed class Cache
    {
        internal readonly Dictionary<ulong, int[]?> Entries = [];
    }
    private static readonly ConditionalWeakTable<ProgramAnalysis, Cache> Caches = new();

    internal static bool Within(ProgramAnalysis program, ulong target, int inputRegister, int bytes)
    {
        if (inputRegister is < 0 or > 7 || bytes <= 0 ||
            program.FrozenBurstInput() == null) return false;
        Dictionary<ulong, int[]?> entries = Caches.GetValue(program, _ => new()).Entries;
        lock (entries)
        {
            if (!entries.TryGetValue(target, out int[]? bounds))
            {
                entries[target] = null;
                try { entries[target] = bounds = Prove(program, target); }
                catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException) { }
            }
            return bounds != null && inputRegister < bounds.Length &&
                bounds[inputRegister] > 0 && bytes >= bounds[inputRegister];
        }
    }

    // The caller supplies an independently bound image and target. This complete leaf accepts no
    // pointers loaded from the input objects: their contents are used only as numeric lanes. All
    // input/output addresses have constant offsets; no input address is returned or stored outside
    // the leaf's own register-save area. Output buffers may alias inputs, without enlarging a window.
    internal static bool WithinAuxiliary(ElfImage image, ulong entry, int inputRegister, int bytes)
    {
        if (inputRegister < 0 || bytes <= 0) return false;
        return inputRegister < ProjectedBounds.Length && bytes >= ProjectedBounds[inputRegister] &&
                AuxiliaryBody(image, entry, 0) ||
            inputRegister < TriangleBounds.Length && bytes >= TriangleBounds[inputRegister] &&
                AuxiliaryBody(image, entry, 1) ||
            inputRegister < RectBounds.Length && bytes >= RectBounds[inputRegister] &&
                AuxiliaryBody(image, entry, 2);
    }

    private static bool AuxiliaryBody(ElfImage image, ulong entry, int variant) =>
        BurstAotBindings.Body(image, entry, variant switch
        {
            0 => ProjectedAot,
            1 => TriangleAot,
            2 => RectAot,
            _ => throw new ArgumentOutOfRangeException(nameof(variant)),
        }) != null;

    private static int[]? Prove(ProgramAnalysis program, ulong target)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } image) return null;
        ulong original = target;
        A64Instruction[]? thunk = BurstAotBindings.Body(image, target, BranchThunk);
        if (thunk != null) target = thunk[0].Target;
        A64Instruction[]? code;
        int getter, fallback, enabled;
        int[] metadata, classes, bounds;
        ReturnKind returns;
        int variant;
        if ((code = BurstAotBindings.Body(image, target, ProjectedDispatcher)) != null)
        {
            variant = 0; getter = 36; fallback = 75; enabled = 32;
            metadata = [21,24]; classes = [30,59]; bounds = ProjectedBounds; returns = ReturnKind.Void;
        }
        else if ((code = BurstAotBindings.Body(image, target, TriangleDispatcher)) != null)
        {
            variant = 1; getter = 32; fallback = 63; enabled = 28;
            metadata = [17,20]; classes = [26,51]; bounds = TriangleBounds; returns = ReturnKind.Integer;
        }
        else if ((code = BurstAotBindings.Body(image, target, RectDispatcher)) != null)
        {
            variant = 2; getter = 26; fallback = 45; enabled = 22;
            metadata = [14]; classes = [20]; bounds = RectBounds; returns = ReturnKind.Float;
        }
        else return null;

        // Only independently registered ordinary managed entry ABI is used. The instruction
        // templates preserve every input register across metadata/cctor/IsEnabled calls, pass the
        // getter a private eight-byte cell, and restore the original arguments on both tail paths.
        MethodDef[] invokes = program.Model.Methods.Where(method => method.Address == target &&
            method.Name == "Invoke" && method.IsStatic && !method.IsVirtual && !method.IsAbstract &&
            method.GenericParameters.Length == 0 && method.DeclaringType.GenericParameters.Length == 0 &&
            Signature(program, method, bounds, returns)).ToArray();
        if (invokes.Length != 1 || metadata.Any(i => !Initializer(program, code[i], HelperKind.MetadataInit)) ||
            classes.Any(i => !Initializer(program, code[i], HelperKind.ClassInit)) ||
            !Enabled(program, code[enabled].Target)) return null;
        BurstAotBindings.Binding? binding = BurstAotBindings.Resolve(program, code[getter].Target, invokes[0]);
        if (binding == null || original != target && binding.Requested.Address != original) return null;
        bool managed = variant switch
        {
            0 => ProjectedManagedBody(program, code[fallback].Target),
            1 => BurstAotBindings.Body(image, code[fallback].Target, TriangleManaged) != null,
            2 => BurstAotBindings.Body(image, code[fallback].Target, RectManaged) != null,
            _ => false,
        };
        if (!managed) return null;
        // A direct short-hash export is just as eligible as a registered PLT thunk, but only the
        // independently bound actual returned entry is checked. The three complete AOT leaves
        // have the same per-input windows as their managed counterparts and no external calls.
        if (!AuxiliaryBody(binding.Image, binding.Entry, variant)) return null;
        return bounds;
    }

    private static bool Signature(ProgramAnalysis program, MethodDef method, int[] bounds, ReturnKind returns)
    {
        if (method.Parameters.Length != bounds.Length || (method.Flags & MethodDef.PInvokeImpl) != 0) return false;
        MethodAbi abi = program.Abi.For(method, [], []);
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.Return != returns || abi.Params.Count != bounds.Length + 1) return false;
        for (int i = 0; i < bounds.Length; i++)
        {
            if (method.Parameters[i].Type is not ByRefSig { ElementType: var element } ||
                element.ContainsGenericParameter || !NumericStorage(program, element, [])) return false;
            var size = program.Layouts.SizeOf(element);
            if (!size.Known || size.Size < bounds[i] || abi.Params[i] is not { Role: ParamRole.Argument, Pass: PassKind.Integer, Count: 1, Size: 8 } parameter ||
                parameter.Position != i || parameter.ArgumentIndex != i) return false;
        }
        AbiParam info = abi.Params[^1];
        int position = bounds.Length < 8 ? bounds.Length : RegisterModel.Arm64.FirstStackPosition;
        return info.Role == ParamRole.MethodInfo && info.Pass == PassKind.Integer && info.Count == 1 &&
            info.Position == position && info.Size == 8;
    }

    private static bool NumericStorage(ProgramAnalysis program, TypeSig type, HashSet<string> visiting)
    {
        if (type is PrimitiveSig primitive)
            return primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8;
        if (type.ContainsGenericParameter || type is PointerSig or ByRefSig ||
            type.Definition is not { IsValueType: true } definition || !visiting.Add(type.Key)) return false;
        try
        {
            if (definition.IsEnum)
                return definition.EnumUnderlyingType is { } underlying && NumericStorage(program, underlying, visiting);
            TypeLayout layout = program.Layouts.Of(type);
            return layout.Known && layout.Size > 0 && layout.Fields.Length > 0 && layout.Fields.All(field =>
                field.Offset >= 0 && field.Size > 0 && (long)field.Offset + field.Size <= layout.Size &&
                NumericStorage(program, field.Type, visiting));
        }
        finally { visiting.Remove(type.Key); }
    }

    private static bool Enabled(ProgramAnalysis program, ulong address)
    {
        MethodDef[] methods = program.Model.Methods.Where(method => method.Address == address && method.IsStatic &&
            !method.IsVirtual && !method.IsAbstract && method.FullName == "Unity.Burst.BurstCompiler::get_IsEnabled" &&
            method.DeclaringType.Assembly.Name == "Unity.Burst" && method.GenericParameters.Length == 0 &&
            method.DeclaringType.GenericParameters.Length == 0 && method.Parameters.Length == 0 &&
            method.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Boolean }).ToArray();
        if (methods.Length != 1) return false;
        MethodAbi abi = program.Abi.For(methods[0], [], []);
        return abi.Known && !abi.UsesFullySharedRuntime && abi.Return == ReturnKind.Integer &&
            abi.Params is [{ Role: ParamRole.MethodInfo, Pass: PassKind.Integer, Position: 0, Count: 1 }];
    }

    private static bool Initializer(ProgramAnalysis program, A64Instruction call, HelperKind kind) =>
        call.Op == A64Op.Bl && program.Helpers.At(call.Target) is
            { IntArgs: 1, FloatArgs: 0, NoReturn: false, BufferFirst: false } helper && helper.Kind == kind;

    private static bool ProjectedManagedBody(ProgramAnalysis program, ulong address)
    {
        if (program.Model.Image is not ElfImage image ||
            BurstAotBindings.Body(image, address, ProjectedManaged) is not { } code ||
            new[] {21,152}.Any(i => !Initializer(program, code[i], HelperKind.MetadataInit)) ||
            new[] {93,162,194}.Any(i => !Initializer(program, code[i], HelperKind.ClassInit)) ||
            BurstAotBindings.Body(image, code[103].Target, Barycentric) == null ||
            BurstAotBindings.Body(image, code[185].Target, ReturnOnly) == null ||
            BurstAotBindings.Body(image, code[200].Target, ContainsProjected) == null ||
            BurstAotBindings.Body(image, code[187].Target, ToIntegerVector) is not { } convert) return false;
        if (!Initializer(program, convert[12], HelperKind.MetadataInit) ||
            !Initializer(program, convert[20], HelperKind.ClassInit)) return false;
        // The original float-to-integer helper passes only its own SP+8 to modf. The projected
        // operation passes only its own stack vectors to the four vector inputs of Contains;
        // the fifth input is the original projection, for which the full leaf reads 24 bytes.
        return new[] {27,57,87}.All(i => convert[i].Op == A64Op.Bl &&
            program.Helpers.At(convert[i].Target) is
                { Kind: HelperKind.Modf, IntArgs: 2, FloatArgs: 1, IsDouble: true, NoReturn: false, BufferFirst: false });
    }

    private static readonly int[] ProjectedBounds = [12,12,12,48,12,12,4,4];
    private static readonly int[] TriangleBounds = [12,12,12,12,12];
    // The last discriminator is loaded at byte 49; a nominal 48-byte projection is insufficient.
    private static readonly int[] RectBounds = [50,16,12];
    private static readonly BurstAotBindings.Pattern BranchThunk = new([0x14000000u], [0], [], []);
    private static readonly BurstAotBindings.Pattern ReturnOnly = new([0xD65F03C0u], [], [], []);

    private static readonly BurstAotBindings.Pattern ProjectedDispatcher = new(
    [
        0xF81A0FFEu,0xA9016FFCu,0xA90267FAu,0xA9035FF8u,0xA90457F6u,0xA9054FF4u,0xD002301Bu,0xF002061Cu,
        0xAA0703F3u,0x39741F68u,0xF947C79Cu,0xAA0603F4u,0xAA0503F5u,0xAA0403F6u,0xAA0303F7u,0xAA0203F8u,
        0xAA0103F9u,0xAA0003FAu,0x37000128u,0xF0020600u,0xF947C400u,0x97D85C96u,0xF0020600u,0xF947C000u,
        0x97D85C93u,0x52800028u,0x39341F68u,0xF9400380u,0xB940E408u,0x35000048u,0x97D85CECu,0xAA1F03E0u,
        0x94D06B77u,0x360002A0u,0x910023E0u,0xF90007FFu,0x94000414u,0xF94007E8u,0xB4000208u,0xAA1A03E0u,
        0xAA1903E1u,0xAA1803E2u,0xAA1703E3u,0xAA1603E4u,0xAA1503E5u,0xAA1403E6u,0xAA1303E7u,0xA9454FF4u,
        0xA94457F6u,0xA9435FF8u,0xA94267FAu,0xA9416FFCu,0xF84607FEu,0xD61F0100u,0xF0020608u,0xF947C108u,
        0xF9400100u,0xB940E408u,0x35000048u,0x97D85CCFu,0xAA1A03E0u,0xAA1903E1u,0xAA1803E2u,0xAA1703E3u,
        0xAA1603E4u,0xAA1503E5u,0xAA1403E6u,0xAA1303E7u,0xF90033FFu,0xA9454FF4u,0xA94457F6u,0xA9435FF8u,
        0xA94267FAu,0xA9416FFCu,0xF84607FEu,0x14002CAEu,
    ], [21,24,30,32,36,59,75], [6,7,19,22,54], [9,10,20,23,26,55]);

    private static readonly BurstAotBindings.Pattern TriangleDispatcher = new(
    [
        0xD10143FFu,0xA90167FEu,0xA9025FF8u,0xA90357F6u,0xA9044FF4u,0xF0023018u,0x90020639u,0xAA0403F3u,
        0x39741708u,0xF947C739u,0xAA0303F4u,0xAA0203F5u,0xAA0103F6u,0xAA0003F7u,0x37000128u,0xF0020600u,
        0xF947C400u,0x97D85D3Fu,0xF0020600u,0xF947C000u,0x97D85D3Cu,0x52800028u,0x39341708u,0xF9400320u,
        0xB940E408u,0x35000048u,0x97D85D95u,0xAA1F03E0u,0x94D06C20u,0x36000220u,0x910023E0u,0xF90007FFu,
        0x94000447u,0xF94007E5u,0xB4000185u,0xAA1703E0u,0xAA1603E1u,0xAA1503E2u,0xAA1403E3u,0xAA1303E4u,
        0xA9444FF4u,0xA94357F6u,0xA9425FF8u,0xA94167FEu,0x910143FFu,0xD61F00A0u,0xF0020608u,0xF947C108u,
        0xF9400100u,0xB940E408u,0x35000048u,0x97D85D7Cu,0xAA1703E0u,0xAA1603E1u,0xAA1503E2u,0xAA1403E3u,
        0xAA1303E4u,0xAA1F03E5u,0xA9444FF4u,0xA94357F6u,0xA9425FF8u,0xA94167FEu,0x910143FFu,0x14002CBDu,
    ], [17,20,26,28,32,51,63], [5,6,15,18,46], [8,9,16,19,22,47]);

    private static readonly BurstAotBindings.Pattern RectDispatcher = new(
    [
        0xD10103FFu,0xA9015FFEu,0xA90257F6u,0xA9034FF4u,0xD0022F36u,0xF0020537u,0xAA0203F3u,0x39775EC8u,
        0xF947C6F7u,0xAA0103F4u,0xAA0003F5u,0x370000C8u,0xF0020520u,0xF947C400u,0x97D7EC1Cu,0x52800028u,
        0x39375EC8u,0xF94002E0u,0xB940E408u,0x35000048u,0x97D7EC75u,0xAA1F03E0u,0x94CFFB00u,0x360001C0u,
        0x910023E0u,0xF90007FFu,0x94000213u,0xF94007E3u,0xB4000123u,0xAA1503E0u,0xAA1403E1u,0xAA1303E2u,
        0xA9434FF4u,0xA94257F6u,0xA9415FFEu,0x910103FFu,0xD61F0060u,0xAA1503E0u,0xAA1403E1u,0xAA1303E2u,
        0xA9434FF4u,0xAA1F03E3u,0xA94257F6u,0xA9415FFEu,0x910103FFu,0x14002A41u,
    ], [14,20,22,26,45], [4,5,12], [7,8,13,16]);

    private static readonly BurstAotBindings.Pattern ProjectedManaged = new(
    [
        0xD104C3FFu,0xFD006BE8u,0xF9006FFDu,0xA90E6FFEu,0xA90F67FAu,0xA9105FF8u,0xA91157F6u,0xA9124FF4u,
        0xF0022FBBu,0xAA0703F4u,0xAA0603F3u,0x39755F68u,0xAA0503FAu,0xAA0403F6u,0xAA0303F5u,0xAA0203F7u,
        0xAA0103F8u,0xAA0003F9u,0x350000C8u,0x900205C0u,0xF947C000u,0x97D82F9Du,0x52800028u,0x39355F68u,
        0xFD400303u,0xB900CBFFu,0xAA1903E8u,0xF90063FFu,0xFD4002E1u,0xBD400AE2u,0xB900BBFFu,0x52824DE9u,
        0x900205DBu,0xF9005BFFu,0x2D4016C4u,0xB900ABFFu,0x72A75069u,0x0E21D821u,0xF90053FFu,0xBD400AC0u,
        0x0E040D30u,0xB9009BFFu,0x5E21D842u,0xF9004BFFu,0x4DDF8503u,0xBD400B07u,0x2E30DC32u,0x0D409107u,
        0xD0FEAAA8u,0x0EA12866u,0x0F208463u,0x0E21D8E7u,0x0E21D863u,0x0E21D8C6u,0x2E30DCF6u,0x2E30DC73u,
        0x2E30DCD4u,0x6D401EA6u,0xBD448910u,0xAD01CBF6u,0x0EA00AD5u,0x0EA00A61u,0x0F9290D1u,0x0FB290F2u,
        0x0EA00A83u,0xAD00CFF4u,0x2E27DE73u,0x2E26DE94u,0x0F8490C4u,0x0F8590E5u,0x1E300857u,0xFD400AA2u,
        0x2E27DC21u,0x2E26DC63u,0x0E32D626u,0x2E22DED0u,0x0E33D687u,0x2E22DEB1u,0x0E25D484u,0x0F809040u,
        0x3D8003F7u,0xF947C37Bu,0x0E21D461u,0x0F979043u,0x0E30D4E5u,0xF9400360u,0xB940E408u,0x0E31D427u,
        0x0E23D4D0u,0x0E20D486u,0xAD0297E7u,0xAD039BF0u,0x35000088u,0x97D82FB4u,0xAD4297E7u,0xAD439BF0u,
        0x5E0C04A1u,0x5E0C04E3u,0x4EA51CA2u,0x5E0C0605u,0x4EA71CE0u,0x5E0C04C7u,0x4EB01E04u,0x97FFD23Bu,
        0xAD411FE5u,0x3DC007E6u,0x4EA61CC4u,0x1E270823u,0x6E0C0401u,0x5FA79000u,0x6E0C24A4u,0x2E0520C5u,
        0x0EA00826u,0x1E232800u,0x3DC003E3u,0x2E21DC84u,0x1E220863u,0x2E26DCA5u,0x1E202860u,0x0E25D484u,
        0x3DC013E5u,0x0F8290A5u,0xBD000B40u,0x0E24D4A4u,0x0E0C0483u,0xFD000344u,0xD0022F9Au,0xFC4042C5u,
        0x3967AB48u,0x6E0C0403u,0xBD4002C0u,0x1E203880u,0xBD4022A4u,0x0EA5D463u,0xFC4242A5u,0x1E240800u,
        0x2E25DC63u,0xAD4297E4u,0x2E21DCA1u,0x2E26DC84u,0x1E232800u,0x5E0C0463u,0x0E24D421u,0x1E202860u,
        0x3DC01FE3u,0x0F829062u,0x1E20C000u,0x0E21D448u,0xBD000280u,0x350000C8u,0xF00203C0u,0xF940E000u,
        0x97D82F1Au,0x52800028u,0x3927AB48u,0xF00203C8u,0xF940E108u,0x3DC023E0u,0xF9400100u,0x0EA0D508u,
        0xB940E408u,0x35000048u,0x97D82F6Fu,0x2E28DD00u,0xD0FEAAA8u,0x7E30D800u,0x1E21C008u,0xBD401D00u,
        0x1E202100u,0x54000465u,0xF9400328u,0xB9400B29u,0xAA1F03E0u,0x2D4006C0u,0xF940030Au,0xF90063E8u,
        0xB9400B08u,0xBD400AC2u,0xB900CBE9u,0xF94002E9u,0xB900BBE8u,0xB9400AE8u,0xF9005BEAu,0xF90053E9u,
        0xB900ABE8u,0x94D0F34Du,0xAA1F03E0u,0x97FFFE20u,0xAA0003E8u,0xF9400360u,0xB9009BE1u,0xF9004BE8u,
        0xB940E409u,0x35000049u,0x97D82F4Fu,0x910303E0u,0x9102C3E1u,0x910283E2u,0x910243E3u,0xAA1503E4u,
        0x97FFCF9Du,0x2F00E400u,0x7200001Fu,0x1E281C08u,0xBD400280u,0xBD402EA1u,0xF9406FFDu,0xA95157F6u,
        0x1E210800u,0xA9505FF8u,0xA94F67FAu,0xA94E6FFEu,0x1E202900u,0xFD406BE8u,0x1E200800u,0xBD000260u,
        0xA9524FF4u,0x9104C3FFu,0xD65F03C0u,
    ], [21,93,103,152,162,185,187,194,200], [8,19,32,48,126,150,155,164], [11,20,23,58,81,128,151,154,156,167]);

    private static readonly BurstAotBindings.Pattern TriangleManaged = new(
    [
        0xBD400823u,0xBD400800u,0xFD400046u,0xFD400001u,0xBD400872u,0xFD400030u,0x4EA31C64u,0x0E040405u,
        0xBD400851u,0x0EA1D4C2u,0x0EA1D607u,0xFD400077u,0x6E0C0644u,0x0EA1D6F4u,0x0E040453u,0x4EA21C56u,
        0x0EA5D485u,0x1E203A24u,0x6E0424F6u,0x6E0404F3u,0x0E0C04B5u,0x0F949273u,0x0FB492D4u,0x6E0C0495u,
        0x0E34D673u,0x2E35DCB4u,0x0E33D694u,0x5E0C0693u,0x1E202288u,0x54000148u,0x1E202268u,0x54000108u,
        0xAA0003E8u,0x2A1F03E0u,0xB9400909u,0xF9400108u,0xB9000889u,0xF9000088u,0xD65F03C0u,0x0EB0D6F6u,
        0x2E0220F8u,0x4EA71CF9u,0x6E0C2459u,0x0EA00ADAu,0x2E36DF36u,0x1E233A59u,0x2E3ADF18u,0x4EA51CBAu,
        0x6E0C049Au,0x0E38D6D6u,0x0F999358u,0x0E36D718u,0x5E0C0719u,0x1E202308u,0x1E38A722u,0x540002A9u,
        0x0EA00A96u,0x1E202288u,0x2E38DED6u,0x0E0C06DAu,0x0EB6D756u,0x540002ABu,0x1E202308u,0x54000268u,
        0x1E2022C8u,0x54000228u,0x0EB8D682u,0x2A1F03E0u,0x2E22FE82u,0x0F8290E3u,0x2E22DCA2u,0x0E23D421u,
        0x1E222800u,0xFD000081u,0xBD000880u,0xD65F03C0u,0xB9400828u,0xF9400029u,0x2A1F03E0u,0xB9000888u,
        0xF9000089u,0xD65F03C0u,0x0EA6D6F7u,0x0E0C045Au,0x4EA21C5Bu,0x1E313A52u,0x2E0522B5u,0x6E0C24FBu,
        0x0E873B5Au,0x0EA00AFCu,0x0F9292B2u,0x2E37DF77u,0x2E3CDF5Au,0x0E3AD6F7u,0x0E37D655u,0x5E0C06B7u,
        0x1E2022A8u,0x1E35A6E2u,0x54000249u,0x2E35DE92u,0x1E202268u,0x0E0C0654u,0x0EB2D692u,0x5400020Bu,
        0x1E2022A8u,0x540001C8u,0x1E202248u,0x54000188u,0x1E353A63u,0x2A1F03E0u,0x1E231A63u,0x0F839042u,
        0x1E230883u,0x0E22D421u,0x1E232800u,0x17FFFFD6u,0xB9400848u,0xF9400049u,0x17FFFFD8u,0x2E35DF13u,
        0x1E390AFAu,0x1E383B34u,0x1E3A3A73u,0x1E202288u,0x540002EAu,0x1E322A63u,0x1E2E1006u,0x52800020u,
        0x5E0C0431u,0x1E232AC3u,0x1E2318C3u,0x1E230A46u,0x1E230AC3u,0x1E2708D0u,0x5FA790C7u,0x1E2508C5u,
        0x1E220866u,0x5FA29062u,0x1E230883u,0x1E302821u,0x1E272A27u,0x1E252800u,0x1E2128C1u,0x1E272842u,
        0x1E202860u,0x2D000881u,0x17FFFFB8u,0x1E353AF5u,0x1E2022A8u,0x54FFFD0Bu,0x1E202268u,0x54FFFCC8u,
        0x1E352A80u,0x0EB0D4C1u,0x2A1F03E0u,0x1E233A22u,0x1E201A80u,0x0F809021u,0x1E200840u,0x0E21D601u,
        0x1E202860u,0x17FFFFA8u,
    ], [], [], []);

    private static readonly BurstAotBindings.Pattern RectManaged = new(
    [
        0x52824DE8u,0xFD400020u,0x72A75068u,0x0E21D801u,0x0E040D00u,0x3940C408u,0x2E20DC21u,0x340002E8u,
        0xFD400422u,0xBD400043u,0x91002048u,0x0E21D842u,0x0D409103u,0x52AFF008u,0x0E040D04u,0x2E20DC40u,
        0x0EA0F862u,0x2EA0E465u,0x2EA43442u,0x0EA21CA2u,0x2EE21C60u,0x0EA0F802u,0x2EA0E425u,0x2EA43442u,
        0x0EA21CA2u,0x2EA21C20u,0x0EA3D400u,0x2E20DC00u,0x7E30D800u,0xD65F03C0u,0xAA0203E8u,0xF0FEA9C9u,
        0x5E0C0427u,0x0DDFC902u,0xBD448925u,0x2D410C20u,0xBD400106u,0x52AFF008u,0x5E21D804u,0x2F00E400u,
        0x5E21D863u,0x1E250884u,0x1E263806u,0x1E250863u,0x2D414005u,0x6E0C0481u,0xBD400844u,0x1E2508C5u,
        0x1E3008C6u,0x1E2438E7u,0x1E243863u,0x2D404404u,0x0EA2D421u,0x2D424002u,0x0E0404A5u,0x0E0404C6u,
        0x1E2208F2u,0x1E3008E7u,0x0F849024u,0x1E220862u,0x1E300863u,0x0F919021u,0x0E040650u,0x0E0404E7u,
        0x0E25D484u,0x0E040442u,0x0E040463u,0x0E26D421u,0x0E30D485u,0x0E22D482u,0x0E27D426u,0x0E23D421u,
        0x2D430C04u,0x0F8390A5u,0x0F839042u,0x0F8490C3u,0x0F849021u,0x0EA3D4A3u,0x0EA1D444u,0x2EA1D441u,
        0x0E040D02u,0x2EA3E485u,0x2EA23421u,0x0EA11CA2u,0x2EA4E465u,0x2E641C62u,0x0EA11CA1u,0x5E0C0445u,
        0x2E641C61u,0x1E2600A9u,0x5E0C0423u,0x12007929u,0x6B08013Fu,0x1E260069u,0x1E259448u,0x12007929u,
        0x1E254C42u,0x6B08013Fu,0x1E239420u,0x1E23CC21u,0x1E207820u,0x1E260009u,0x12007929u,0x6B08013Fu,
        0x1E229408u,0x1E204C40u,0x1E200800u,0xD65F03C0u,
    ], [], [31], [34]);

    private static readonly BurstAotBindings.Pattern ContainsProjected = new(
    [
        0xD10083FFu,0xBD400C80u,0x52A89009u,0xA9017FFFu,0xA9007FFFu,0xAA0403F0u,0x0E040D21u,0x2940304Du,
        0x29402C6Eu,0xB9400808u,0xB940082Fu,0xB940084Au,0xB9400869u,0x0DDF9200u,0x52AFF011u,0xFD400202u,
        0xFD400885u,0x0E040E23u,0xFD400027u,0x0F046410u,0x2E21DC04u,0x2E21DC46u,0x2E21DCA1u,0xFD400005u,
        0x0F36FC00u,0x0F36FC42u,0x4B0801EFu,0x4B08014Au,0x4B080128u,0x2EA584E7u,0x1E2600B1u,0x0E23E484u,
        0x0EA00821u,0x0E23E4C6u,0x4B1101ADu,0x4B1101CEu,0x2EA41E00u,0x0EA008E4u,0x0E23E423u,0x0EA1B831u,
        0x2EA61E02u,0x0EA09C81u,0x0E040DE4u,0x0E0C3C10u,0x2E711E03u,0x0E0C3CAFu,0x0E0C3C40u,0x0EA294E1u,
        0x1B107DB1u,0x4B0F018Cu,0x4B0F016Bu,0x1B107DD0u,0x1B00458Fu,0x1E260051u,0x1B004170u,0x1E260000u,
        0x0EA39481u,0x1B117DADu,0x1B117DCEu,0x0E0C3C71u,0x1B00396Bu,0x1E26006Eu,0x0EA0A820u,0x1B00358Cu,
        0x1B113D49u,0x2F2A1401u,0x1B11410Du,0x1B0E314Au,0x1B0E2D0Bu,0x110FFD28u,0x7100013Fu,0x110FFDACu,
        0x1A89B109u,0x710001BFu,0x1A8DB18Cu,0x110FFD48u,0x7100015Fu,0x110FFD6Du,0x1A8AB108u,0x7100017Fu,
        0x1A8BB1AAu,0x130A7D0Bu,0x130A7D29u,0x130A7D4Au,0x0F360420u,0xAA0A816Bu,0x2EA13801u,0xF90007EBu,
        0x130A7D8Bu,0x2F20A400u,0xD3607D6Du,0xB3607D69u,0xFD0003E1u,0xF84043ECu,0xF9000FE9u,0x4E183C29u,
        0x1E26000Fu,0x9E670182u,0x93407D8Cu,0x4B0F014Fu,0x4E181DA2u,0x910043EDu,0x4D0085A1u,0xF84143EDu,
        0x6EE18442u,0xCB0901A9u,0x92607DB0u,0x9360FD29u,0x9B2F7D29u,0x4F600441u,0x4E183C2Eu,0x9E66002Fu,
        0x9B0EA5E9u,0xCB1003EFu,0x4B88294Eu,0xD360FDB0u,0x4B882BE8u,0x9B2A7DAAu,0x9360FDEDu,0x9B2BA98Au,
        0x4B10016Bu,0x9B2E7DACu,0x9B2BB108u,0xF100055Fu,0xFA41B920u,0xAA0A010Au,0xFA41B900u,0xAA0A0129u,
        0xFA40A920u,0x1A9FB7E0u,0x910083FFu,0xD65F03C0u,
    ], [], [], []);

    private static readonly BurstAotBindings.Pattern Barycentric = new(
    [
        0x1E213871u,0x1E203854u,0x1E2038D2u,0x1E2138F3u,0x1E203895u,0x1E2138B6u,0x1E320A80u,0x1E330A21u,
        0x1E212810u,0x1E320AA0u,0x1E330AC1u,0x1E212800u,0x1E202208u,0x540000E8u,0x1E202008u,0x540000A8u,
        0x2F00E401u,0x2F00E402u,0x1E2E1000u,0xD65F03C0u,0x1E2238C1u,0x1E2338E2u,0x1E210A83u,0x1E220A32u,
        0x1E210AA1u,0x1E220AC2u,0x1E322872u,0x1E222833u,0x2F00E402u,0x1E2E1001u,0x1E202248u,0x1E32A662u,
        0x540003A9u,0x1E330A01u,0x1E200A43u,0x1E202208u,0x1E233823u,0x5400014Bu,0x1E202248u,0x54000108u,
        0x1E202068u,0x540000C8u,0x1E323A00u,0x1E201A01u,0x1E2E1000u,0x1E213800u,0xD65F03C0u,0x1E2438C1u,
        0x1E2538E2u,0x1E210AA4u,0x1E220AC5u,0x1E210A81u,0x1E220A22u,0x1E252884u,0x1E222825u,0x2F00E401u,
        0x1E202088u,0x540000CBu,0x1E2420A0u,0x1E2E1002u,0x54000068u,0x2F00E400u,0xD65F03C0u,0x1E2008A2u,
        0x1E240A06u,0x1E202008u,0x1E263842u,0x5400012Bu,0x1E202088u,0x540000E8u,0x1E202048u,0x540000A8u,
        0x1E243802u,0x1E221802u,0x1E2E1000u,0x1400000Eu,0x1E240A41u,0x1E3308A6u,0x1E323A60u,0x1E263821u,
        0x1E202008u,0x5400014Au,0x1E222820u,0x1E2E1004u,0x1E202860u,0x1E201880u,0x1E200841u,0x1E200862u,
        0x1E213880u,0x1E223800u,0xD65F03C0u,0x1E2438A4u,0x1E202088u,0x54FFFEABu,0x1E202028u,0x54FFFE68u,
        0x1E242801u,0x1E211802u,0x1E2E1000u,0x1E223801u,0x17FFFFD9u,
    ], [], [], []);

    private static readonly BurstAotBindings.Pattern ToIntegerVector = new(
    [
        0xD10103FFu,0x6D012BEBu,0x6D0223E9u,0xA9034FFEu,0x1E204048u,0x1E204029u,0xF0022FB3u,0x1E20400Au,
        0x39755A68u,0x350000C8u,0xB0021540u,0x91282000u,0x97D830CBu,0x52800028u,0x39355A68u,0xB0021548u,
        0x91282108u,0xF9400100u,0xB940E408u,0x35000048u,0x97D83122u,0x52A88F48u,0x910023E0u,0x1E270100u,
        0x1E20094Bu,0x1E22C16Au,0x1E604140u,0x94ECCCE7u,0x1E202168u,0x540000EAu,0x1E7C1001u,0x1E612000u,
        0x540001C1u,0xFD4007E0u,0x1E7E1001u,0x14000006u,0x1E6C1001u,0x1E612000u,0x54000161u,0x1E6E1001u,
        0xFD4007E0u,0x9E780008u,0x1E612801u,0xF240011Fu,0x1E610C0Au,0x14000006u,0x1E612940u,0x1E64C00Au,
        0x14000003u,0x1E612940u,0x1E65400Au,0x52A88F48u,0x910023E0u,0x1E270100u,0x1E20092Bu,0x1E22C169u,
        0x1E604120u,0x94ECCCC9u,0x1E202168u,0x540000EAu,0x1E7C1001u,0x1E612000u,0x540001C1u,0xFD4007E0u,
        0x1E7E1001u,0x14000006u,0x1E6C1001u,0x1E612000u,0x54000161u,0x1E6E1001u,0xFD4007E0u,0x9E780008u,
        0x1E612801u,0xF240011Fu,0x1E610C09u,0x14000006u,0x1E612920u,0x1E64C009u,0x14000003u,0x1E612920u,
        0x1E654009u,0x52A88F48u,0x910023E0u,0x1E270100u,0x1E20090Bu,0x1E22C168u,0x1E604100u,0x94ECCCABu,
        0x1E202168u,0x540000EAu,0x1E7C1001u,0x1E612000u,0x540001C1u,0xFD4007E0u,0x1E7E1001u,0x14000006u,
        0x1E6C1001u,0x1E612000u,0x54000161u,0x1E6E1001u,0xFD4007E0u,0x9E780008u,0x1E612801u,0xF240011Fu,
        0x1E610C00u,0x14000006u,0x1E612900u,0x1E64C000u,0x14000003u,0x1E612900u,0x1E654000u,0xD2EFFE09u,
        0x1E780128u,0xD2F0000Au,0x9E670121u,0x1E780149u,0x52B0000Bu,0xA9434FFEu,0x1E612120u,0xD3607D08u,
        0x6D4223E9u,0x9A880148u,0x1E612140u,0x1E78000Au,0x6D412BEBu,0x9A890169u,0x1E612000u,0xAA090100u,
        0x9A8A0161u,0x910103FFu,0xD65F03C0u,
    ], [12,20,27,57,87], [6,10,15], [8,11,14,16]);

    private static readonly BurstAotBindings.Pattern ProjectedAot = new(
    [
        0xA9BF7BFDu,0x910003FDu,0xFD400000u,0x91002008u,0xFD400021u,0xFD400042u,0x6D401464u,0x4D408100u,
        0x91002028u,0xFD400086u,0x4D408101u,0x91002048u,0xBD400894u,0x4D408102u,0x52824DE8u,0x0F869087u,
        0x72A75068u,0x4E21D800u,0x0FA690A6u,0x4E21D821u,0x4E040D03u,0x4E21D842u,0x6E23DC00u,0x0E26D4E7u,
        0x6E23DC21u,0x6E23DC42u,0xFD400863u,0x0F809090u,0x0FA090B1u,0x0F949074u,0x0F819092u,0x0FA190B3u,
        0x0F829084u,0x0FA290A5u,0x0E31D606u,0x0F809870u,0x0E33D651u,0x0F819872u,0x0F829863u,0x0E25D484u,
        0x0E30D4C5u,0x0E32D626u,0x0E23D484u,0x0E27D683u,0x0EA5D4D3u,0x0EA5D494u,0x0EA5D467u,0x2E27DE70u,
        0x2E27DE87u,0x0E9038F1u,0x0E9078E7u,0x0E27D627u,0x5E0C04F5u,0x1E2022A8u,0x540000C8u,0x1E2020E8u,
        0x54000088u,0xD0FFFCE8u,0x3DC38507u,0x1400001Eu,0x0EA6D470u,0x2E30DE71u,0x2E30DE90u,0x0E903A32u,
        0x0E907A30u,0x0E30D651u,0x5E0C0632u,0x1E202228u,0x1E31A642u,0x54000249u,0x2E31DCF0u,0x1E2022A8u,
        0x0E0C0616u,0x0EB0D6D0u,0x5400120Bu,0x1E202228u,0x540011C8u,0x1E202208u,0x54001188u,0x1E313AA7u,
        0x1E271AB0u,0x1E2E1007u,0x1E3038F1u,0x6F00E407u,0x6E040627u,0x6E0C0607u,0x14000003u,0xF0FFFCE8u,
        0x3DC03107u,0x0F8790A5u,0x0FA790C6u,0x910020A8u,0x0F879884u,0x4F879000u,0x4FA79021u,0x0E26D4A5u,
        0x4E21D400u,0x4F879841u,0x0E25D484u,0x4E20D421u,0x0EA3D483u,0x4D008101u,0x91002088u,0xFD0000A1u,
        0x2E23DC62u,0xFD401063u,0x7E30D840u,0xFD400082u,0x4D408102u,0x9100A068u,0x4D408103u,0x529AE148u,
        0x1E21C000u,0x72A78468u,0x4EA2D421u,0x6E21DC61u,0x7E30D822u,0x5E140421u,0x1E222821u,0x1E270102u,
        0x1E20C021u,0xBD0000E1u,0x1E222000u,0x54000B05u,0x91002008u,0xFD400082u,0xBD400883u,0x6D401865u,
        0x52A88F49u,0xFD400867u,0x4DDFC810u,0x1E270124u,0x91002029u,0x9100204Au,0x0F36FCA5u,0x0F36FCC6u,
        0x4EB01E12u,0x1E220891u,0x5FA29082u,0x1E240863u,0x0DDF9032u,0x1E274231u,0x1E274042u,0x4DDF8052u,
        0x4D40C813u,0x4EB31E64u,0x1E38022Bu,0x4D40C911u,0x1E380048u,0x1E274062u,0x0D409024u,0x4EB11E23u,
        0x4E1C1D72u,0x4D408044u,0x0D409123u,0x1E380049u,0x6EB08642u,0x4E1C1D04u,0x4D408143u,0x4F858050u,
        0x4FA58042u,0x0F36FCE5u,0x4E1C1D23u,0x6EB38484u,0x6F860090u,0x6FA60082u,0x6EB18463u,0x6F850070u,
        0x6FA50062u,0x4EA0AA03u,0x4EA0A844u,0x6F2A1470u,0x6F2A1482u,0x4F360603u,0x4F360442u,0x6E036064u,
        0x6E026045u,0x4E1C0446u,0x4E1C0467u,0x6EA284C6u,0x6E034084u,0x6E0240A5u,0x0E0C3CC8u,0x1E2600CFu,
        0x0E143CC9u,0x6EA38484u,0x6EA384E3u,0x6EA284A2u,0x0E0C3C8Cu,0x1E26008Eu,0x0E0C3C6Au,0x0E0C3C4Bu,
        0x0E143C8Du,0x1E260050u,0x0E143C71u,0x0E143C40u,0x2F00E402u,0x9B2F7DCEu,0x1E26006Fu,0x9B287D88u,
        0x9B2BA148u,0x9B30B9EEu,0x9B297DA9u,0x9B20A629u,0xF100051Fu,0xAA0801C8u,0xFA41B9C0u,0xAA090108u,
        0xFA41B920u,0xBA41A900u,0x1E20CC40u,0xBD402C62u,0x1E220821u,0x1E212800u,0x1E200800u,0xBD0000C0u,
        0xA8C17BFDu,0xD65F03C0u,0x0EA4D475u,0x2E35DE73u,0x2E35DE94u,0x0E943A75u,0x0E947A73u,0x0E33D6B4u,
        0x5E0C0695u,0x1E2022A8u,0x1E35A682u,0x54000229u,0x2E34DCF3u,0x1E2020E8u,0x0E0C0676u,0x0EB6D673u,
        0x540001EBu,0x1E2022A8u,0x540001A8u,0x1E202268u,0x54000168u,0x1E3538F0u,0x1E3018F0u,0x1E2E1007u,
        0x1E3038F1u,0x6F00E407u,0x6E040627u,0x1400001Fu,0xD0FFFCE8u,0x3DC3B907u,0x17FFFF63u,0x1E350A36u,
        0x1E320A97u,0x1E313A47u,0x1E373AD1u,0x1E2020E8u,0x5400016Au,0x1E332A27u,0x1E2E1011u,0x1E272A07u,
        0x1E271A27u,0x1E270A72u,0x1E270A10u,0x1E323A27u,0x1E3038E7u,0x6E0C0647u,0x1400000Cu,0x1E353A92u,
        0x1E202248u,0x54FFFE8Bu,0x1E202228u,0x54FFFE48u,0x1E3228F0u,0x1E3018F0u,0x1E2E1007u,0x1E3038F1u,
        0x6F00E407u,0x6E0C0627u,0x6E140607u,0x17FFFF46u,
    ], [], [57,87,244], [58,88,245]);

    private static readonly BurstAotBindings.Pattern TriangleAot = new(
    [
        0xA9BF7BFDu,0x910003FDu,0xFD400021u,0xFD400000u,0x91002028u,0xFD400070u,0x91002009u,0x9100206Au,
        0x4D408101u,0x4D408120u,0xFD400044u,0x4D408150u,0x91002048u,0x4D408104u,0x4EA0D422u,0x4EA0D605u,
        0x4EA0D483u,0x6E25DC46u,0x6E25DC65u,0x7E30D8C7u,0x5E1404C6u,0x1E2728C7u,0x7E30D8A6u,0x5E1404A5u,
        0x1E2628A5u,0x1E2020E8u,0x54000128u,0x1E2020A8u,0x540000E8u,0x2A1F03E0u,0x91002088u,0xFD000080u,
        0x4D008100u,0xA8C17BFDu,0xD65F03C0u,0x4EA1D606u,0x6E26DC51u,0x6E26DC66u,0x7E30DA32u,0x5E140631u,
        0x7E30D8D3u,0x5E1404C6u,0x1E322A31u,0x1E3328D2u,0x1E202228u,0x1E31A642u,0x54000289u,0x1E3208E6u,
        0x1E250A33u,0x1E2020E8u,0x1E3338C6u,0x540002CBu,0x1E202228u,0x54000288u,0x1E2020C8u,0x54000248u,
        0x1E3138E1u,0x1E2118E1u,0x4F819041u,0x4E21D400u,0x2A1F03E0u,0x91002088u,0xFD000080u,0x4D008100u,
        0xA8C17BFDu,0xD65F03C0u,0x2A1F03E0u,0x4EA11C20u,0x91002088u,0xFD000080u,0x4D008100u,0xA8C17BFDu,
        0xD65F03C0u,0x4EA4D610u,0x6E30DC73u,0x6E30DC50u,0x7E30DA74u,0x5E140673u,0x7E30DA15u,0x5E140616u,
        0x1E342A70u,0x1E352AD3u,0x1E202208u,0x1E30A662u,0x540001C9u,0x1E250A74u,0x1E3008E7u,0x1E2020A8u,
        0x1E273A87u,0x5400020Bu,0x1E202208u,0x540001C8u,0x1E2020E8u,0x54000188u,0x1E3038A1u,0x1E2118A1u,
        0x4F819061u,0x17FFFFDAu,0x2A1F03E0u,0x4EA41C80u,0x91002088u,0xFD000080u,0x4D008100u,0xA8C17BFDu,
        0xD65F03C0u,0x1E300A34u,0x1E320A75u,0x1E313A45u,0x1E353A91u,0x1E2020A8u,0x5400022Au,0x1E272A21u,
        0x1E2E1004u,0x52800020u,0x1E2128C1u,0x1E211881u,0x1E2108E4u,0x1E2108C1u,0x4F849042u,0x4F819061u,
        0x4E22D400u,0x4E20D420u,0x91002088u,0xFD000080u,0x4D008100u,0xA8C17BFDu,0xD65F03C0u,0x1E303A70u,
        0x1E202208u,0x54FFFDCBu,0x1E202228u,0x54FFFD88u,0x1E3028A0u,0x4EA1D482u,0x1E2018A0u,0x4F809040u,
        0x4E20D420u,0x2A1F03E0u,0x91002088u,0xFD000080u,0x4D008100u,0xA8C17BFDu,0xD65F03C0u,
    ], [], [], []);

    private static readonly BurstAotBindings.Pattern RectAot = new(
    [
        0xA9BF7BFDu,0x910003FDu,0xFD400020u,0x3940C408u,0x0E21D800u,0x34000248u,0xFD400421u,0x52824DE8u,
        0xFD400043u,0x72A75068u,0x0E040D02u,0x0E21D821u,0x91002048u,0x0D409103u,0x2E22DC21u,0x2E22DC00u,
        0x0EA3C421u,0x0E20C420u,0x0EA3D400u,0x2E20DC00u,0x7E30D800u,0xA8C17BFDu,0xD65F03C0u,0x6F00E401u,
        0xFD400042u,0x91002048u,0x2D411023u,0x6F00E405u,0x4D408102u,0x52824DE8u,0x72A75068u,0x6E040401u,
        0x5E21D863u,0x5E21D884u,0x6EA0F842u,0x4E040D07u,0x4EA11C26u,0x6E040465u,0x6E140481u,0x4EA21C43u,
        0x4EA21C50u,0x4EA21C51u,0x6E142406u,0x4E27CC30u,0x4E27CCC3u,0x4EA51CA6u,0x6E142405u,0x6D400400u,
        0x6E140486u,0x0F839004u,0x4E27CCA2u,0x0FB09025u,0x4E27CCD1u,0x6D414807u,0x0FA31024u,0x0FA29026u,
        0x0F901005u,0x0FB19021u,0x0F8318E4u,0x0F9018E5u,0x0F821006u,0x0F911001u,0x0E853880u,0x0F8218E6u,
        0x0E857882u,0x0F9118E1u,0x6E1804C0u,0x0E0C04C3u,0x6E1C0420u,0x6E180462u,0x1E214243u,0x4FB29000u,
        0x6E1C2422u,0x4F831040u,0x2F00E402u,0x6E30C801u,0x6EB0C800u,0x1E227821u,0x1E206820u,0x1E200800u,
        0xA8C17BFDu,0xD65F03C0u,
    ], [], [], []);
}
