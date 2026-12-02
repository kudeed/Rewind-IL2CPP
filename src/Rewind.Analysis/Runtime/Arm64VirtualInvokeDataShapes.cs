using System.Security.Cryptography;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// The ARM64 helper returning a pointer to a generic VirtualInvokeData is
/// anchored by the public il2cpp_object_get_virtual_method export. The public wrapper calls the
/// helper and immediately dereferences the returned VirtualInvokeData, proving non-null on return.
/// The helper's missing-method path is separately bounded and ends in the runtime exception reporter.
/// </summary>
internal static class Arm64VirtualInvokeDataShapes
{
    internal sealed record Contract(ulong Resolver, ulong PublicWrapper, ulong MissingMethodPath, ulong ExceptionReporter);

    internal static int Add(Il2CppModel model, ModelCodeContext context, RuntimeHelpers helpers)
    {
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.PointerSize != 8 ||
            !model.Image.Exports.TryGetValue("il2cpp_object_get_virtual_method", out ulong export))
            return 0;

        var bodies = new Arm64RuntimeDispatchShapes.CompleteBodies(model.Image, context.FunctionStarts, context.IsManaged);
        Contract? contract = FromExports(export, bodies.Read, context.IsManaged);
        if (contract == null || helpers.At(contract.Resolver) != null) return 0;

        helpers.Add(contract.Resolver, new HelperInfo(HelperKind.VirtualInvokeDataResolver, 3, false, true,
            "generic VirtualInvokeData resolver (complete il2cpp_object_get_virtual_method export contract)"));
        return 1;
    }

    internal static Contract? FromExports(ulong export, Func<ulong, A64Instruction[]> body,
        Func<ulong, bool> isManaged)
    {
        if (export == 0 || isManaged(export)) return null;
        A64Instruction[] stub = body(export);
        ulong wrapperAddress;
        if (stub.Length == 1 && stub[0].Op == A64Op.B && stub[0].Target != export)
            wrapperAddress = stub[0].Target;
        else
            wrapperAddress = export;
        if (isManaged(wrapperAddress)) return null;

        A64Instruction[] wrapper = body(wrapperAddress);
        // Unity 2022.3.62f2's public wrapper searches the ordinary vtable first. On a miss it
        // calls the resolver at instruction 27, branches to the common continuation, and loads
        // MethodInfo from returnedData + 8 without a null check.
        if (wrapper.Length != 53 ||
            Hash(wrapper) != "f464fdbc55e194ea712abdb316933bb52a20bb555072ae09c3312bcbb705d558" ||
            !Words(wrapper, (0, 0xF81E0FFE), (1, 0xA9014FF4), (2, 0x79409828),
                (3, 0xAA0103F3), (4, 0x121B0508), (5, 0x7101011F), (6, 0x540004C1),
                (15, 0xF9400008), (16, 0x7940A262), (17, 0x79425D09), (18, 0xB4000129),
                (19, 0xF940590A), (20, 0x9100214A), (21, 0xF85F814B), (22, 0xEB01017F),
                (23, 0x540000C0), (24, 0xF1000529), (25, 0x9100414A), (26, 0x54FFFF61),
                (28, 0x14000005), (33, 0x91002008), (34, 0xF9400114)))
            return null;
        if (wrapper[27].Op != A64Op.Bl || wrapper[27].Target == 0 ||
            wrapper[28].Op != A64Op.B || wrapper[28].Target != wrapper[33].Address ||
            wrapper[34].Address != wrapper[33].Address + 4)
            return null;
        ulong resolver = wrapper[27].Target;
        if (isManaged(resolver)) return null;

        A64Instruction[] helper = body(resolver);
        if (helper.Length != 33 ||
            Hash(helper) != "a667222ae7db03e8a73f7142a73ea0898a8a8c0caad76cf844f50e83d49a3330" ||
            !Words(helper, (0, 0xA9BD5FFE), (1, 0xA90157F6), (2, 0xA9024FF4),
                (3, 0xF9400015), (4, 0xAA0003F6), (5, 0x2A0203F3), (6, 0xAA0103F4),
                (7, 0xAA1503E0), (9, 0xAA0003F7), (10, 0xB50001C0), (11, 0x3944DAA8),
                (12, 0x36200228), (13, 0xF9400AC8), (14, 0xB40001E8), (15, 0xAA1603E0),
                (16, 0xAA1403E1), (17, 0x2A1303E2), (19, 0xB4000140), (20, 0xF9400408),
                (21, 0xAA0003F7), (22, 0xF9401100), (24, 0xA9424FF4), (25, 0xA94157F6),
                (26, 0xAA1703E0), (27, 0xA8C35FFE), (28, 0xD65F03C0), (29, 0xAA1503E0),
                (30, 0xAA1403E1), (31, 0x2A1303E2)))
            return null;
        if (!Call(helper[8], 0x1F4CFDC) || !Call(helper[18], 0x1F08CC8) ||
            !Call(helper[23], 0x1EE05B4) || helper[32].Op != A64Op.Bl ||
            helper[32].Target != helper[32].Address + 4)
            return null;

        // The cold continuation constructs the missing-method diagnostic and tail-calls its
        // exception reporter. Its complete FDE has no RET; a prefix or neighboring function
        // is not allowed to establish the no-return contract.
        ulong missing = helper[32].Target;
        if (isManaged(missing)) return null;
        A64Instruction[] cold = body(missing);
        if (cold.Length != 187 ||
            Hash(cold) != "9ee13be03a194946eb4997ff657545b64c5faacfbf4c6749421f03a5b7c855c0" ||
            cold.Any(i => i.Op == A64Op.Ret) ||
            cold[^1].Op != A64Op.Bl || cold[^1].Address + 4 != missing + 0x2EC)
            return null;
        ulong reporter = cold[^1].Target;
        if (reporter == 0 || isManaged(reporter)) return null;
        A64Instruction[] exception = body(reporter);
        if (exception.Length != 34 ||
            Hash(exception) != "c96f830ffee3e5fdfb2485b045ac0e3c6e777d32e48372454f8033b97909f84f" ||
            exception.Any(i => i.Op == A64Op.Ret) ||
            exception[^1].Op != A64Op.Bl || exception[^1].Address + 4 != reporter + 0x88)
            return null;

        return new Contract(resolver, wrapperAddress, missing, reporter);
    }

    private static string Hash(A64Instruction[] instructions)
    {
        byte[] bytes = new byte[instructions.Length * 4];
        for (int i = 0; i < instructions.Length; i++)
            BitConverter.TryWriteBytes(bytes.AsSpan(i * 4, 4), instructions[i].Word);
        return Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
    }

    private static bool Call(A64Instruction instruction, ulong target) =>
        instruction.Op == A64Op.Bl && instruction.Target == target;

    private static bool Words(A64Instruction[] instructions, params (int Index, uint Word)[] expected) =>
        expected.All(x => instructions[x.Index].Word == x.Word);
}
