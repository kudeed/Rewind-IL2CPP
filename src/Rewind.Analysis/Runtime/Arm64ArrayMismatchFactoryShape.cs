using System.Text;
using Rewind.Analysis.Arm64;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// The complete no-message exception factory, anchored independently by public corlib,
/// exception-factory, class lookup, allocation and constructor-invocation exports.
/// Identification does not discard physical result lanes or prove any caller.
/// </summary>
internal static class Arm64ArrayMismatchFactoryShape
{
    internal sealed record Contract(ulong Corlib, ulong Factory);

    internal static int Add(NativeImage image, Func<ulong, bool> isManaged, RuntimeHelpers helpers,
        IEnumerable<ulong>? knownEntries = null)
    {
        if (image.Arch != CpuArch.Arm64 || image.PointerSize != 8) return 0;
        var bodies = new Arm64CompleteHelperBodies(image, isManaged, knownEntries);
        Contract? contract = FromExports(image.Exports, bodies.Body);
        if (contract == null) return 0;
        bool Text(ulong address, string value) =>
            bodies.ReadOnlyBytes(address, Encoding.UTF8.GetBytes(value + "\0"));
        var roots = bodies.Sizes.Where(p => p.Value == 36 && helpers.At(p.Key) == null &&
            Matches(bodies.Body(p.Key), contract, Text)).Select(p => p.Key).ToHashSet();
        int added = 0;
        foreach (ulong start in bodies.Sizes.Keys)
        {
            if (helpers.At(start) != null || !roots.Contains(bodies.ResolveBranch(start))) continue;
            helpers.Add(start, new HelperInfo(HelperKind.GetArrayTypeMismatchException, 0, false, true,
                "complete ARM64 null-message ArrayTypeMismatchException factory (caller proof required)")
            { ArrayMismatchFactoryCallerProof = true });
            added++;
        }
        return added;
    }

    internal static Contract? FromExports(IReadOnlyDictionary<string, ulong> exports,
        Func<ulong, A64Instruction[]> body)
    {
        ulong Target(string name)
        {
            if (!exports.TryGetValue(name, out ulong address)) return 0;
            A64Instruction[] wrapper = body(address);
            return wrapper.Length == 1 && Arm64CompleteHelperBodies.TailBranch(wrapper[0]) &&
                wrapper[0].Target != address && body(wrapper[0].Target).Length != 0 ? wrapper[0].Target : 0;
        }
        ulong corlib = Target("il2cpp_get_corlib"), factory = Target("il2cpp_exception_from_name_msg");
        ulong lookup = Target("il2cpp_class_from_name"), initialize = Target("il2cpp_runtime_object_init");
        if (corlib == 0 || factory == 0 || lookup == 0 || initialize == 0 ||
            new[] { corlib, factory, lookup, initialize }.Distinct().Count() != 4 ||
            !exports.TryGetValue("il2cpp_object_new", out ulong allocationExport)) return null;
        A64Instruction[] allocation = body(allocationExport);
        // The public wrapper has a catch-and-return-null arm. The native factory calls
        // its allocation operation directly, so allocation exceptions propagate just
        // as they do from managed newobj; the wrapper's catch is not copied.
        if (!Schedule(allocation, [
                0xF81F0FFE, 0, 0xF84107FE, 0xD65F03C0,
                0, 0, 0xAA1F03E0, 0x17FFFFFB]) ||
            body(allocation[1].Target).Length == 0) return null;

        A64Instruction[] api = body(factory);
        // Full UTF-8-message entry including its EH cleanup. With x3 == 0 the branch
        // bypasses conversion, creates a StringView of length zero, and forwards it.
        // Both normal cleanup and unwind see the zero ownership flag. No message
        // allocation, message-field store or arbitrary additional call can run.
        if (!Schedule(api, [
                0xD10183FF, 0xA90457FE, 0xA9054FF4, 0xAA0203F3,
                0xAA0103F4, 0xAA0003F5, 0xA9027FFF, 0xF9001BFF,
                0xB40001E3, 0x910023E8, 0xAA0303E0, 0,
                0x394083E8, 0x36000068, 0xF9401BE0, 0,
                0x3CC083E0, 0xF9400FE8, 0x3D800BE0, 0x394083EA,
                0xF94017E9, 0xF9001BE8, 0x14000004, 0xAA1F03E9,
                0xAA1F03E8, 0x2A1F03EA, 0x910083EB, 0x53017D4C,
                0x7200015F, 0xB27F016A, 0x9A890189, 0x9A880148,
                0xA900A7E8, 0x910023E3, 0xAA1503E0, 0xAA1403E1,
                0xAA1303E2, 0, 0x394083E8, 0xAA0003F3,
                0x36000068, 0xF9401BE0, 0, 0xAA1303E0,
                0xA9454FF4, 0xA94457FE, 0x910183FF, 0xD65F03C0,
                0x14000001, 0x394083E8, 0xAA0003F3, 0x36000068,
                0xF9401BE0, 0, 0xAA1303E0, 0]) ||
            api[15].Target != api[42].Target || api[15].Target != api[53].Target) return null;
        A64Instruction[] construct = body(api[37].Target);
        // Name lookup -> allocation -> parameterless object initialization. A zero
        // view length skips the message overwrite and returns that same object.
        if (!Schedule(construct, [
                0xA9BE57FE, 0xA9014FF4, 0xAA0303F3, 0,
                0, 0xAA0003F4, 0, 0xF9400668,
                0xB40000E8, 0xAA1303E0, 0x91006295, 0,
                0xAA0003E1, 0xAA1503E0, 0, 0xAA1403E0,
                0xA9414FF4, 0xA8C257FE, 0xD65F03C0]) ||
            construct[3].Target != lookup || construct[4].Target != allocation[1].Target ||
            construct[6].Target != initialize) return null;
        return new Contract(corlib, factory);
    }

    internal static bool Matches(A64Instruction[] body, Contract contract, Func<ulong, string, bool> text) =>
        body.Length == 9 && Contiguous(body) && body[0].Word == 0xF81F0FFE &&
        Call(body[1]) && body[1].Target == contract.Corlib &&
        Literal(body[2], body[4], 1) is { } space && text(space, "System") &&
        Literal(body[3], body[5], 2) is { } name && text(name, "ArrayTypeMismatchException") &&
        body[6].Word == 0xAA1F03E3 && body[7].Word == 0xF84107FE &&
        Arm64CompleteHelperBodies.TailBranch(body[8]) && body[8].Target == contract.Factory;

    private static bool Schedule(A64Instruction[] body, uint[] words)
    {
        if (body.Length != words.Length || !Contiguous(body)) return false;
        for (int i = 0; i < body.Length; i++)
            if (words[i] == 0 ? !Call(body[i]) : body[i].Word != words[i]) return false;
        return true;
    }

    private static bool Call(A64Instruction instruction) =>
        instruction.Op == A64Op.Bl && (instruction.Word & 0xFC000000U) == 0x94000000U &&
        instruction.Target != instruction.Address;

    private static bool Contiguous(A64Instruction[] body) => body.Length != 0 &&
        (body[0].Address & 3) == 0 &&
        body.Select((instruction, i) => instruction.Address == body[0].Address + (ulong)i * 4).All(x => x);

    private static ulong? Literal(A64Instruction page, A64Instruction add, byte register) =>
        page.Op == A64Op.Adrp && page.Rd == register && add.Op == A64Op.AddImm &&
        add.Is64 && !add.SetFlags && add.Rd == register && add.Rn == register && add.Imm >= 0 &&
        page.Target <= ulong.MaxValue - (ulong)add.Imm ? page.Target + (ulong)add.Imm : null;
}
