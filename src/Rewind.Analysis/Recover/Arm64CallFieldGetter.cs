using Rewind.Analysis.Abi;
using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

// The private producer may initialize state, allocate, throw, or call other
// methods. Keep that exact call once, inside its original public getter.
internal static class Arm64CallFieldGetter
{
    internal static bool Matches(uint[] words, ulong start, ulong producer, int offset, int width,
        Func<ulong, bool> nullThrow)
    {
        if (words.Length != 7 || width is not (4 or 8) || offset < 0 ||
            offset % width != 0 || offset / width > 4095) return false;
        uint load = (width == 8 ? 0xF9400000u : 0xB9400000u) | ((uint)(offset / width) << 10);
        return words[0] == 0xF81F0FFE && // preserve lr, 16-byte aligned frame
            A64Decoder.Decode(words[1], start + 4) is { Op: A64Op.Bl, Target: var target } && target == producer &&
            words[2] == 0xB4000080 && // cbz x0, original null-throw edge
            words[3] == load && words[4] == 0xF84107FE && words[5] == 0xD65F03C0 &&
            A64Decoder.Decode(words[6], start + 24) is { Op: A64Op.Bl, Target: var fail } && nullThrow(fail);
    }

    internal static bool AbiContract(MethodAbi abi, TypeSig owner, TypeSig ret, int width, RegisterModel regs)
    {
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || abi.Return != ReturnKind.Integer ||
            !ReferenceEquals(abi.ReturnType, ret) || abi.ReturnSize != width || abi.Params.Count != 2) return false;
        bool At(AbiParam p, ParamRole role, int register, TypeSig? type) =>
            p.Role == role && p.ArgumentIndex == -1 && p.Pass == PassKind.Integer &&
            p.Size == 8 && p.Count == 1 && !p.IsDouble && !regs.IsStackPosition(p.Position) &&
            regs.IntRegisterOf(p.Position) == register && ReferenceEquals(p.Type, type);
        return At(abi.Params[0], ParamRole.This, 0, owner) && At(abi.Params[1], ParamRole.MethodInfo, 1, null);
    }

    private static int ReadWidth(TypeSig type)
    {
        if ((type.Definition?.EnumUnderlyingType ?? type) is PrimitiveSig { Element: Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 }) return 4;
        return type is TypeDefSig { Definition: { IsValueType: false, IsGenericDefinition: false } } ? 8 : 0;
    }

    internal static HCall? TryFold(HField outer, MethodDef current, ProgramAnalysis program)
    {
        if (Environment.GetEnvironmentVariable("REWIND_NO_CALL_FIELD_GETTER") != null ||
            program.Model.Image.Arch != CpuArch.Arm64 || program.Model.Image.Format != ImageFormat.Elf ||
            program.Model.Image.PointerSize != 8 || outer.Field.IsStatic ||
            outer.Object is not HCall { This: { } receiver, Arguments.Length: 0, MethodArguments.Length: 0,
                Virtual: false, Constrained: null } call || call.Alternatives.Count != 0 ||
            call.Method.IsStatic || call.Method.IsVirtual || call.Method.IsAbstract || call.Method.IsGenericDefinition ||
            call.Method.Parameters.Length != 0 ||
            call.Method.DeclaringType is not { IsValueType: false, IsGenericDefinition: false } owner ||
            InlineFolding.IsAccessible(call.Method, current) || call.Method.Address == 0 ||
            call.Method.ReturnType is not TypeDefSig { Definition: { IsValueType: false, IsGenericDefinition: false } } inner ||
            !ReferenceEquals(outer.Field.DeclaringType, inner.Definition) ||
            (call.Type != null && !ReferenceEquals(call.Type, inner)) ||
            (call.DeclaringType != null && !ReferenceEquals(call.DeclaringType, owner.Sig)) ||
            !ReferenceEquals(receiver.Type ?? (receiver as HLocal)?.Variable.Type, owner.Sig) ||
            (outer.Type != null && !ReferenceEquals(outer.Type, outer.Field.Type)) ||
            // A new callee needs its own address-discard certificate. Do not
            // transfer the old exact native witness through this target rewrite.
            call.UnusedAddressReceiver != null ||
            (call.ReceiverIndependentTarget != null && !ReferenceEquals(call.ReceiverIndependentTarget, call.Method)))
            return null;
        int width = ReadWidth(outer.Field.Type);
        if (width == 0 || inner.Definition.Fields.Count(f => !f.IsStatic && f.Offset == outer.Field.Offset &&
                ReferenceEquals(f.Type, outer.Field.Type)) != 1 ||
            !AbiContract(program.Abi.For(call.Method, [], []), owner.Sig, inner, 8, program.Abi.Regs))
            return null;
        var image = program.Model.Image;
        bool Match(MethodDef method)
        {
            if (method == current || method.IsStatic || method.IsVirtual || method.IsAbstract || method.IsGenericDefinition ||
                method.Parameters.Length != 0 || (method.Flags & MethodDef.AccessMask) != 6 ||
                !InlineFolding.IsAccessible(method, current) || !ReferenceEquals(method.ReturnType, outer.Field.Type) ||
                !AbiContract(program.Abi.For(method, [], []), owner.Sig, outer.Field.Type, width, program.Abi.Regs) ||
                program.RangeOf(method.Address) is not { } range || range.Start != method.Address || range.End - range.Start != 28)
                return false;
            return Matches(Enumerable.Range(0, 7).Select(i => image.U32(range.Start + (ulong)i * 4)).ToArray(),
                range.Start, call.Method.Address, outer.Field.Offset, width,
                address => program.Helpers.At(address) is { Kind: HelperKind.ThrowNullReference, NoReturn: true });
        }
        MethodDef[] matches = owner.Properties.Select(p => p.Getter).OfType<MethodDef>().Where(Match).Distinct().ToArray();
        if (matches.Length != 1) return null;
        MethodDef getter = matches[0];
        return new HCall { Method = getter, This = receiver, Arguments = [], Type = outer.Field.Type,
            // The complete wrapper only forwards this to the same proven
            // receiver-independent target; do not introduce a null-receiver check.
            ReceiverIndependentTarget = ReferenceEquals(call.ReceiverIndependentTarget, call.Method) ? getter : null };
    }
}
