using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class MethodPipeline
{
    private static string CompleteCopyBinding(MethodInst? instance) => instance == null ? "" :
        string.Join(",", instance.ClassArguments.Select(t => t.Key)) + "|" +
        string.Join(",", instance.MethodArguments.Select(t => t.Key));

    // The first generic extension is deliberately limited to closed static method instantiations on
    // nongeneric owners. No raw full-sharing body, wrapper ABI, generic declaring-type initializer or
    // contextual instance null check is inferred from the presence of a MethodInfo argument.
    private bool ClosedStaticCopy(MethodInst instance, bool initialized)
    {
        MethodDef method = instance.Method;
        if (instance.Address == 0 || instance.BodyInstantiation != null || !method.IsStatic || method.IsAbstract ||
            method.IsConstructor || method.Name == "Finalize" || (method.Flags & MethodDef.PInvokeImpl) != 0 ||
            (method.ImplFlags & 0x1027) != 0 || method.DeclaringType.GenericParameters.Length != 0 ||
            method.GenericParameters.Length == 0 || instance.ClassArguments.Length != 0 ||
            instance.MethodArguments.Length != method.GenericParameters.Length ||
            instance.MethodArguments.Any(t => !ClosedCopyType(t)) ||
            _program.Model.Sigs.Substitute(method.ReturnType, [], instance.MethodArguments).ContainsGenericParameter ||
            method.Parameters.Any(p => _program.Model.Sigs.Substitute(p.Type, [], instance.MethodArguments).ContainsGenericParameter))
            return false;
        var seen = new HashSet<TypeDef>();
        for (TypeDef? type = method.DeclaringType; type != null; type = type.BaseType?.Definition)
            if (!seen.Add(type) || seen.Count > 32 || type.GenericParameters.Length != 0 ||
                !initialized && type.Methods.Any(m => m.Name == ".cctor")) return false;
        MethodAbi abi = _program.Abi.For(method, [], instance.MethodArguments);
        return abi.Known && !abi.UsesFullGenericSharing && OrdinaryClosedCopyRegistration(instance.Address, instance);
    }

    private static bool ClosedCopyType(TypeSig type) => !type.ContainsGenericParameter &&
        !CallingConvention.IsFullySharedPlaceholder(type) && type.Definition?.IsByRefLike != true && (type switch
        {
            PrimitiveSig primitive => primitive.Element is not (Il2CppTypeEnum.Void or Il2CppTypeEnum.TypedByRef),
            TypeDefSig => true,
            GenericInstSig generic => generic.Arguments.All(ClosedCopyType),
            SzArraySig array => ClosedCopyType(array.ElementType),
            ArraySig array => ClosedCopyType(array.ElementType),
            _ => false,
        });

    private bool OrdinaryClosedCopyRegistration(ulong address, MethodInst requested)
    {
        if (address == 0 || !_program.Model.InstsByAddress.TryGetValue(address, out List<MethodInst>? registered))
            return false;
        bool exact = false;
        string key = CompleteCopyBinding(requested);
        foreach (MethodInst entry in registered)
        {
            MethodInst physical = entry.BodyInstantiation ?? entry;
            if (physical.ClassArguments.Concat(physical.MethodArguments).Any(t => !ClosedCopyType(t)) ||
                _program.Abi.For(physical) is not { Known: true, UsesFullGenericSharing: false }) return false;
            if (ReferenceEquals(entry.Method, requested.Method) && CompleteCopyBinding(entry) == key) exact = true;
        }
        return exact;
    }

    private bool SelectedClosedCopy(HirBuilder builder, Node node, ulong target, MethodInst instance, out ulong original)
    {
        original = 0;
        if (node.Aux is not CallInfo { Indirect: false, Intrinsic: null } call || call.Target != target ||
            !builder.ChosenCalls.TryGetValue(node, out var chosen) ||
            !ReferenceEquals(chosen.Method, instance.Method) || chosen.Shift != 0 ||
            !chosen.Abi.Known || chosen.Abi.UsesFullGenericSharing ||
            !builder.ChosenCallGenericArguments.TryGetValue(node, out var arguments) ||
            !arguments.Classes.Select(t => t.Key).SequenceEqual(instance.ClassArguments.Select(t => t.Key)) ||
            !arguments.Methods.Select(t => t.Key).SequenceEqual(instance.MethodArguments.Select(t => t.Key)) ||
            !OrdinaryClosedCopyRegistration(instance.Address, instance)) return false;
        original = instance.Address;
        return true;
    }
}
