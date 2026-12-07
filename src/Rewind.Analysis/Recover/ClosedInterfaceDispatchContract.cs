using Rewind.Analysis.Abi;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Exact closed interface declaration and owner arguments, never a concrete implementation.
/// Inherited interfaces are substituted in their own owner context. Variance, open variables,
/// default implementations and a finite inventory of compiled instantiations are not evidence.
/// </summary>
internal sealed class ClosedInterfaceDispatchContract
{
    private RetainedRuntimeInterfaceCast? _runtimeCastReceiver;
    private const uint Import = 0x1000, WindowsRuntime = 0x4000;
    private readonly Il2CppModel _model;
    private readonly TypeSig _declared;
    private readonly int _slot;
    private readonly string _signatureStamp;
    private readonly ExactArrayGetterInterfaceWitness? _arrayGetter;
    private readonly ExactFrameInterfaceReceiverWitness? _frameReceiver;
    private readonly ExactArrayElementInterfaceReceiverWitness? _arrayElementReceiver;
    private ClosedInterfaceProducerReturn.Witness? _producerReturn;
    private TryEntryInterfaceReceiverWitness? _tryEntryReceiver;
    private readonly List<Func<bool>> _forwardedByRefArguments = [];
    private readonly List<Func<bool>> _floatingArguments = [];
    private readonly List<Func<bool>> _incomingArguments = [];
    internal MethodDef Method { get; }
    internal TypeSig Owner { get; }
    internal TypeSig[] ClassArguments { get; }
    internal TypeSig ReturnType { get; }
    internal TypeSig[] ParameterTypes { get; }

    private ClosedInterfaceDispatchContract(Il2CppModel model, TypeSig searched, TypeSig declared,
        int slot, MethodDef method, TypeSig[] arguments, TypeSig result, TypeSig[] parameters,
        ExactArrayGetterInterfaceWitness? arrayGetter, ExactFrameInterfaceReceiverWitness? frameReceiver,
        ExactArrayElementInterfaceReceiverWitness? arrayElementReceiver)
    {
        _model = model; Owner = searched; _declared = declared; _slot = slot; _arrayGetter = arrayGetter;
        _frameReceiver = frameReceiver; _arrayElementReceiver = arrayElementReceiver;
        Method = method; ClassArguments = [.. arguments]; ReturnType = result; ParameterTypes = parameters;
        _signatureStamp = Stamp(searched) + "|" + Stamp(result) + "|" + string.Join(";", parameters.Select(Stamp)) +
            "|" + string.Join(";", method.Parameters.Select(p => $"{p.Position}/{p.Attrs}"));
    }

    internal static ClosedInterfaceDispatchContract? Select(Il2CppModel model,
        TypeSig searched, TypeSig declared, int slot) => SelectCore(model, searched, declared, slot, null, null, null);

    internal static ClosedInterfaceDispatchContract? SelectForArrayGetter(Il2CppModel model,
        TypeSig searched, ExactArrayGetterInterfaceWitness source, int slot) =>
        SelectCore(model, searched, source.Interface, slot, source, null, null);

    internal static ClosedInterfaceDispatchContract? SelectForFrameReceiver(Il2CppModel model,
        TypeSig searched, ExactFrameInterfaceReceiverWitness source, int slot) =>
        SelectCore(model, searched, source.Interface, slot, null, source, null);

    internal static ClosedInterfaceDispatchContract? SelectForArrayElementReceiver(Il2CppModel model,
        TypeSig searched, ExactArrayElementInterfaceReceiverWitness source, int slot) =>
        SelectCore(model, searched, source.Interface, slot, null, null, source);

    private static ClosedInterfaceDispatchContract? SelectCore(Il2CppModel model,
        TypeSig searched, TypeSig declared, int slot, ExactArrayGetterInterfaceWitness? arrayGetter,
        ExactFrameInterfaceReceiverWitness? frameReceiver, ExactArrayElementInterfaceReceiverWitness? arrayElementReceiver)
    {
        if (arrayElementReceiver != null && (arrayGetter != null || frameReceiver != null ||
            !ReferenceEquals(arrayElementReceiver.Interface, declared) || !arrayElementReceiver.Unchanged())) return null;
        if (frameReceiver != null && (arrayGetter != null || !ReferenceEquals(frameReceiver.Interface, declared) ||
            !frameReceiver.Unchanged())) return null;
        if (arrayGetter != null && (!ReferenceEquals(arrayGetter.Interface, declared) ||
            !arrayGetter.Unchanged() || !arrayGetter.Supports(searched))) return null;
        if (slot is < 0 or >= ushort.MaxValue || !InterfaceTree(model, searched, searched) ||
            !InterfaceTree(model, declared, searched) ||
            !OwnerArguments(model, searched.Definition!, searched, out TypeSig[] arguments)) return null;
        TypeDef owner = searched.Definition!;
        MethodDef[] candidates = owner.Methods.Where(m => m.HasSlot && m.Slot == slot).ToArray();
        if (candidates.Length != 1) return null;
        MethodDef method = candidates[0];
        if (!ReferenceEquals(method.DeclaringType, owner) ||
            method.Index < 0 || method.Index >= model.Methods.Length ||
            !ReferenceEquals(model.Methods[method.Index], method) ||
            method.IsStatic || !method.IsVirtual || !method.IsAbstract || method.IsConstructor ||
            method.IsGenericDefinition || method.GenericParameters.Length != 0 ||
            (method.Flags & 7) != 6 || method.AdjustorThunk != 0 ||
            !InflateMember(model, owner, searched, method.ReturnType, true, out TypeSig result)) return null;
        var parameters = new TypeSig[method.Parameters.Length];
        for (int i = 0; i < parameters.Length; i++)
            if (method.Parameters[i].Position != i ||
                !InflateParameter(model, owner, searched, method.Parameters[i], out parameters[i])) return null;
        return new(model, searched, declared, slot, method, arguments, result, parameters,
            arrayGetter, frameReceiver, arrayElementReceiver);
    }

    internal static bool InflateParameter(Il2CppModel model, TypeDef owner, TypeSig searched,
        ParamDef parameter, out TypeSig result)
    {
        // Selecting a closed signature does not prove that an arbitrary native pointer
        // is a managed byref. Invocation separately proves either the original incoming
        // byref argument or the existing private out-reference slot.
        if (parameter.Type is ByRefSig { ElementType: { } element } reference)
        {
            result = null!;
            if (parameter.Attrs is not (0 or ParamDef.In or ParamDef.Out) ||
                reference.Key != "&" + element.Key || !ReferenceEquals(reference, model.Sigs.ByRef(element)) ||
                !InflateMember(model, owner, searched, element, false, out TypeSig held) ||
                !IsClosedByRefElement(model, held)) return false;
            result = model.Sigs.ByRef(held);
            return true;
        }
        return InflateMember(model, owner, searched, parameter.Type, false, out result);
    }

    internal static bool IsClosedByRefElement(Il2CppModel model, TypeSig type)
    {
        if (!Closed(model, type, false)) return false;
        bool Canonical(TypeSig value) => value switch
        {
            PrimitiveSig p => ReferenceEquals(p, model.Sigs.Primitive(p.Element)),
            TypeDefSig d => ReferenceEquals(d.Definition.Sig, d) &&
                (d.Definition.Flags & (Import | WindowsRuntime)) == 0 &&
                (!d.Definition.IsEnum || d.Definition.IsValueType && d.Definition.EnumUnderlyingType is PrimitiveSig
                    { Element: Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                        Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 }),
            GenericInstSig g => (g.Definition.Flags & (Import | WindowsRuntime)) == 0 &&
                ReferenceEquals(g.Definition.Sig, model.Sigs.TypeDef(g.Definition)) &&
                ReferenceEquals(g, model.Sigs.GenericInst(g.Definition, g.Arguments)) &&
                g.Arguments.All(Canonical),
            SzArraySig array => ReferenceEquals(array, model.Sigs.SzArray(array.ElementType)) &&
                Canonical(array.ElementType),
            ArraySig array => ReferenceEquals(array, model.Sigs.Array(array.ElementType, array.Rank)) &&
                Canonical(array.ElementType),
            _ => false
        };
        return Canonical(type);
    }

    internal static bool IsLocalOutReferenceElement(Il2CppModel model, TypeSig type)
    {
        if (!Closed(model, type, false)) return false;
        if (type is PrimitiveSig { Element: Il2CppTypeEnum.String }) return true;
        // No pointer, primitive Object, array, interface, aggregate, open/constructed
        // generic pointee or imported/WinRT class is authorized by this extension.
        return type is TypeDefSig { Definition: { IsValueType: false, IsEnum: false,
                IsInterface: false, IsGenericDefinition: false } definition } &&
            ReferenceEquals(definition.Sig, type) && (definition.Flags & (Import | WindowsRuntime)) == 0;
    }

    internal bool Unchanged()
    {
        if (_producerReturn is { } producer && !producer.Current) return false;
        if (_tryEntryReceiver is { } tryEntry && !tryEntry.Current) return false;
        if (_runtimeCastReceiver is { } runtimeCast && !runtimeCast.Current) return false;
        if (_forwardedByRefArguments.Any(current => !current()) ||
            _floatingArguments.Any(current => !current()) ||
            _incomingArguments.Any(current => !current())) return false;
        // Revalidate canonical argument graphs as well as keys. GenericInstSig.Arguments is
        // mutable: a stale interned key alone cannot authorize later snapshot trimming.
        ClosedInterfaceDispatchContract? current = SelectCore(_model, Owner, _declared, _slot, _arrayGetter, _frameReceiver, _arrayElementReceiver);
        return current != null && ReferenceEquals(current.Method, Method) &&
            current._signatureStamp == _signatureStamp &&
            current.ClassArguments.SequenceEqual(ClassArguments) &&
            ReferenceEquals(current.ReturnType, ReturnType) &&
            current.ParameterTypes.SequenceEqual(ParameterTypes);
    }

    internal bool BindFloatingArgument(Func<bool> current)
    {
        if (!current()) return false;
        _floatingArguments.Add(current);
        return true;
    }

    internal bool BindIncomingArgument(Func<bool> current)
    {
        if (!current()) return false;
        _incomingArguments.Add(current);
        return true;
    }

    internal bool BindForwardedByRefArgument(Func<bool> current)
    {
        if (!current()) return false;
        _forwardedByRefArguments.Add(current);
        return true;
    }

    internal bool BindProducerReturn(ClosedInterfaceProducerReturn.Witness witness)
    {
        if (_producerReturn != null || !witness.Current) return false;
        _producerReturn = witness;
        return true;
    }

    internal bool BindTryEntryReceiver(TryEntryInterfaceReceiverWitness witness)
    {
        if (_tryEntryReceiver != null || !witness.Current) return false;
        _tryEntryReceiver = witness;
        return true;
    }

    internal bool BindRuntimeCastReceiver(RetainedRuntimeInterfaceCast witness)
    {
        if (_runtimeCastReceiver != null || !witness.Current) return false;
        _runtimeCastReceiver = witness;
        return true;
    }

    internal bool MatchesAbi(MethodDef method, MethodAbi abi) =>
        ReferenceEquals(method, Method) && Unchanged() &&
        ReferenceEquals(abi.ReturnType, ReturnType) &&
        abi.This is { Type: { } receiver } && ReferenceEquals(receiver, Owner) &&
        abi.Params.Count(p => p.Role == ParamRole.Argument) == ParameterTypes.Length &&
        abi.Params.Where(p => p.Role == ParamRole.Argument).OrderBy(p => p.ArgumentIndex)
            .Select((p, i) => p.ArgumentIndex == i && ReferenceEquals(p.Type, ParameterTypes[i])).All(x => x);

    internal static bool IsClosedInterface(Il2CppModel model, TypeSig type) =>
        Closed(model, type, false) && type.Definition is { IsInterface: true, IsValueType: false };

    private static bool InterfaceTree(Il2CppModel model, TypeSig root, TypeSig required)
    {
        var active = new HashSet<TypeDef>();
        var complete = new HashSet<string>(StringComparer.Ordinal);
        bool found = false;
        bool Visit(TypeSig signature, int depth)
        {
            if (depth >= 64 || complete.Count >= 128 || !IsClosedInterface(model, signature)) return false;
            TypeDef type = signature.Definition!;
            if (type.BaseType != null || (type.Flags & (Import | WindowsRuntime)) != 0) return false;
            if (ReferenceEquals(type, required.Definition))
            {
                // BuildCall's ordinary receiver inference must not choose another instantiation
                // of this same definition from an earlier parent in a multiply inherited tree.
                if (!Same(signature, required)) return false;
                found = true;
            }
            if (complete.Contains(signature.Key)) return true;
            if (!active.Add(type)) return false;
            foreach (TypeSig parent in type.Interfaces)
                if (!InflateMember(model, type, signature, parent, false, out TypeSig inflated) ||
                    !Visit(inflated, depth + 1)) return false;
            active.Remove(type); complete.Add(signature.Key);
            return true;
        }
        return Visit(root, 0) && found;
    }

    internal static bool InflateMember(Il2CppModel model, TypeDef definition, TypeSig? owner,
        TypeSig member, bool allowVoid, out TypeSig result)
    {
        result = null!;
        owner ??= definition.Sig;
        if (!OwnerArguments(model, definition, owner, out TypeSig[] arguments)) return false;
        var active = new HashSet<TypeSig>();
        int visited = 0;
        TypeSig? Visit(TypeSig raw, int depth, bool mayVoid)
        {
            if (depth >= 32 || ++visited > 512 || !active.Add(raw)) return null;
            try
            {
                if (raw is GenericParamSig variable)
                {
                    GenericParam p = variable.Parameter;
                    return !p.IsMethodParameter && p.OwnerMethod == null &&
                        ReferenceEquals(p.OwnerType, definition) &&
                        p.Position >= 0 && p.Position < definition.GenericParameters.Length &&
                        ReferenceEquals(definition.GenericParameters[p.Position], p) &&
                        p.Position < arguments.Length && raw.Key == "V" + p.Index
                        ? arguments[p.Position] : null;
                }
                if (raw is GenericInstSig generic)
                {
                    if (!BoundDefinition(model, generic.Definition) || !OwnedParameters(generic.Definition) ||
                        generic.Arguments.Length != generic.Definition.GenericParameters.Length ||
                        generic.Arguments.Length == 0 ||
                        raw.Key != "G" + generic.Definition.Index + "<" + string.Join(",", generic.Arguments.Select(a => a.Key)) + ">")
                        return null;
                    var values = new TypeSig[generic.Arguments.Length];
                    for (int i = 0; i < values.Length; i++)
                    {
                        TypeSig? value = Visit(generic.Arguments[i], depth + 1, false);
                        if (value == null) return null;
                        values[i] = value;
                    }
                    return model.Sigs.GenericInst(generic.Definition, values);
                }
                if (raw is SzArraySig array && raw.Key == "S[" + array.ElementType.Key + "]")
                    return Visit(array.ElementType, depth + 1, false) is { } element ? model.Sigs.SzArray(element) : null;
                if (raw is ArraySig ranked && ranked.Rank > 0 && raw.Key == "A" + ranked.Rank + "[" + ranked.ElementType.Key + "]")
                    return Visit(ranked.ElementType, depth + 1, false) is { } rankedElement ? model.Sigs.Array(rankedElement, ranked.Rank) : null;
                return Closed(model, raw, mayVoid) ? raw : null;
            }
            finally { active.Remove(raw); }
        }
        TypeSig? inflated = Visit(member, 0, allowVoid);
        if (inflated == null || !Closed(model, inflated, allowVoid)) return false;
        result = inflated;
        return true;
    }

    private static bool OwnerArguments(Il2CppModel model, TypeDef definition, TypeSig owner, out TypeSig[] arguments)
    {
        arguments = [];
        if (!ReferenceEquals(owner.Definition, definition) || !Closed(model, owner, false)) return false;
        arguments = owner is GenericInstSig generic ? generic.Arguments : [];
        return arguments.Length == definition.GenericParameters.Length;
    }

    private static bool BoundDefinition(Il2CppModel model, TypeDef type) =>
        type.Index >= 0 && type.Index < model.Types.Length &&
        ReferenceEquals(model.Types[type.Index], type) && !type.IsByRefLike;

    private static bool OwnedParameters(TypeDef type) =>
        type.GenericParameters.Select((p, i) => p.Position == i && !p.IsMethodParameter &&
            p.OwnerMethod == null && ReferenceEquals(p.OwnerType, type)).All(x => x) &&
        type.GenericParameters.Distinct().Count() == type.GenericParameters.Length &&
        type.GenericParameters.Select(p => p.Index).Distinct().Count() == type.GenericParameters.Length;

    private static bool Closed(Il2CppModel model, TypeSig root, bool allowVoid)
    {
        var active = new HashSet<TypeSig>();
        int visited = 0;
        bool Visit(TypeSig type, int depth, bool mayVoid)
        {
            if (depth >= 32 || ++visited > 512 || !active.Add(type)) return false;
            try
            {
                return type switch
                {
                    PrimitiveSig p => p.Key == "P" + (int)p.Element && (mayVoid && p.IsVoid ||
                        p.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or
                            Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or
                            Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or Il2CppTypeEnum.I or Il2CppTypeEnum.U or
                            Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or Il2CppTypeEnum.Object or Il2CppTypeEnum.String),
                    TypeDefSig d => BoundDefinition(model, d.Definition) && !d.Definition.IsGenericDefinition &&
                        d.Key == "D" + d.Definition.Index,
                    GenericInstSig g => BoundDefinition(model, g.Definition) && OwnedParameters(g.Definition) &&
                        g.Arguments.Length > 0 && g.Arguments.Length == g.Definition.GenericParameters.Length &&
                        g.Arguments.All(a => Visit(a, depth + 1, false)) &&
                        g.Key == "G" + g.Definition.Index + "<" + string.Join(",", g.Arguments.Select(a => a.Key)) + ">",
                    SzArraySig a => Visit(a.ElementType, depth + 1, false) && a.Key == "S[" + a.ElementType.Key + "]",
                    ArraySig a => a.Rank > 0 && Visit(a.ElementType, depth + 1, false) &&
                        a.Key == "A" + a.Rank + "[" + a.ElementType.Key + "]",
                    _ => false
                };
            }
            finally { active.Remove(type); }
        }
        return Visit(root, 0, allowVoid);
    }

    private static bool Same(TypeSig a, TypeSig b) => a.Key.Length != 0 && a.Key == b.Key;

    // These are the definition properties relevant to a scalar/reference ABI. Aggregate
    // return snapshot pruning remains disabled by IntegerInterfaceAbi's existing gate.
    private static string Stamp(TypeSig type)
    {
        string definition = type.Definition is { } d
            ? $"{d.Index}/{d.Flags}/{d.IsValueType}/{d.IsEnum}/{d.IsByRefLike}/{d.EnumUnderlyingType?.Key}/" +
                string.Join(",", d.GenericParameters.Select(p => $"{p.Index}:{p.Position}:{p.Flags}"))
            : "";
        string children = type is GenericInstSig g ? string.Join(";", g.Arguments.Select(Stamp))
            : type.ElementType is { } e ? Stamp(e) : "";
        return type.Key + "{" + definition + "}[" + children + "]";
    }
}
