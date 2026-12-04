using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The value of one original, already selected managed call. This proves only a
/// closed return type, never a nonnull result, a concrete implementation, a Phi
/// value, or permission to move the producer across an exception boundary.
/// </summary>
internal static class ClosedInterfaceProducerReturn
{
    internal sealed class Witness(HCall call, MethodAbi abi, TypeSig type, Func<bool> current)
    {
        internal bool Current => current();
        internal bool Same(HCall value, MethodAbi convention, TypeSig result) =>
            ReferenceEquals(call, value) && ReferenceEquals(abi, convention) && ReferenceEquals(type, result);
    }

    internal static Witness? Capture(Function function, Node receiver, Il2CppModel model,
        HCall call, MethodAbi abi, TypeSig type)
    {
        if (!DeclaredInterfaceDispatchProof.ImmutableSource(function, receiver) ||
            !UniqueProjection(function, receiver) || !Matches(model, call, abi, type)) return null;
        var checks = new List<Func<bool>>();
        void Keep<T>(Func<T> read)
        {
            T value = read();
            checks.Add(() => EqualityComparer<T>.Default.Equals(read(), value));
        }
        void Array<T>(Func<T[]> read)
        {
            T[] values = [.. read()];
            checks.Add(() => read().SequenceEqual(values));
        }
        var types = new HashSet<TypeSig>();
        var definitions = new HashSet<TypeDef>();
        var parameters = new HashSet<GenericParam>();
        void Parameter(GenericParam p)
        {
            if (!parameters.Add(p)) return;
            Keep(() => p.Index); Keep(() => p.Position); Keep(() => p.Flags);
            Keep(() => p.IsMethodParameter); Keep(() => p.OwnerType); Keep(() => p.OwnerMethod);
            Array(() => p.Constraints);
            foreach (TypeSig constraint in p.Constraints) Type(constraint);
        }
        void Definition(TypeDef d)
        {
            if (!definitions.Add(d)) return;
            Keep(() => d.Index); Keep(() => d.Sig); Keep(() => d.Flags);
            Keep(() => d.IsValueType); Keep(() => d.IsEnum); Keep(() => d.IsByRefLike);
            Keep(() => d.EnumUnderlyingType); Keep(() => d.Sizes); Array(() => d.GenericParameters);
            foreach (GenericParam p in d.GenericParameters) Parameter(p);
        }
        void Type(TypeSig t)
        {
            if (!types.Add(t)) return;
            Keep(() => t.Key); Keep(() => t.Definition);
            if (t.Definition is { } d) Definition(d);
            if (t is GenericInstSig g)
            {
                Array(() => g.Arguments);
                foreach (TypeSig argument in g.Arguments) Type(argument);
            }
            if (t is GenericParamSig variable) Parameter(variable.Parameter);
            if (t.ElementType is { } element) { Keep(() => t.ElementType); Type(element); }
        }

        MethodDef method = call.Method;
        Keep(() => call.Method); Keep(() => call.DeclaringType); Keep(() => call.Type);
        Keep(() => call.Virtual); Keep(() => call.Constrained);
        Keep(() => call.ReceiverIndependentTarget); Array(() => call.MethodArguments);
        // HIR cleanup may inline an already proved argument expression. The
        // return contract depends on its original declaration/ABI, not on the
        // identity of that expression object. Native epoch/producer gates still
        // own argument evaluation and side-effect preservation.
        Keep(() => call.Arguments.Length);
        MethodDef[] alternatives = [.. call.Alternatives];
        checks.Add(() => call.Alternatives.SequenceEqual(alternatives));
        Keep(() => method.DeclaringType); Keep(() => method.Flags); Keep(() => method.ImplFlags);
        Keep(() => method.Index); Keep(() => method.Slot); Keep(() => method.AdjustorThunk);
        Keep(() => method.Address); Keep(() => method.Token);
        Keep(() => method.ReturnType); Array(() => method.Parameters); Array(() => method.GenericParameters);
        Definition(method.DeclaringType); Type(method.ReturnType); Type(type);
        if (call.DeclaringType is { } owner) Type(owner);
        foreach (GenericParam p in method.GenericParameters) Parameter(p);
        foreach (TypeSig argument in call.MethodArguments) Type(argument);
        foreach (ParamDef p in method.Parameters)
        {
            Keep(() => p.Position); Keep(() => p.Attrs); Keep(() => p.Type); Type(p.Type);
        }
        Keep(() => abi.Known); Keep(() => abi.Return); Keep(() => abi.ReturnType); Keep(() => abi.ReturnSize);
        Keep(() => abi.ReturnCount); Keep(() => abi.ReturnIsDouble); Keep(() => abi.UsesFullySharedRuntime);
        Keep(() => abi.UsesFullySharedReturnBuffer);
        AbiParam[] abiParameters = [.. abi.Params];
        checks.Add(() => abi.Params.SequenceEqual(abiParameters));
        foreach (AbiParam p in abi.Params) if (p.Type is { } parameter) Type(parameter);
        return new(call, abi, type, () => checks.All(c => c()) &&
            DeclaredInterfaceDispatchProof.ImmutableSource(function, receiver) &&
            UniqueProjection(function, receiver) && Matches(model, call, abi, type));
    }

    internal static bool UniqueProjection(Function function, Node receiver)
    {
        if (receiver is not { Dead: false, Op: Op.Proj, Type: VT.I64,
                Imm: CallResult.IntReturn, In.Length: 1, Block: { } block } ||
            receiver.In[0] is not { Dead: false, Op: Op.Call, Block: { } source } call ||
            !ReferenceEquals(block, source) ||
            function.Blocks.Count(b => ReferenceEquals(b, block)) != 1 ||
            block.Nodes.IndexOf(call) < 0 || block.Nodes.IndexOf(receiver) <= block.Nodes.IndexOf(call) ||
            function.Params.Values.Concat(function.StackParams.Values).Any(n =>
                ReferenceEquals(n, receiver) || ReferenceEquals(n, call))) return false;
        Node[] nodes = function.Blocks.SelectMany(b => b.Nodes).ToArray();
        if (nodes.Count(n => ReferenceEquals(n, receiver)) != 1 ||
            nodes.Count(n => ReferenceEquals(n, call)) != 1 ||
            function.Blocks.SelectMany(b => b.Phis).Any(n =>
                ReferenceEquals(n, receiver) || ReferenceEquals(n, call))) return false;
        // HIR separately keeps the existing ImmutableSource rule, including its
        // rejection of later Phi readers, and requires the sole original HCall
        // assignment to a fresh local which is not any Phi destination or address.
        return nodes.Count(n => !n.Dead && n.Op == Op.Proj && n.Imm == CallResult.IntReturn &&
            n.In.Length == 1 && ReferenceEquals(n.In[0], call)) == 1;
    }

    internal static bool Matches(Il2CppModel model, HCall call, MethodAbi abi, TypeSig expected)
    {
        MethodDef method = call.Method;
        TypeDef definition = method.DeclaringType;
        TypeSig owner = call.DeclaringType ?? definition.Sig;
        TypeSig[] classes = owner is GenericInstSig generic ? generic.Arguments : [];
        TypeSig[] methods = call.MethodArguments;
        if (method.Index < 0 || method.Index >= model.Methods.Length ||
            !ReferenceEquals(model.Methods[method.Index], method) ||
            definition.Index < 0 || definition.Index >= model.Types.Length ||
            !ReferenceEquals(model.Types[definition.Index], definition) ||
            definition.Methods.Count(m => ReferenceEquals(m, method)) != 1 || method.IsConstructor ||
            call.Constrained != null || call.Alternatives.Count != 0 || call.ReceiverIndependentTarget != null ||
            call.Arguments.Length != method.Parameters.Length ||
            classes.Length != definition.GenericParameters.Length || methods.Length != method.GenericParameters.Length ||
            !OwnedMethodParameters(method) ||
            !ClosedInterfaceDispatchContract.InflateMember(model, definition, owner, expected, false, out TypeSig exact) ||
            !ReferenceEquals(exact, expected) || !ClosedInterfaceDispatchContract.IsClosedInterface(model, expected) ||
            call.Type == null || !ReferenceEquals(call.Type, expected) ||
            methods.Any(t => !ClosedInterfaceDispatchContract.InflateMember(model, definition, owner,
                t, false, out TypeSig held) || !ReferenceEquals(held, t)) ||
            !abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            abi.Return != ReturnKind.Integer || abi.ReturnSize != 8 || abi.ReturnCount != 1 ||
            !ReferenceEquals(abi.ReturnType, expected)) return false;

        var active = new HashSet<TypeSig>();
        int visited = 0;
        bool Signature(TypeSig raw, int depth)
        {
            if (depth >= 32 || ++visited > 512 || !active.Add(raw)) return false;
            try
            {
                if (raw is GenericParamSig variable)
                {
                    GenericParam p = variable.Parameter;
                    if (raw.Key != "V" + p.Index || p.Position < 0) return false;
                    if (p.IsMethodParameter)
                        return p.OwnerType == null && ReferenceEquals(p.OwnerMethod, method) &&
                            p.Position < method.GenericParameters.Length &&
                            ReferenceEquals(method.GenericParameters[p.Position], p);
                    return p.OwnerMethod == null && ReferenceEquals(p.OwnerType, definition) &&
                        p.Position < definition.GenericParameters.Length &&
                        ReferenceEquals(definition.GenericParameters[p.Position], p);
                }
                if (raw is GenericInstSig instance)
                    return instance.Definition.Index >= 0 && instance.Definition.Index < model.Types.Length &&
                        ReferenceEquals(model.Types[instance.Definition.Index], instance.Definition) &&
                        instance.Arguments.Length > 0 &&
                        instance.Arguments.Length == instance.Definition.GenericParameters.Length &&
                        raw.Key == "G" + instance.Definition.Index + "<" +
                            string.Join(",", instance.Arguments.Select(t => t.Key)) + ">" &&
                        instance.Arguments.All(t => Signature(t, depth + 1));
                if (raw is SzArraySig array)
                    return raw.Key == "S[" + array.ElementType.Key + "]" && Signature(array.ElementType, depth + 1);
                if (raw is ArraySig ranked)
                    return ranked.Rank > 0 && raw.Key == "A" + ranked.Rank + "[" + ranked.ElementType.Key + "]" &&
                        Signature(ranked.ElementType, depth + 1);
                return ClosedInterfaceDispatchContract.InflateMember(model, definition, owner, raw, false, out _);
            }
            finally { active.Remove(raw); }
        }
        bool Inflate(TypeSig raw, out TypeSig value)
        {
            value = null!;
            if (!Signature(raw, 0)) return false;
            TypeSig substituted = model.Sigs.Substitute(raw, classes, methods);
            return ClosedInterfaceDispatchContract.InflateMember(model, definition, owner, substituted,
                false, out value) && ReferenceEquals(value, substituted);
        }
        if (!Inflate(method.ReturnType, out TypeSig returned) || !ReferenceEquals(returned, expected)) return false;
        AbiParam[] parameters = abi.Params.Where(p => p.Role == ParamRole.Argument)
            .OrderBy(p => p.ArgumentIndex).ToArray();
        if (parameters.Length != method.Parameters.Length) return false;
        for (int i = 0; i < parameters.Length; i++)
            if (method.Parameters[i].Position != i || parameters[i].ArgumentIndex != i ||
                !Inflate(method.Parameters[i].Type, out TypeSig parameter) ||
                !ReferenceEquals(parameters[i].Type, parameter)) return false;
        return method.IsStatic ? call.This == null && abi.This == null :
            call.This != null && abi.This is { Pass: PassKind.Integer, Count: 1, Size: 8, Type: { } self } &&
            ReferenceEquals(self, owner);
    }

    private static bool OwnedMethodParameters(MethodDef method) =>
        method.GenericParameters.Select((p, i) => p.Index >= 0 && p.Position == i && p.IsMethodParameter &&
            p.OwnerType == null && ReferenceEquals(p.OwnerMethod, method)).All(v => v) &&
        method.GenericParameters.Distinct().Count() == method.GenericParameters.Length &&
        method.GenericParameters.Select(p => p.Index).Distinct().Count() == method.GenericParameters.Length;
}
