using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>Freeze raw mutable signature members; interned TypeSig.Key is not a freshness proof.</summary>
internal sealed class BooleanInvokerSignatureEpoch
{
    private readonly Func<bool>[] _checks;
    private BooleanInvokerSignatureEpoch(Func<bool>[] checks) => _checks = checks;
    internal bool Unchanged() => _checks.All(check => check());

    internal static BooleanInvokerSignatureEpoch? Capture(Il2CppModel model, IEnumerable<TypeSig> roots)
    {
        var checks = new List<Func<bool>>();
        var types = new HashSet<TypeSig>(ReferenceEqualityComparer.Instance);
        var definitions = new HashSet<TypeDef>(ReferenceEqualityComparer.Instance);
        var parameters = new HashSet<GenericParam>(ReferenceEqualityComparer.Instance);
        int budget = 512;
        bool Visit(TypeSig type, int depth)
        {
            if (depth > 24 || --budget < 0) return false;
            if (!types.Add(type)) return true;
            switch (type)
            {
                case PrimitiveSig primitive:
                {
                    var element = primitive.Element; TypeDef? definition = primitive.Definition;
                    checks.Add(() => primitive.Element == element && ReferenceEquals(primitive.Definition, definition) &&
                        ReferenceEquals(model.Sigs.Primitive(element), primitive));
                    return definition == null || Definition(definition, depth + 1);
                }
                case TypeDefSig named:
                {
                    TypeDef definition = named.Definition;
                    checks.Add(() => ReferenceEquals(named.Definition, definition) && ReferenceEquals(definition.Sig, named));
                    return Definition(definition, depth + 1);
                }
                case GenericInstSig generic:
                {
                    TypeDef definition = generic.Definition; TypeSig[] arguments = generic.Arguments; TypeSig[] values = [.. arguments];
                    if (arguments.Length != definition.GenericParameters.Length) return false;
                    checks.Add(() => ReferenceEquals(generic.Definition, definition) && ReferenceEquals(generic.Arguments, arguments) &&
                        Same(arguments, values));
                    // A mutable argument array may already have been changed
                    // before capture while its interned Key still names old types.
                    // Validate children first, then the canonical composite object.
                    return Definition(definition, depth + 1) && arguments.All(argument => Visit(argument, depth + 1)) &&
                        ReferenceEquals(model.Sigs.GenericInst(definition, arguments), generic);
                }
                case GenericParamSig variable:
                {
                    GenericParam parameter = variable.Parameter;
                    checks.Add(() => ReferenceEquals(variable.Parameter, parameter));
                    return Parameter(parameter, depth + 1) && ReferenceEquals(model.Sigs.GenericParam(parameter), variable);
                }
                case SzArraySig array:
                {
                    TypeSig element = array.ElementType;
                    checks.Add(() => ReferenceEquals(array.ElementType, element));
                    return Visit(element, depth + 1);
                }
                case ArraySig array:
                {
                    TypeSig element = array.ElementType; int rank = array.Rank;
                    checks.Add(() => ReferenceEquals(array.ElementType, element) && array.Rank == rank);
                    return rank > 0 && Visit(element, depth + 1);
                }
                default: return false;
            }
        }
        bool Definition(TypeDef definition, int depth)
        {
            if (depth > 24 || --budget < 0) return false;
            if (!definitions.Add(definition)) return true;
            int index = definition.Index;
            if (index < 0 || index >= model.Types.Length || !ReferenceEquals(model.Types[index], definition)) return false;
            GenericParam[] declared = definition.GenericParameters; GenericParam[] values = [.. declared];
            TypeSig signature = definition.Sig; TypeSig? parent = definition.BaseType;
            TypeDef? enclosing = definition.DeclaringType; uint flags = definition.Flags, token = definition.Token;
            string name = definition.Name, ns = definition.Namespace; bool valueType = definition.IsValueType;
            checks.Add(() => definition.Index == index && index < model.Types.Length && ReferenceEquals(model.Types[index], definition) &&
                ReferenceEquals(definition.Sig, signature) && ReferenceEquals(definition.BaseType, parent) &&
                ReferenceEquals(definition.DeclaringType, enclosing) && definition.Flags == flags && definition.Token == token &&
                definition.Name == name && definition.Namespace == ns && definition.IsValueType == valueType &&
                ReferenceEquals(definition.GenericParameters, declared) && declared.Length == values.Length &&
                Enumerable.Range(0, values.Length).All(i => ReferenceEquals(declared[i], values[i])));
            return declared.All(parameter => Parameter(parameter, depth + 1));
        }
        bool Parameter(GenericParam parameter, int depth)
        {
            if (depth > 24 || --budget < 0) return false;
            if (!parameters.Add(parameter)) return true;
            int index = parameter.Index, position = parameter.Position; ushort flags = parameter.Flags;
            bool isMethod = parameter.IsMethodParameter; string name = parameter.Name;
            TypeDef? ownerType = parameter.OwnerType; MethodDef? ownerMethod = parameter.OwnerMethod;
            GenericParam[]? declared = isMethod ? ownerMethod?.GenericParameters : ownerType?.GenericParameters;
            if (index < 0 || position < 0 || declared == null || position >= declared.Length ||
                !ReferenceEquals(declared[position], parameter) || isMethod && ownerType != null || !isMethod && ownerMethod != null)
                return false;
            if (ownerMethod != null)
            {
                int methodIndex = ownerMethod.Index;
                if (methodIndex < 0 || methodIndex >= model.Methods.Length || !ReferenceEquals(model.Methods[methodIndex], ownerMethod)) return false;
                checks.Add(() => ownerMethod.Index == methodIndex && methodIndex < model.Methods.Length &&
                    ReferenceEquals(model.Methods[methodIndex], ownerMethod));
            }
            TypeSig[] constraints = parameter.Constraints; TypeSig[] values = [.. constraints];
            checks.Add(() => parameter.Index == index && parameter.Position == position && parameter.Flags == flags &&
                parameter.Name == name && parameter.IsMethodParameter == isMethod &&
                ReferenceEquals(parameter.OwnerType, ownerType) && ReferenceEquals(parameter.OwnerMethod, ownerMethod) &&
                ReferenceEquals(isMethod ? ownerMethod?.GenericParameters : ownerType?.GenericParameters, declared) &&
                position < declared.Length && ReferenceEquals(declared[position], parameter) &&
                ReferenceEquals(parameter.Constraints, constraints) && Same(constraints, values));
            return (ownerType == null || Definition(ownerType, depth + 1)) && constraints.All(type => Visit(type, depth + 1));
        }
        if (!roots.All(type => Visit(type, 0))) return null;
        var epoch = new BooleanInvokerSignatureEpoch(checks.ToArray());
        return epoch.Unchanged() ? epoch : null;
    }

    private static bool Same(TypeSig[] values, TypeSig[] snapshot) => values.Length == snapshot.Length &&
        Enumerable.Range(0, values.Length).All(i => ReferenceEquals(values[i], snapshot[i]));
}
