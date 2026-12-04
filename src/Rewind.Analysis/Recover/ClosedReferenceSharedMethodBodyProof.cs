using Rewind.Analysis.Abi;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

/// <summary>
/// The concrete MethodInfo and the representative compiled body are two identities.
/// Initial scope: one method parameter over an ordinary closed class, a static
/// method on a non-generic owner, and its unique System.Object body representative.
/// This does not infer a body from a candidate score or rewrite either instance.
/// </summary>
internal static class ClosedReferenceSharedMethodBodyProof
{
    internal static Func<bool>? Capture(Il2CppModel model, LayoutCalculator layouts,
        MethodDef method, MethodInst concrete, ulong target, MethodAbi concreteAbi)
    {
        if (model.Image.Arch != CpuArch.Arm64 || model.Image.Os != TargetOs.Android ||
            model.Image.PointerSize != 8 || target == 0 || method.Address != 0 ||
            !method.IsStatic || method.IsVirtual || method.IsAbstract || method.IsConstructor ||
            (method.Flags & MethodDef.PInvokeImpl) != 0 ||
            method.DeclaringType.GenericParameters.Length != 0 ||
            method.GenericParameters.Length != 1 || concrete.ClassArguments.Length != 0 ||
            concrete.MethodArguments.Length != 1 || concrete.Address != 0 ||
            concrete.AdjustorThunk != 0 || !ReferenceEquals(concrete.Method, method) ||
            concrete.MethodArguments[0] is not TypeDefSig { Definition: {
                IsValueType: false, IsInterface: false, IsEnum: false, IsByRefLike: false,
                GenericParameters.Length: 0 } } argument ||
            model.FindType("System.Object") is not { IsValueType: false, IsInterface: false,
                IsEnum: false, GenericParameters.Length: 0 } objectType ||
            ReferenceEquals(argument.Definition, objectType) ||
            !model.InstsByAddress.TryGetValue(target, out List<MethodInst>? indexed) || indexed.Count != 1 ||
            model.MethodsByAddress.TryGetValue(target, out var ordinary) && ordinary.Count != 0)
            return null;

        MethodInst representative = indexed[0];
        if (ReferenceEquals(concrete, representative) || !ReferenceEquals(representative.Method, method) ||
            representative.Address != target || representative.AdjustorThunk != 0 ||
            representative.ClassArguments.Length != 0 || representative.MethodArguments.Length != 1 ||
            !CanonicalObject(representative.MethodArguments[0], model, objectType))
            return null;
        GenericParam parameter = method.GenericParameters[0];
        if (!parameter.IsMethodParameter || parameter.Position != 0 ||
            !ReferenceEquals(parameter.OwnerMethod, method) || parameter.OwnerType != null ||
            parameter.Flags is not (0 or GenericParam.ReferenceTypeConstraint) ||
            parameter.Constraints.Any(t => !CanonicalObject(t, model, objectType)))
            return null;

        MethodInst[] instances = model.MethodInsts;
        MethodDef[] methods = model.Methods;
        TypeDef[] types = model.Types;
        GenericParam[] generics = model.GenericParams;
        ParamDef[] parameters = model.Parameters;
        int concreteIndex = concrete.SpecIndex, representativeIndex = representative.SpecIndex;
        int methodIndex = method.Index;
        if (!Member(instances, concreteIndex, concrete) || !Member(instances, representativeIndex, representative) ||
            concreteIndex == representativeIndex || !Member(methods, methodIndex, method) ||
            method.DeclaringType.Methods.Count(m => ReferenceEquals(m, method)) != 1 ||
            !Member(generics, parameter.Index, parameter))
            return null;

        var checks = new List<Func<bool>> {
            ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(method),
        };
        TypeDef owner = method.DeclaringType;
        MethodDef[] ownerMethods = owner.Methods.ToArray();
        string methodName = method.Name; var methodToken = method.Token;
        var implFlags = method.ImplFlags; var methodSlot = method.Slot;
        ulong methodThunk = method.AdjustorThunk; int methodInvoker = method.InvokerIndex;
        checks.Add(() => method.Name == methodName && method.Token == methodToken &&
            method.ImplFlags == implFlags && method.Slot == methodSlot &&
            method.AdjustorThunk == methodThunk && method.InvokerIndex == methodInvoker &&
            owner.Methods.SequenceEqual(ownerMethods));
        foreach (ParamDef p in method.Parameters)
        {
            int index = p.Index, position = p.Position; var token = p.Token;
            if (!Member(parameters, index, p) || position < 0 || position >= method.Parameters.Length ||
                !ReferenceEquals(method.Parameters[position], p)) return null;
            checks.Add(() => p.Index == index && p.Position == position && p.Token == token &&
                Member(model.Parameters, index, p));
        }

        var definitions = new HashSet<TypeDef>();
        bool Definition(TypeDef definition)
        {
            if (!definitions.Add(definition)) return true;
            int index = definition.Index;
            if (!Member(types, index, definition)) return false;
            string name = definition.Name, space = definition.Namespace;
            AssemblyModel assembly = definition.Assembly;
            TypeDef? declaring = definition.DeclaringType;
            TypeSig sig = definition.Sig;
            GenericParam[] declared = definition.GenericParameters.ToArray();
            checks.Add(() => definition.Index == index && Member(model.Types, index, definition) &&
                definition.Name == name && definition.Namespace == space &&
                ReferenceEquals(definition.Assembly, assembly) &&
                ReferenceEquals(definition.DeclaringType, declaring) &&
                ReferenceEquals(definition.Sig, sig) && definition.GenericParameters.SequenceEqual(declared));
            for (int i = 0; i < declared.Length; i++)
            {
                GenericParam p = declared[i];
                if (p.IsMethodParameter || p.Position != i || !ReferenceEquals(p.OwnerType, definition) ||
                    p.OwnerMethod != null || !Generic(p)) return false;
            }
            return true;
        }
        var genericSeen = new HashSet<GenericParam>();
        bool Generic(GenericParam p)
        {
            if (!genericSeen.Add(p)) return true;
            int index = p.Index, position = p.Position; var flags = p.Flags;
            bool isMethod = p.IsMethodParameter;
            TypeDef? typeOwner = p.OwnerType; MethodDef? methodOwner = p.OwnerMethod;
            TypeSig[] constraints = p.Constraints.ToArray();
            if (!Member(generics, index, p)) return false;
            checks.Add(() => p.Index == index && Member(model.GenericParams, index, p) &&
                p.Position == position && p.Flags == flags && p.IsMethodParameter == isMethod &&
                ReferenceEquals(p.OwnerType, typeOwner) && ReferenceEquals(p.OwnerMethod, methodOwner) &&
                p.Constraints.SequenceEqual(constraints));
            return true;
        }

        var seen = new HashSet<TypeSig>();
        var active = new HashSet<TypeSig>();
        bool Signature(TypeSig type, bool allowParameter, int depth = 0, bool allowByRef = false)
        {
            // A managed byref is legal only as a whole method parameter. In particular,
            // an interned signature does not make T<ref int>, ref int[] or ref ref int legal.
            if (type is ByRefSig && !allowByRef) return false;
            if (depth >= 16 || seen.Count >= 128 || active.Contains(type)) return false;
            if (type is GenericParamSig variable)
                return allowParameter && ReferenceEquals(variable.Parameter, parameter) &&
                    ReferenceEquals(model.Sigs.GenericParam(parameter), variable) && Generic(parameter);
            if (!seen.Add(type)) return true;
            active.Add(type);
            try
            {
                if (type.Definition is { } definition && !Definition(definition)) return false;
                string key = type.Key;
                checks.Add(() => type.Key == key);
                switch (type)
                {
                    case PrimitiveSig primitive:
                        return (primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 or
                            Il2CppTypeEnum.Object or Il2CppTypeEnum.String) &&
                            ReferenceEquals(model.Sigs.Primitive(primitive.Element, primitive.Definition), primitive);
                    case TypeDefSig named:
                        return named.Definition.GenericParameters.Length == 0 &&
                            ReferenceEquals(model.Sigs.TypeDef(named.Definition), named);
                    case GenericInstSig generic:
                    {
                        TypeSig[] args = generic.Arguments.ToArray();
                        if (args.Length == 0 || args.Length != generic.Definition.GenericParameters.Length ||
                            !args.All(t => Signature(t, allowParameter, depth + 1)) ||
                            !ReferenceEquals(model.Sigs.GenericInst(generic.Definition, args), generic)) return false;
                        checks.Add(() => generic.Arguments.SequenceEqual(args));
                        return true;
                    }
                    case SzArraySig array:
                        return Signature(array.ElementType, allowParameter, depth + 1) &&
                            ReferenceEquals(model.Sigs.SzArray(array.ElementType), array);
                    case ByRefSig byref:
                        // A non-generic byref is unchanged between the two ABIs.
                        return !byref.ContainsGenericParameter &&
                            Signature(byref.ElementType, false, depth + 1) &&
                            ReferenceEquals(model.Sigs.ByRef(byref.ElementType), byref);
                    default:
                        return false;
                }
            }
            finally { active.Remove(type); }
        }

        if (!Definition(owner) || !Definition(objectType) || !Generic(parameter) ||
            !Signature(argument, false) || !Signature(representative.MethodArguments[0], false) ||
            !Signature(method.ReturnType, false) ||
            !method.Parameters.All(p => Signature(p.Type, true, allowByRef: true)))
            return null;

        MethodAbi freshConcrete = new Aapcs64Abi(model, layouts).For(method, [], concrete.MethodArguments);
        MethodAbi freshRepresentative = new Aapcs64Abi(model, layouts).For(method, [], representative.MethodArguments);
        if (!WholeAggregateCallArgumentProof.SameAbi(concreteAbi, freshConcrete) ||
            !PhysicalAbi(freshConcrete, freshRepresentative) ||
            freshConcrete.ReturnType.ContainsGenericParameter ||
            freshConcrete.ReturnType != method.ReturnType ||
            freshConcrete.Return is not (ReturnKind.StructInRegister or ReturnKind.StructInRegisterPair) ||
            freshConcrete.ReturnSize is not (8 or 16))
            return null;
        TypeSig[] roots = new[] { owner.Sig, objectType.Sig, argument,
                representative.MethodArguments[0], freshConcrete.ReturnType }
            .Concat(freshConcrete.Params.Concat(freshRepresentative.Params).Where(p => p.Type != null).Select(p => p.Type!))
            .Distinct().ToArray();
        // These roots are whole ABI parameters or the already validated non-byref
        // owner/result/instance types; recursive elements never inherit byref permission.
        if (!roots.All(t => Signature(t, false, allowByRef: true)) ||
            ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(layouts, roots) is not { } metadata ||
            ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(model, layouts, roots) is not { } extents)
            return null;

        TypeSig[] concreteClasses = concrete.ClassArguments.ToArray(), concreteMethods = concrete.MethodArguments.ToArray();
        TypeSig[] representativeClasses = representative.ClassArguments.ToArray(), representativeMethods = representative.MethodArguments.ToArray();
        int concreteInvoker = concrete.InvokerIndex, representativeInvoker = representative.InvokerIndex;
        bool Current() =>
            ReferenceEquals(model.MethodInsts, instances) && ReferenceEquals(model.Methods, methods) &&
            ReferenceEquals(model.Types, types) && ReferenceEquals(model.GenericParams, generics) &&
            ReferenceEquals(model.Parameters, parameters) &&
            model.Image.Arch == CpuArch.Arm64 && model.Image.Os == TargetOs.Android && model.Image.PointerSize == 8 &&
            Member(instances, concreteIndex, concrete) && Member(instances, representativeIndex, representative) &&
            Member(methods, methodIndex, method) && method.Index == methodIndex &&
            concrete.SpecIndex == concreteIndex && representative.SpecIndex == representativeIndex &&
            ReferenceEquals(concrete.Method, method) && ReferenceEquals(representative.Method, method) &&
            concrete.Address == 0 && representative.Address == target &&
            concrete.AdjustorThunk == 0 && representative.AdjustorThunk == 0 &&
            concrete.InvokerIndex == concreteInvoker && representative.InvokerIndex == representativeInvoker &&
            concrete.ClassArguments.SequenceEqual(concreteClasses) && concrete.MethodArguments.SequenceEqual(concreteMethods) &&
            representative.ClassArguments.SequenceEqual(representativeClasses) && representative.MethodArguments.SequenceEqual(representativeMethods) &&
            ReferenceEquals(model.FindType("System.Object"), objectType) &&
            model.InstsByAddress.TryGetValue(target, out var current) && ReferenceEquals(current, indexed) &&
            current.Count == 1 && ReferenceEquals(current[0], representative) &&
            (!model.MethodsByAddress.TryGetValue(target, out var direct) || direct.Count == 0) &&
            checks.All(check => check()) && metadata() && extents() &&
            WholeAggregateCallArgumentProof.SameAbi(concreteAbi, freshConcrete) &&
            WholeAggregateCallArgumentProof.SameAbi(freshConcrete,
                new Aapcs64Abi(model, layouts).For(method, [], concreteMethods)) &&
            WholeAggregateCallArgumentProof.SameAbi(freshRepresentative,
                new Aapcs64Abi(model, layouts).For(method, [], representativeMethods));
        return Current() ? Current : null;
    }

    private static bool Member<T>(T[] entries, int index, T value) where T : class =>
        index >= 0 && index < entries.Length && ReferenceEquals(entries[index], value);

    private static bool CanonicalObject(TypeSig type, Il2CppModel model, TypeDef definition) =>
        type is PrimitiveSig { Element: Il2CppTypeEnum.Object } primitive &&
            ReferenceEquals(model.Sigs.Primitive(Il2CppTypeEnum.Object), primitive) &&
            (primitive.Definition == null || ReferenceEquals(primitive.Definition, definition)) ||
        type is TypeDefSig named && ReferenceEquals(named.Definition, definition) &&
            ReferenceEquals(model.Sigs.TypeDef(definition), named);

    // Same registered definition and exact substitution establish the semantic
    // parameter correspondence. Only reference parameters may differ in type;
    // every physical bank, position, width, count, role and index stays exact.
    private static bool PhysicalAbi(MethodAbi concrete, MethodAbi representative)
    {
        if (!concrete.Known || !representative.Known || concrete.UsesFullySharedRuntime ||
            representative.UsesFullySharedRuntime || concrete.UsesFullySharedReturnBuffer ||
            representative.UsesFullySharedReturnBuffer || concrete.ReturnBuffer != null ||
            representative.ReturnBuffer != null || concrete.Return != representative.Return ||
            concrete.ReturnType != representative.ReturnType || concrete.ReturnSize != representative.ReturnSize ||
            concrete.ReturnCount != representative.ReturnCount || concrete.ReturnIsDouble != representative.ReturnIsDouble ||
            concrete.Params.Count != representative.Params.Count)
            return false;
        for (int i = 0; i < concrete.Params.Count; i++)
        {
            AbiParam a = concrete.Params[i], b = representative.Params[i];
            if (a.Role != b.Role || a.ArgumentIndex != b.ArgumentIndex || a.Pass != b.Pass ||
                a.Position != b.Position || a.IsDouble != b.IsDouble || a.Size != b.Size || a.Count != b.Count)
                return false;
            if (ReferenceEquals(a.Type, b.Type)) continue;
            if (a.Role != ParamRole.Argument || a.Pass != PassKind.Integer || a.Size != 8 || a.Count != 1 ||
                a.IsDouble || a.Type == null || b.Type == null || a.Type.ContainsGenericParameter ||
                b.Type.ContainsGenericParameter || !ParametricReferenceFieldLayout.Reference(a.Type) ||
                !ParametricReferenceFieldLayout.Reference(b.Type))
                return false;
        }
        AbiParam[] descriptors = concrete.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        return descriptors is [{ Pass: PassKind.Integer, Size: 8, Count: 1, IsDouble: false,
            Position: >= 0 and < 8, Type: null }];
    }
}
