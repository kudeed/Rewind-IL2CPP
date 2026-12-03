using Rewind.Runtime;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Abi;

/// <summary>
/// IL2CPP's fully shared return ABI is an explicit buffer after the managed arguments and before
/// MethodInfo, not the platform's x8 large-struct return. Select it only from a registered native
/// instantiation at the exact body address. A T[] or reference generic source containing that T
/// can use typed elements or a proved invoker address table. Direct-T parameter conventions remain
/// unsupported and keep their existing diagnostics.
/// </summary>
internal static class FullySharedAbi
{
    internal static bool IsPlaceholder(TypeSig type) =>
        type is TypeDefSig { Definition: { Namespace: "Unity.IL2CPP.Metadata",
            Name: "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType" } };

    public static MethodAbi For(ProgramAnalysis program, MethodDef method, TypeSig[] classArguments,
        TypeSig[] methodArguments, ulong address, MethodInst? bodyInstantiation = null)
    {
        IEnumerable<MethodInst> instances = SelectInstances(method, program.InstsOf(method), address, bodyInstantiation);
        if (bodyInstantiation != null && IsBodyFor(method, bodyInstantiation))
            return program.Abi.ForBody(method, classArguments, methodArguments, bodyInstantiation);
        return Adapt(program.Model.Image.Arch, program.Model.Sigs, method, instances,
            program.Abi.For(method, classArguments, methodArguments), address);
    }

    // An open template's logical arguments must not select another registration
    // at the same address. Explicit provenance is exact and never repaired by
    // looking for a different candidate when the supplied body is invalid.
    internal static IEnumerable<MethodInst> SelectInstances(MethodDef method, IEnumerable<MethodInst> registered,
        ulong address, MethodInst? selected)
    {
        if (selected == null) return registered;
        if (address == 0 || selected.Address != address || !ReferenceEquals(selected.Method, method) ||
            selected.BodyInstantiation != null ||
            selected.ClassArguments.Length != method.DeclaringType.GenericParameters.Length ||
            selected.MethodArguments.Length != method.GenericParameters.Length ||
            !registered.Any(instance => ReferenceEquals(instance, selected)))
            throw new InvalidDataException($"Invalid registered body instantiation for {method.FullName} at 0x{address:X}");
        return [selected];
    }

    private static bool SharedValue(TypeSig type) => IsPlaceholder(type) ||
        type is GenericInstSig { IsValueType: true } value && value.Arguments.Any(SharedValue);

    private static bool ContainsReturnedValue(TypeSig parameter, TypeSig returned) =>
        parameter is SzArraySig array && array.ElementType.Key == returned.Key ||
        parameter is GenericInstSig { IsValueType: false } reference &&
        reference.Arguments.Any(argument => argument.Key == returned.Key);

    internal static MethodAbi Adapt(CpuArch arch, SigFactory sigs, MethodDef method,
        IEnumerable<MethodInst> instances, MethodAbi ordinary, ulong address)
    {
        if (arch == CpuArch.Arm64 && address != 0 && method.IsStatic && method.ReturnType.IsVoid &&
            ordinary.Return == ReturnKind.Void && method.Parameters is [{ Type: SzArraySig { ElementType: GenericParamSig element } }] &&
            ordinary.Params is [{ Role: ParamRole.Argument, ArgumentIndex: 0, Pass: PassKind.Integer, Position: 0 },
                { Role: ParamRole.MethodInfo, Position: 1 }])
        {
            // A void(T[]) body has no additional return argument. Its T scratch locals and element
            // stride still use the fully shared runtime sizes, proved by the registered instantiation.
            bool registered = instances.Any(instance => ReferenceEquals(instance.Method, method) &&
                instance.Address == address && IsPlaceholder(sigs.Substitute(element, instance.ClassArguments, instance.MethodArguments)));
            if (registered)
            {
                var runtime = new MethodAbi
                {
                    Return = ordinary.Return, ReturnType = ordinary.ReturnType, ReturnSize = ordinary.ReturnSize,
                    Known = ordinary.Known, ReturnCount = ordinary.ReturnCount, ReturnIsDouble = ordinary.ReturnIsDouble,
                    UsesFullySharedRuntime = true
                };
                runtime.Params.AddRange(ordinary.Params);
                return runtime;
            }
        }
        if (arch != CpuArch.Arm64 || address == 0 ||
            method.ReturnType is not GenericParamSig || ordinary.Return != ReturnKind.Integer ||
            !method.Parameters.Any(p => ContainsReturnedValue(p.Type, method.ReturnType)))
            return ordinary;

        // Direct-T and value types containing T also change their argument convention under full sharing. Do not partially reinterpret
        // one of those signatures until its argument buffers are supported.
        bool found = false;
        foreach (MethodInst instance in instances)
        {
            if (!ReferenceEquals(instance.Method, method) || instance.Address != address) continue;
            TypeSig nativeReturn = sigs.Substitute(method.ReturnType, instance.ClassArguments, instance.MethodArguments);
            if (!IsPlaceholder(nativeReturn)) continue;
            if (method.Parameters.Any(p => SharedValue(sigs.Substitute(p.Type, instance.ClassArguments, instance.MethodArguments))))
                return ordinary;
            found = true;
        }
        if (!found || ordinary.Params.SingleOrDefault(p => p.Role == ParamRole.MethodInfo) is not { } info ||
            ordinary.Params.Any(p => p.Role == ParamRole.ReturnBuffer) ||
            info.Position is < 0 or > 6) return ordinary;

        // This narrowly supported shape fits entirely in the integer argument bank. There is no
        // stack-argument rebasing and the existing floating arguments keep their independent positions.
        var shared = new MethodAbi
        {
            Return = ReturnKind.Buffer, ReturnType = ordinary.ReturnType, ReturnSize = 0,
            Known = ordinary.Known, UsesFullySharedReturnBuffer = true, UsesFullySharedRuntime = true,
            ReturnCount = ordinary.ReturnCount, ReturnIsDouble = ordinary.ReturnIsDouble
        };
        shared.Params.AddRange(ordinary.Params.Where(p => p.Role != ParamRole.MethodInfo));
        shared.Params.Add(new AbiParam(ParamRole.ReturnBuffer, -1, ordinary.ReturnType, PassKind.Integer, info.Position, false, 8));
        shared.Params.Add(info with { Position = info.Position + 1 });
        return shared;
    }

    internal static bool IsObject(TypeSig type) =>
        type is PrimitiveSig { Element: Il2CppTypeEnum.Object } ||
        type is TypeDefSig { Definition: { Namespace: "System", Name: "Object" } };

    internal static bool IsBodyFor(MethodDef method, MethodInst? body) =>
        body != null && body.Address != 0 && ReferenceEquals(body.Method, method) &&
        body.ClassArguments.Length == method.DeclaringType.GenericParameters.Length &&
        body.MethodArguments.Length == method.GenericParameters.Length &&
        body.ClassArguments.Concat(body.MethodArguments).All(t => IsObject(t) || IsPlaceholder(t)) &&
        body.ClassArguments.Concat(body.MethodArguments).Any(IsPlaceholder);

    internal static HashSet<GenericParam> ReferenceParameters(TypeSig[] classes, TypeSig[] methods, MethodInst body)
    {
        var references = new HashSet<GenericParam>();
        void Add(TypeSig[] logical, TypeSig[] native)
        {
            for (int i = 0; i < logical.Length && i < native.Length; i++)
                if (logical[i] is GenericParamSig parameter && IsObject(native[i]))
                    references.Add(parameter.Parameter);
        }
        Add(classes, body.ClassArguments);
        Add(methods, body.MethodArguments);
        return references;
    }

    internal static MethodAbi Create(CallingConvention convention, Il2CppModel model, MethodDef method,
        TypeSig[] classArgs, TypeSig[] methodArgs, MethodInst body)
    {
        TypeSig Logical(TypeSig type) => model.Sigs.Substitute(type, classArgs, methodArgs);
        TypeSig Native(TypeSig type) => model.Sigs.Substitute(type, body.ClassArguments, body.MethodArguments);
        TypeSig logicalReturn = Logical(method.ReturnType), nativeReturn = Native(method.ReturnType);
        bool returnBuffer = VariableSize(model, nativeReturn, 0, []);
        var variable = new bool[method.Parameters.Length];
        var nativeTypes = new TypeSig[method.Parameters.Length];
        var physicalParameters = new List<ParamDef>();
        for (int i = 0; i < method.Parameters.Length; i++)
        {
            TypeSig native = nativeTypes[i] = Native(method.Parameters[i].Type);
            variable[i] = VariableSize(model, native, 0, []);
            physicalParameters.Add(new ParamDef
            {
                Name = method.Parameters[i].Name,
                Type = variable[i] ? model.Sigs.Pointer(native) : native,
            });
        }
        // Unlike an ABI-generated sret argument, codegen's variable-sized result is an explicit C++
        // argument after the managed arguments and before MethodInfo. The ordinary platform allocator
        // therefore assigns its GP/stack position along with the other arguments.
        if (returnBuffer)
            physicalParameters.Add(new ParamDef { Name = "__returnValue", Type = model.Sigs.Pointer(nativeReturn) });
        var physical = new MethodDef
        {
            DeclaringType = method.DeclaringType, Name = method.Name, Flags = method.Flags,
            ReturnType = returnBuffer ? model.Sigs.Primitive(Il2CppTypeEnum.Void) : nativeReturn,
            Parameters = physicalParameters.ToArray(),
        };
        MethodAbi allocated = convention.For(physical, body.ClassArguments, []);
        var abi = new MethodAbi
        {
            Return = returnBuffer ? ReturnKind.Buffer : allocated.Return,
            ReturnType = logicalReturn, ReturnSize = returnBuffer ? 0 : allocated.ReturnSize,
            ReturnCount = allocated.ReturnCount, ReturnIsDouble = allocated.ReturnIsDouble,
            Known = allocated.Known, UsesFullySharedRuntime = true, UsesFullySharedReturnBuffer = returnBuffer,
        };
        foreach (AbiParam parameter in allocated.Params)
        {
            AbiParam logical = parameter;
            if (parameter.Role == ParamRole.This)
            {
                TypeSig type = classArgs.Length == 0 ? method.DeclaringType.Sig :
                    model.Sigs.GenericInst(method.DeclaringType, classArgs);
                logical = parameter with { Type = type };
            }
            else if (parameter.Role == ParamRole.ReturnBuffer)
                logical = parameter with { Type = logicalReturn };
            else if (parameter.Role == ParamRole.Argument)
            {
                int i = parameter.ArgumentIndex;
                if (returnBuffer && i == method.Parameters.Length)
                    logical = parameter with { Role = ParamRole.ReturnBuffer, ArgumentIndex = -1, Type = logicalReturn };
                else
                {
                    TypeSig type = Logical(method.Parameters[i].Type);
                    // The unconstrained Any placeholder can also carry a reference directly. Do not
                    // invent by-value storage for it. A variable-sized struct is always passed by address.
                    bool indirect = variable[i] && (nativeTypes[i].IsValueType ||
                        nativeTypes[i] is TypeDefSig { Definition.Name: "__Il2CppFullySharedGenericStructType" } ||
                        !type.ContainsGenericParameter && type.IsValueType);
                    logical = parameter with
                    {
                        Type = type,
                        Pass = indirect ? PassKind.Indirect : parameter.Pass,
                        Size = variable[i] ? 0 : parameter.Size,
                    };
                }
            }
            abi.Params.Add(logical);
        }
        return abi;
    }

    internal static bool RuntimeSized(Il2CppModel model, TypeSig type) => VariableSize(model, type, 0, []);

    private static bool VariableSize(Il2CppModel model, TypeSig type, int depth, HashSet<string> active)
    {
        if (IsPlaceholder(type)) return true;
        if (type is PrimitiveSig or PointerSig or ByRefSig or SzArraySig or ArraySig ||
            type.Definition is not { IsValueType: true, IsEnum: false } definition) return false;
        if (depth > 32 || !active.Add(type.Key))
            throw new InvalidDataException($"Recursive or excessive inline storage in fully shared ABI: {type.Key}");
        try
        {
            TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
            return definition.Fields.Where(field => !field.IsStatic).Any(field =>
                VariableSize(model, model.Sigs.Substitute(field.Type, arguments, []), depth + 1, active));
        }
        finally { active.Remove(type.Key); }
    }
}
