using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Abi;

/// <summary>
/// The native signature selected by IL2CPP's full-generic-sharing registration. The logical type
/// arguments of an open recovery template do not identify that signature; its registered body does.
/// </summary>
internal static class FullySharedAbi
{
    internal static bool IsPlaceholder(TypeSig type) => type is TypeDefSig
    {
        Definition: { Namespace: "Unity.IL2CPP.Metadata",
            Name: "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType" }
    };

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
            Known = allocated.Known, UsesFullGenericSharing = true, ExplicitReturnBuffer = returnBuffer,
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
        if (depth > 32 || type is PrimitiveSig or PointerSig or ByRefSig or SzArraySig or ArraySig ||
            type.Definition is not { IsValueType: true, IsEnum: false } definition ||
            !active.Add(type.Key)) return false;
        try
        {
            TypeSig[] arguments = type is GenericInstSig generic ? generic.Arguments : [];
            return definition.Fields.Where(field => !field.IsStatic).Any(field =>
                VariableSize(model, model.Sigs.Substitute(field.Type, arguments, []), depth + 1, active));
        }
        finally { active.Remove(type.Key); }
    }
}
