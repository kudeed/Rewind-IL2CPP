using System.Runtime.CompilerServices;
using Rewind.Analysis.Arm64;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// Connect a real ILPP pointer request to an explicitly supplied AOT registration. Neither a method
/// name nor the presence of a similarly named export proves that an indirect call reaches that body.
/// </summary>
internal static partial class BurstAotBindings
{
    internal sealed record Binding(ElfImage Image, ulong Entry, ulong Registration,
        MethodDef Requested, MethodDef ManagedFallback);
    private sealed class Cache
    {
        internal readonly Dictionary<(ulong Getter, MethodDef Invoke), Binding?> Entries = [];
    }
    private static readonly ConditionalWeakTable<ProgramAnalysis, Cache> Caches = new();

    internal static Binding? Resolve(ProgramAnalysis program, ulong discardGetter, MethodDef invoke)
    {
        // Seal input configuration before caching a refusal as well as before caching success.
        if (program.FrozenBurstInput() is not { } dependency) return null;
        var entries = Caches.GetValue(program, _ => new()).Entries;
        lock (entries)
        {
            var key = (discardGetter, invoke);
            if (entries.TryGetValue(key, out var known)) return known;
            entries[key] = null;
            try { return entries[key] = ResolveCore(program, dependency.Image, discardGetter, invoke); }
            catch (Exception e) when (e is not OutOfMemoryException and not StackOverflowException)
            {
                entries.Remove(key);
                throw new InvalidOperationException($"Burst request binding failed for getter 0x{discardGetter:X} and {invoke.FullName}.", e);
            }
        }
    }

    private static Binding? ResolveCore(ProgramAnalysis program, ElfImage auxiliary, ulong getter, MethodDef invoke)
    {
        if (program.Model.Image is not ElfImage { Arch: CpuArch.Arm64, PointerSize: 8 } primary ||
            primary == auxiliary || invoke.Address == 0 || !invoke.IsStatic || invoke.IsVirtual ||
            invoke.IsAbstract || invoke.Name != "Invoke" || invoke.GenericParameters.Length != 0 ||
            invoke.Parameters.Length is < 1 or > 8 ||
            invoke.DeclaringType is not { IsSealed: true, IsAbstract: true, DeclaringType: { } owner } wrapper ||
            wrapper.GenericParameters.Length != 0 || owner.GenericParameters.Length != 0) return null;
        const string suffix = "$BurstDirectCall";
        if (!wrapper.Name.EndsWith(suffix, StringComparison.Ordinal)) return null;
        string generated = wrapper.Name[..^suffix.Length];
        int split = generated.LastIndexOf('_');
        if (split <= 0 || generated.Length - split != 9 || !generated[(split + 1)..].All(char.IsAsciiHexDigit))
            return null;
        string name = generated[..split];
        bool SameSignature(MethodDef method) => method.IsStatic && !method.IsVirtual && !method.IsAbstract &&
            method.GenericParameters.Length == 0 && (method.Flags & MethodDef.PInvokeImpl) == 0 &&
            method.ReturnType.Key == invoke.ReturnType.Key && method.Parameters.Length == invoke.Parameters.Length &&
            method.Parameters.Zip(invoke.Parameters).All(pair => pair.First.Type.Key == pair.Second.Type.Key);
        MethodDef[] requests = owner.Methods.Where(method => method.Name == name && SameSignature(method)).ToArray();
        MethodDef[] managed = owner.Methods.Where(method => method.Name == name + "$BurstManaged" && SameSignature(method)).ToArray();
        MethodDef[] discards = wrapper.Methods.Where(method => method.Name == "GetFunctionPointerDiscard" &&
            method.Address == getter && method.IsStatic && !method.IsVirtual && method.GenericParameters.Length == 0 &&
            method.ReturnType.IsVoid && method.Parameters is
                [{ Type: ByRefSig { ElementType: PrimitiveSig { Element: Il2CppTypeEnum.I } } }]).ToArray();
        FieldDef[] caches = wrapper.Fields.Where(field => field.IsStatic && !field.IsLiteral &&
            !field.IsThreadStatic && (field.Attrs & FieldDef.AccessMask) == 1 &&
            field.Offset == 0 && field.Type is PrimitiveSig { Element: Il2CppTypeEnum.I }).ToArray();
        if (requests.Length != 1 || managed.Length != 1 || discards.Length != 1 || caches.Length != 1 ||
            wrapper.Fields.Count(field => field.IsStatic && !field.IsLiteral) != 1 ||
            wrapper.Methods.Any(method => method.Name is not ("Invoke" or "GetFunctionPointer" or "GetFunctionPointerDiscard")) ||
            requests[0].Address == 0 || managed[0].Address == 0) return null;

        A64Instruction[]? code = Body(primary, getter, Getter);
        if (code == null || new[] {10,13,16,19,22,25}.Any(i => !Helper(program, code[i], HelperKind.MetadataInit, 1)) ||
            !Helper(program, code[35], HelperKind.ObjectNew, 1) ||
            !Helper(program, code[47], HelperKind.ClassInit, 1) ||
            Usage(program, code[3], code[6])?.Type?.Key != wrapper.Sig.Key ||
            Usage(program, code[17], code[18])?.Type?.Key != wrapper.Sig.Key ||
            Usage(program, code[36], code[39]) is not { Method: { } requested, MethodInst: null } ||
            !ReferenceEquals(requested, requests[0]) ||
            Usage(program, code[32], code[33])?.Type?.Definition is not { IsDelegate: true } delegateType ||
            !ReferenceEquals(delegateType.DeclaringType, owner) ||
            delegateType.Name != generated + "$PostfixBurstDelegate" ||
            Usage(program, code[48], code[50])?.MethodInst is not { } compilation) return null;
        MethodDef[] delegateInvokes = delegateType.Methods.Where(method => method.Name == "Invoke" &&
            !method.IsStatic && method.ReturnType.Key == invoke.ReturnType.Key &&
            method.Parameters.Length == invoke.Parameters.Length &&
            method.Parameters.Zip(invoke.Parameters).All(pair => pair.First.Type.Key == pair.Second.Type.Key)).ToArray();
        MethodDef[] constructors = delegateType.Methods.Where(method => method.IsConstructor && !method.IsStatic &&
            method.Address == code[41].Target && method.Parameters.Length == 2).ToArray();
        if (delegateInvokes.Length != 1 || constructors.Length != 1 ||
            compilation.Address != code[52].Target || compilation.ClassArguments.Length != 0 ||
            compilation.MethodArguments is not [{ } delegateArgument] || delegateArgument.Key != delegateType.Sig.Key ||
            compilation.Method.FullName != "Unity.Burst.BurstCompiler::CompileFunctionPointer" ||
            compilation.Method.DeclaringType.Assembly.Name != "Unity.Burst" ||
            compilation.Method.GenericParameters.Length != 1 || !compilation.Method.IsStatic ||
            compilation.Method.Parameters.Length != 1) return null;
        // The entire generated constructor stores precisely x2 in delegate.method (+40), and the
        // request's target is null. No delegate received from an arbitrary caller is admitted.
        A64Instruction[]? ctor = Body(primary, code[41].Target, DelegateConstructor);
        A64Instruction[]? compile = Body(primary, code[52].Target, CompilePointer);
        if (ctor == null || compile == null || !Helper(program, ctor[10], HelperKind.WriteBarrier, 2) ||
            !Helper(program, ctor[43], HelperKind.Throw, 2) ||
            !Helper(program, compile[8], HelperKind.MetadataInit, 1) ||
            !Helper(program, compile[12], HelperKind.RgctxInitSlow, 1) ||
            !Helper(program, compile[18], HelperKind.ClassInit, 1)) return null;
        var compiler = program.Resolve(compile[25].Target);
        if (!compiler.Methods.Any(method => method.Address == compile[25].Target && method.IsStatic &&
            method.FullName == "Unity.Burst.BurstCompiler::Compile" &&
            method.DeclaringType.Assembly.Name == "Unity.Burst" &&
            method.Parameters.Length == 3 && method.Parameters[1].Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean } &&
            method.Parameters[2].Type is PrimitiveSig { Element: Il2CppTypeEnum.Boolean })) return null;

        if (!TryUnityRegistration(program, requested, delegateType, compile[25].Target, out string requestId) ||
            !auxiliary.Exports.TryGetValue(requestId, out ulong registration) ||
            !auxiliary.IsCodeAddress(registration)) return null;
        // A short registration can either be the full body, or an authenticated local PLT thunk.
        // Human-readable long names are not used to select the request, and absence is not fallback.
        ulong entry = registration;
        if (Body(auxiliary, registration, RegistrationThunk) is { } thunk &&
            !PltTarget(auxiliary, thunk[3].Target, out _, out entry)) return null;
        return new(auxiliary, entry, registration, requested, managed[0]);
    }

}
