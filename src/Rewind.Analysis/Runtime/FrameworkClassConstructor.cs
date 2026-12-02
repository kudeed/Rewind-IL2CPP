using System.Runtime.CompilerServices;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Runtime;

/// <summary>
/// The public CLR operation may be absent from an IL2CPP-stripped core-library
/// method table. Its reference-only signature is not a recovered native method:
/// it has no metadata token, body, address or place in the original method census.
/// The output reference keeps the input's core-library scope (mscorlib in Unity).
/// </summary>
public static class FrameworkClassConstructor
{
    private static readonly ConditionalWeakTable<Il2CppModel, MethodDef> References = new();

    public static MethodDef? MethodFor(Il2CppModel model)
    {
        TypeDef? owner = model.FindType("System.Runtime.CompilerServices.RuntimeHelpers");
        TypeDef? handle = model.FindType("System.RuntimeTypeHandle");
        if (owner == null || handle == null ||
            owner.Assembly.Name is not ("mscorlib" or "System.Private.CoreLib") ||
            !ReferenceEquals(owner.Assembly, handle.Assembly) ||
            owner.IsInterface || owner.IsValueType || owner.GenericParameters.Length != 0 ||
            handle.IsInterface || !handle.IsValueType || handle.GenericParameters.Length != 0 ||
            (owner.Flags & TypeDef.VisibilityMask) != 1 || (handle.Flags & TypeDef.VisibilityMask) != 1)
            return null;
        MethodDef[] named = owner.Methods.Where(m => m.Name == "RunClassConstructor").ToArray();
        if (named.Length != 0)
        {
            // An incompatible or ambiguous present declaration is not permission
            // to bypass metadata with a fabricated overload.
            MethodDef[] matches = named.Where(m => ReferenceEquals(m.DeclaringType, owner) && m.IsStatic &&
                !m.IsVirtual && !m.IsAbstract && (m.Flags & 7) == 6 && m.GenericParameters.Length == 0 &&
                m.Parameters.Length == 1 && ReferenceEquals(m.Parameters[0].Type, handle.Sig) && m.ReturnType.IsVoid).ToArray();
            return matches.Length == 1 && named.Length == 1 ? matches[0] : null;
        }
        return References.GetValue(model, _ => new MethodDef
        {
            Index = -1, Token = 0, Address = 0, Name = "RunClassConstructor", DeclaringType = owner,
            Flags = MethodDef.Static | MethodDef.HideBySig | 6, Slot = MethodDef.InvalidSlot,
            ReturnType = model.Sigs.Primitive(Il2CppTypeEnum.Void),
            Parameters = [new ParamDef { Position = 0, Name = "type", Type = handle.Sig }],
        });
    }

    /// <summary>Only our exact, per-model, declaration-only object gets the external MemberRef path.</summary>
    public static bool IsReferenceOnly(Il2CppModel model, MethodDef method) =>
        References.TryGetValue(model, out MethodDef? reference) && ReferenceEquals(reference, method) &&
        method.Index == -1 && method.Token == 0 && method.Address == 0 &&
        ReferenceEquals(MethodFor(model), method) && !model.Methods.Contains(method) &&
        !method.DeclaringType.Methods.Contains(method);
}
