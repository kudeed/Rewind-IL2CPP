using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedClassIsInstProof
{
    // A concrete class constraint also proves reference storage even when the
    // declaration has no explicit 'class' flag. Bind that declaration to its
    // original raw rows; a sharing sample or a cached annotation is insufficient.
    // This local policy admits one closed, nongeneric ordinary base class only.
    internal static HTypeExpr? CreateRuntimeClassConstrainedParameter(TypeSig target, HExpr operand,
        MethodDef caller, TypeDef objectRoot, Il2CppModel model)
    {
        if (!CanonicalObject(objectRoot) || !ReferenceEquals(model.FindType("System.Object"), objectRoot) || !ClassConstrainedReferenceProof.IsReference(target, caller, model))
            return null;
        TypeSig? declared = OperandType(operand, caller, model.Sigs);
        bool reference = ClosedReference(declared) ||
            declared != null && ClassConstrainedReferenceProof.IsReference(declared, caller, model);
        if (operand is not HConst { Value: null } &&
            (!reference || operand.Type != null && !SameType(operand.Type, declared!))) return null;
        // Preserve the complete effectful helper operation at the original call
        // site, including a second test consuming the first one's exact T result.
        return new HTypeExpr(HTypeOp.RuntimeIsInst, target, operand) { Type = target };
    }

}
