using Rewind.Analysis.Hir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Output;

/// <summary>
/// A value type on the evaluation stack is not an object reference. In particular,
/// an aggregate callee result cannot be returned as its first native register by
/// simply emitting ret. Unknown types are not evidence of such a mismatch.
/// </summary>
internal static class AggregateReferenceReturns
{
    private static bool Reference(TypeSig type) => type switch
    {
        PrimitiveSig p => p.Element is Il2CppTypeEnum.Object or Il2CppTypeEnum.String,
        SzArraySig or ArraySig => true,
        TypeDefSig or GenericInstSig => !type.IsValueType,
        _ => false,
    };

    private static bool Aggregate(TypeSig? type) =>
        type is { IsValueType: true } and not PrimitiveSig &&
        type.Definition is { IsEnum: false } d &&
        d.FullName is not ("System.IntPtr" or "System.UIntPtr" or
            "System.Boolean" or "System.Char" or "System.SByte" or "System.Byte" or
            "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or
            "System.Int64" or "System.UInt64" or "System.Single" or "System.Double");

    internal static string? Error(HExpr value, MethodDef caller, SigFactory sigs)
    {
        if (!Reference(caller.ReturnType)) return null;
        // Constant(null) emits ldnull even when native type inference annotated
        // it with an aggregate tested type. The actual stack value is a reference.
        if (value is HConst { Value: null }) return null;
        // These IL operations explicitly produce a reference. Their target is the
        // boxed/tested type, not the stack type. Do not invent an implicit box.
        if (value is HTypeExpr { Op: HTypeOp.Box } ||
            value is HTypeExpr { Op: HTypeOp.IsInst or HTypeOp.CastClass, Target: not GenericParamSig })
            return null;

        TypeSig? declared = value switch
        {
            HLocal local => local.Variable.Type,
            HArg { Index: -1 } => caller.DeclaringType.Sig,
            HArg arg when arg.Index >= 0 && arg.Index < caller.Parameters.Length => caller.Parameters[arg.Index].Type,
            HCall call => sigs.Substitute(call.Method.ReturnType,
                call.DeclaringType is GenericInstSig g ? g.Arguments : [], call.MethodArguments),
            HField field => sigs.Substitute(field.Field.Type,
                field.DeclaringType is GenericInstSig g ? g.Arguments : [], []),
            HTypeExpr { Op: HTypeOp.Default or HTypeOp.UnboxAny } type => type.Target,
            _ => null,
        };
        TypeSig? invalid = Aggregate(declared) ? declared : Aggregate(value.Type) ? value.Type : null;
        return invalid == null ? null :
            $"aggregate reference return: {invalid.DisplayName} cannot satisfy {caller.ReturnType.DisplayName}; recover a proven native reference lane or explicit boxing";
    }
}
