using Rewind.Analysis.Hir;
using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, TypeSig> _runtimeTypeSubjects = [];

    private HExpr RefineRuntimeFactoryResult(Node call, HExpr expression, ReturnKind kind, ref TypeSig resultType, bool tail)
    {
        if (tail || kind != ReturnKind.Integer || expression is not HCall managed ||
            managed.MethodArguments.Length != 0 || managed.Method.GenericParameters.Length != 0) return expression;
        MethodDef method = managed.Method;
        TypeDef? obj = _object.Definition, type = _m.FindType("System.Type");
        if (obj == null || type == null || !ReferenceEquals(type.Assembly, obj.Assembly)) return expression;
        if (ReferenceEquals(method.DeclaringType, obj) && method.Name == "GetType" && !method.IsStatic && !method.IsVirtual &&
            method.Parameters.Length == 0 && ReferenceEquals(method.ReturnType.Definition, type) &&
            IntAt(call, 0) is { } subject && managed.This is { } receiver &&
            VirtualReceiverType(subject, receiver.Type) is { ContainsGenericParameter: false, Definition: { IsValueType: false, IsInterface: false } } known &&
            known.Key != _object.Key && Projections(call).TryGetValue(CallResult.IntReturn, out Node? returnedType))
            _runtimeTypeSubjects[returnedType] = known;
        if (!method.IsStatic || method.DeclaringType.GenericParameters.Length != 0 || method.Parameters is not [var parameter] ||
            !ReferenceEquals(parameter.Type.Definition, type) || IntAt(call, 0) is not { } supplied ||
            !_runtimeTypeSubjects.TryGetValue(supplied, out TypeSig? expected) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || info.Target != method.Address ||
            !NativeReferenceTypeFactory.Preserves(_p, method)) return expression;
        resultType = expected;
        return new HTypeExpr(HTypeOp.CastClass, expected, expression) { Type = expected };
    }
}
