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
        TypeDef? obj = _m.FindType("System.Object"), type = _m.FindType("System.Type");
        if (obj == null || type == null || !ReferenceEquals(type.Assembly, obj.Assembly)) return expression;
        if (ReferenceEquals(method.DeclaringType, obj) && method.Name == "GetType" && !method.IsStatic && !method.IsVirtual &&
            method.Parameters.Length == 0 && ReferenceEquals(method.ReturnType.Definition, type) &&
            IntAt(call, 0) is { } subject && managed.This is { } receiver &&
            RuntimeFactoryReceiverType(subject, receiver.Type) is { ContainsGenericParameter: false, Definition: { IsValueType: false, IsInterface: false } } known &&
            !ReferenceEquals(known.Definition, obj) && Projections(call).TryGetValue(CallResult.IntReturn, out Node? returnedType))
            _runtimeTypeSubjects[returnedType] = known;
        if (!method.IsStatic || method.DeclaringType.GenericParameters.Length != 0 || method.Parameters is not [var parameter] ||
            !ReferenceEquals(parameter.Type.Definition, type) || IntAt(call, 0) is not { } supplied ||
            !_runtimeTypeSubjects.TryGetValue(supplied, out TypeSig? expected) ||
            call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info || info.Target != method.Address ||
            !NativeReferenceTypeFactory.Preserves(_p, method)) return expression;
        resultType = expected;
        return new HTypeExpr(HTypeOp.CastClass, expected, expression) { Type = expected };
    }
    private TypeSig? RuntimeFactoryReceiverType(Node obj, TypeSig? inferred, Node? readAt = null)
    {
        Block? at = readAt != null ? readAt.Block : _block;
        if (_cfg == null || at == null || !_cfg.IsReachable(at)) return inferred;
        TypeSig? tested = TestedTypeAt(obj, at);
        if (tested?.Definition is { IsInterface: false }) return Refine(tested);
        if ((readAt == null || ReferenceEquals(readAt, _node)) && ReferenceEquals(at, _block) &&
            _node != null && ReferenceEquals(_node.Block, at) && _position.TryGetValue(_node, out int position) &&
            (uint)position < (uint)at.Nodes.Count && ReferenceEquals(at.Nodes[position], _node))
            if (CheckedClassHere(obj) is { Definition.IsInterface: false } checkedType) return Refine(checkedType);
        return inferred;

        TypeSig Refine(TypeSig known)
        {
            // A class test may be weaker than an already known concrete class, but definition equality is
            // insufficient for generics: Base<int> is not Base<string>. Follow fully substituted bases.
            if (inferred?.Definition is not { IsInterface: false }) return known;
            int guard = 0;
            for (TypeSig? current = inferred; current?.Definition is { IsInterface: false } definition && guard++ < 256;)
            {
                if (ReferenceEquals(current, known)) return inferred;
                if (definition.BaseType == null) break;
                current = _m.Sigs.Substitute(definition.BaseType,
                    current is GenericInstSig generic ? generic.Arguments : [], []);
            }
            return known;
        }
    }

}
