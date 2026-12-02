using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitRuntimeClassConstructor(Node call, HelperInfo helper, bool tail)
    {
        // Keep the physical return convention unknown until every real consumer
        // has been checked. The runtime API's logical void signature is not proof
        // that a surviving x0/x1/FP result may be discarded.
        if (tail || helper is not { Kind: HelperKind.RuntimeClassConstructor,
                IntArgs: 1, NoReturn: false, ReturnsValue: false } ||
            call.Op != Op.Call || call.Type != VT.None || call.Aux is not CallInfo
                { Indirect: false, NoReturn: false, Intrinsic: null } info ||
            call.In.Length != 1 || info.Slots.Count != 1 ||
            info.Slots[0] is not { Kind: ArgSlotKind.IntReg, Index: 0 } ||
            !DispatchReturnLanes(call, ReturnKind.Void) ||
            _uses.TryGetValue(call, out List<Node>? users) && users.Any(n => !n.Dead && n.Op != Op.Proj))
            return false;

        // Deliberately no Eval/Value probing: rejected callers must leave their
        // original metadata/native expression and diagnostics untouched. A direct
        // TypeInfo slot is non-null and identifies one exact runtime type; object
        // headers, System.Type values, arbitrary pointers and inferred annotations
        // do not establish that contract.
        Node klass = call.In[0];
        if (klass is not { Op: Op.SlotValue, Type: VT.I64 } || klass.In.Length != 0) return false;
        TypeSig? target = _p.Defaults.Slots.TryGetValue(klass.UImm, out TypeDef? known) ? known.Sig :
            _m.ResolveUsageSlot(klass.UImm) is { Kind: UsageKind.TypeInfo, Type: { } named } ? named : null;
        if (target == null || !ClosedRuntimeClassType(target) ||
            !PointerAggregateScalars.Nameable(target, _method.DeclaringType) ||
            RuntimeClassConstructorMethod() is not { } method) return false;

        var token = new HTypeExpr(HTypeOp.TypeToken, target, null) { Type = method.Parameters[0].Type };
        var effect = new HCall { Method = method, Arguments = [token], Type = method.ReturnType };
        // Explicit at the original call, even for BeforeFieldInit types and even
        // without a following static access. Do not use a lazy result expression
        // or the metadata/ClassInit removal path.
        Emit(new HEval(effect), call.Addr);
        _h.Notes.Add($"explicit runtime class constructor for {target.DisplayName} retained at 0x{call.Addr:X}");
        return true;
    }

    private static bool ClosedRuntimeClassType(TypeSig type, int depth = 0)
    {
        if (depth > 16 || type.ContainsGenericParameter) return false;
        return type switch
        {
            PrimitiveSig p => p.Element is not (Il2CppTypeEnum.Void or Il2CppTypeEnum.TypedByRef),
            TypeDefSig d => d.Definition.GenericParameters.Length == 0,
            GenericInstSig g => g.Arguments.Length != 0 &&
                g.Arguments.Length == g.Definition.GenericParameters.Length &&
                g.Arguments.All(a => ClosedRuntimeClassType(a, depth + 1)),
            _ => false
        };
    }

    private MethodDef? RuntimeClassConstructorMethod() => FrameworkClassConstructor.MethodFor(_m);
}
