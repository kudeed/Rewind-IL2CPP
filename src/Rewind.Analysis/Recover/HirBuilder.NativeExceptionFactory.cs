using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitArrayMismatchFactory(Node call, HelperInfo helper, bool tail)
    {
        // The discovery contract proves no inputs, one allocated object, and its
        // default constructor. Unknown physical result lanes remain explicit until
        // this caller gate; an ABI name must never erase a live native result.
        if (tail || helper is not { Kind: HelperKind.GetArrayTypeMismatchException,
                IntArgs: 0, NoReturn: false, ReturnsValue: true, ArrayMismatchFactoryCallerProof: true } ||
            call.Op != Op.Call || call.Aux is not CallInfo
                { Indirect: false, NoReturn: false, Intrinsic: null } info ||
            call.In.Length != 0 || info.Slots.Count != 0 ||
            !DispatchReturnLanes(call, ReturnKind.Integer) ||
            _uses.TryGetValue(call, out List<Node>? users) && users.Any(n => !n.Dead && n.Op != Op.Proj))
            return false;

        TypeDef? type = _m.FindType("System.ArrayTypeMismatchException");
        if (type == null || type.Assembly.Name is not ("mscorlib" or "System.Private.CoreLib") ||
            type.IsInterface || type.IsValueType || type.GenericParameters.Length != 0 ||
            (type.Flags & 7) != 1 || (type.Flags & 0x80) != 0) return false;
        MethodDef[] constructors = type.Methods.Where(m => m.Name == ".ctor" &&
            ReferenceEquals(m.DeclaringType, type) && !m.IsStatic && !m.IsVirtual && !m.IsAbstract &&
            (m.Flags & 7) == 6 && m.GenericParameters.Length == 0 && m.Parameters.Length == 0 &&
            m.ReturnType is PrimitiveSig { Element: Il2CppTypeEnum.Void }).ToArray();
        if (constructors.Length != 1) return false;

        var value = new HNewObject { Constructor = constructors[0], Arguments = [],
            DeclaringType = type.Sig, Type = type.Sig };
        // Materialize at the native factory instruction, even for one consumer.
        // A following effect or throwing operation must not precede allocation or
        // the constructor simply because the object is used only later.
        HVar held = Temp(type.Sig, VT.I64);
        Emit(new HAssign(new HLocal(held) { Type = type.Sig }, value), call.Addr);
        foreach (Node projection in Projections(call).Values)
            if (!projection.Dead && projection.Imm == CallResult.IntReturn && IsUsed(projection))
                _sem[projection] = new SVal(new HLocal(held) { Type = type.Sig });
        return true;
    }
}
