using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool TryEmitRuntimeConstrainedCall(Node call, bool tail)
    {
        if (call.Aux is not CallInfo { Indirect: false } info ||
            Arm64RuntimeConstrainedCallContract.At(_p, info.Target) is not { } contract) return false;
        return TryEmitConstrainedInterfaceVoidCall(call, tail, contract);
    }

    private bool TryEmitConstrainedInterfaceVoidCall(Node call, bool tail,
        Arm64RuntimeConstrainedCallContract.Contract bridge)
    {
        // The first caller contract is intentionally small: an abstract, nongeneric interface's void()
        // member on an actual ref T argument, with T's own explicit reference and interface constraints.
        // ReferenceTypeConstraint proves the native value-type bit is clear. An abstract interface contract
        // alone does not prove MethodInfo.klass == T: default/inherited implementations may use another owner.
        // Only that direct-owner value branch runs T's cctor; value/unknown T must stay in native lowering
        // until its actual owner, boxing and initialization paths are proved. No cctor is synthesized here.
        if (tail || call is not { Op: Op.Call, Type: VT.None, Dead: false,
                Aux: CallInfo { Indirect: false, NoReturn: false, Intrinsic: null } info } ||
            info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
            info.Slots.Any(s => s.Kind == ArgSlotKind.Target) ||
            bridge.Address != info.Target ||
            !DispatchReturnLanes(call, ReturnKind.Void) ||
            _uses.TryGetValue(call, out List<Node>? users) && users.Any(n => !n.Dead && n.Op != Op.Proj))
            return false;

        var inputs = new Node[6];
        for (int register = 0; register < inputs.Length; register++)
        {
            if (Input(call, ArgSlotKind.IntReg, register) is not { Type: VT.I64, Dead: false } input)
                return false;
            inputs[register] = input;
        }
        if (inputs[4] is not { Op: Op.Const, In.Length: 0, UImm: 0 } ||
            inputs[5] is not { Op: Op.Const, In.Length: 0, UImm: 0 } ||
            Peek(inputs[1]) is not SConstrained { On: GenericParamSig on, Contract: { } contract } descriptor ||
            Peek(inputs[0]) is not SKlass { Type: var klass } || !SameDispatchType(klass, on) ||
            descriptor.EncodedMethod == 0 || contract.ClassArguments.Length != 0 || contract.MethodArguments.Length != 0)
            return false;

        MethodDef method = contract.Method;
        TypeDef owner = method.DeclaringType;
        if (!owner.IsInterface || owner.GenericParameters.Length != 0 ||
            !method.IsAbstract || !method.IsVirtual || method.IsStatic || method.GenericParameters.Length != 0 ||
            method.Parameters.Length != 0 || !method.ReturnType.IsVoid || method.Slot == MethodDef.InvalidSlot ||
            !owner.Methods.Contains(method) || !IsAccessible(method) ||
            !ConstrainedOwnParameter(on.Parameter) ||
            (on.Parameter.Flags & (GenericParam.ReferenceTypeConstraint | GenericParam.NotNullableValueTypeConstraint))
                != GenericParam.ReferenceTypeConstraint ||
            !on.Parameter.Constraints.Any(t => t is TypeDefSig d && ReferenceEquals(d.Definition, owner)) ||
            ConstrainedParameterLocation(inputs[3], on) is not { } location)
            return false;

        MethodAbi interfaceAbi = _p.Abi.For(method, [], []);
        if (!interfaceAbi.Known || interfaceAbi.Return != ReturnKind.Void ||
            !ConstrainedUnusedInput(inputs[2], on, [], 0)) return false;
        var consumed = new HashSet<Node>(inputs);
        foreach (Node extra in call.In)
            if (!consumed.Contains(extra) && !RetainedSnapshot(extra, []) &&
                !UntakenSpeculativeStackInput(call, extra, interfaceAbi, provedDirectRegisterOnly: true))
                return false;

        var invocation = new HEval(new HCall
        {
            Method = method, This = location, Virtual = true, Constrained = on, Type = method.ReturnType,
        });
        Emit(invocation, call.Addr);
        _h.Notes.Add($"runtime constrained interface call {method.FullName} at 0x{call.Addr:X}; explicit reference constraint");
        return true;
    }

    private bool ConstrainedOwnParameter(GenericParam parameter)
    {
        if (OwnParameters == null || !OwnParameters.Contains(parameter) || parameter.Position < 0) return false;
        GenericParam[] parameters;
        if (parameter.IsMethodParameter)
        {
            if (!ReferenceEquals(parameter.OwnerMethod, _method) || parameter.OwnerType != null) return false;
            parameters = _method.GenericParameters;
        }
        else
        {
            if (!ReferenceEquals(parameter.OwnerType, _method.DeclaringType) || parameter.OwnerMethod != null) return false;
            parameters = _method.DeclaringType.GenericParameters;
        }
        return parameter.Position < parameters.Length && ReferenceEquals(parameters[parameter.Position], parameter);
    }

    private HExpr? ConstrainedParameterLocation(Node native, TypeSig type)
    {
        // A semantic type annotation is insufficient. Bind exactly the original metadata ref parameter,
        // its ABI register and the existing managed byref expression; no ldflda or new null check is invented.
        if (native.Op != Op.Param || native.Type != VT.I64 ||
            !_sem.TryGetValue(native, out Sem? semantic) ||
            semantic is not SRef { Type: var held,
                Location: HDeref { Pointer: HArg { Index: >= 0 } argument } location } ||
            !SameDispatchType(held, type) || location.Type is not { } locationType || !SameDispatchType(locationType, type) ||
            argument.Index >= _method.Parameters.Length ||
            _method.Parameters[argument.Index].Type is not ByRefSig declared ||
            argument.Type is not ByRefSig actual || !SameDispatchType(actual.ElementType, type) ||
            !SameDispatchType(_m.Sigs.Substitute(declared.ElementType, _l.ClassArguments, _l.MethodArguments), type))
            return null;
        AbiParam[] matches = _abi.Params.Where(p => p.Role == ParamRole.Argument &&
            p.ArgumentIndex == argument.Index).ToArray();
        if (matches is not [var parameter] || parameter.Pass != PassKind.Integer || parameter.Count != 1 ||
            parameter.Size != 8 || parameter.Type is not ByRefSig byRef || !SameDispatchType(byRef.ElementType, type) ||
            _fn.Regs.IsStackPosition(parameter.Position)) return null;
        int register = _fn.Regs.IntRegisterOf(parameter.Position);
        return register >= 0 && register < _fn.Regs.IntArgs.Length &&
            _fn.Params.TryGetValue(_fn.Regs.IntArgs[register], out Node? bound) && ReferenceEquals(bound, native)
            ? location : null;
    }

    private bool ConstrainedUnusedInput(Node node, TypeSig type, HashSet<Node> active, int depth)
    {
        if (depth >= 64 || !active.Add(node)) return false;
        try
        {
            if (_sem.TryGetValue(node, out Sem? semantic) && semantic is SRuntimeSize size &&
                SameDispatchType(size.Type, type)) return true;
            if (_sem.TryGetValue(node, out semantic) && semantic is SRuntimeAllocationExtent extent &&
                SameDispatchType(extent.Type, type)) return true;
            if (RetainedSnapshot(node, [])) return true;
            return (node.Op is Op.Add or Op.Sub or Op.Mul or Op.Shl or Op.And or Op.Or or Op.Xor or Op.ZExt or Op.SExt or Op.Trunc) &&
                node.In.All(n => ConstrainedUnusedInput(n, type, active, depth + 1));
        }
        finally { active.Remove(node); }
    }
}
