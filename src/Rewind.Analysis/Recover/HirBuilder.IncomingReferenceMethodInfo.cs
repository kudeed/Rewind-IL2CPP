using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // This is an address-root proof for the existing retained static-store rule.
    // It neither changes MethodAbi.Known nor authorizes an unmanaged store. A
    // bare generic parameter is admitted only through its original reference
    // constraint, independently of shared-code ReferenceParameters annotations.
    private bool IncomingReferenceMethodInfo(Node root)
    {
        int count = _method.Parameters.Length;
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64) || count is < 1 or > 7 ||
            !_method.IsStatic || _method.IsAbstract || _method.ImplFlags != 0 ||
            (_method.Flags & MethodDef.PInvokeImpl) != 0 || !_method.ReturnType.IsVoid ||
            _method.Index < 0 || _method.Index >= _m.Methods.Length ||
            !ReferenceEquals(_m.Methods[_method.Index], _method) ||
            _method.DeclaringType.Methods.Count(m => ReferenceEquals(m, _method)) != 1 ||
            !ArgumentsMatch(_l.ClassArguments, _method.DeclaringType.GenericParameters.Length) ||
            !ArgumentsMatch(_l.MethodArguments, _method.GenericParameters.Length) ||
            _abi is not { Return: ReturnKind.Void, ReturnSize: 0, ReturnCount: 1,
                ReturnIsDouble: false, UsesFullySharedRuntime: false, UsesFullySharedReturnBuffer: false } ||
            _abi.ReturnType is not { IsVoid: true } || _abi.ReturnBuffer != null || _abi.This != null ||
            _abi.Params.Count != count + 1) return false;

        // Locate the actual ABI role, then prove the entire all-reference argument
        // prefix. A value-type, stack, split, FP or hidden argument cannot change
        // the MethodInfo position behind this proof.
        AbiParam[] metadata = _abi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (metadata is not [{ ArgumentIndex: -1, Type: null, Pass: PassKind.Integer,
                Size: 8, Count: 1, IsDouble: false } info] ||
            info.Position != count || info.Position >= _fn.Regs.IntArgs.Length ||
            !IncomingRegister(info.Position, root)) return false;

        var positions = new HashSet<int> { info.Position };
        for (int i = 0; i < count; i++)
        {
            ParamDef declaration = _method.Parameters[i];
            AbiParam[] arguments = _abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == i).ToArray();
            if (declaration.Position != i || !OwnReferenceSignature(declaration.Type) ||
                !ReferenceConstrainedStaticLayout.Reference(declaration.Type) ||
                arguments is not [{ Pass: PassKind.Integer, Size: 8, Count: 1, IsDouble: false } argument] ||
                argument.Position != i || !positions.Add(argument.Position)) return false;
            TypeSig type = _m.Sigs.Substitute(declaration.Type, _l.ClassArguments, _l.MethodArguments);
            if (!OwnReferenceSignature(type) || !ReferenceConstrainedStaticLayout.Reference(type) ||
                argument.Type == null || argument.Type.Key != type.Key ||
                !_fn.Params.TryGetValue(_fn.Regs.IntArgs[argument.Position], out Node? native) ||
                !IncomingRegister(argument.Position, native) ||
                !_sem.TryGetValue(native, out Sem? value) ||
                value is not SVal { Expr: HArg { Type: { } actual } managed } ||
                managed.Index != i || actual.Key != type.Key) return false;
        }
        return positions.Count == count + 1;
    }

    private bool IncomingRegister(int position, Node node) =>
        position >= 0 && position < _fn.Regs.IntArgs.Length &&
        node is { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } &&
        node.Imm == _fn.Regs.IntArgs[position] &&
        _fn.Params.TryGetValue(_fn.Regs.IntArgs[position], out Node? parameter) && ReferenceEquals(parameter, node) &&
        _fn.Params.Values.Count(value => ReferenceEquals(value, node)) == 1;

    private bool OwnReferenceSignature(TypeSig signature)
    {
        var seen = new HashSet<TypeSig>();
        bool Visit(TypeSig type, int depth)
        {
            if (depth >= 16 || !ParametricReferenceFieldLayout.Signature(type)) return false;
            if (!seen.Add(type)) return true;
            if (type is GenericParamSig generic)
            {
                GenericParam p = generic.Parameter;
                GenericParam[] parameters = p.IsMethodParameter ? _method.GenericParameters : _method.DeclaringType.GenericParameters;
                if (!ReferenceEquals(type, _m.Sigs.GenericParam(p)) || p.Position < 0 || p.Position >= parameters.Length ||
                    !ReferenceEquals(parameters[p.Position], p) ||
                    (p.IsMethodParameter ? !ReferenceEquals(p.OwnerMethod, _method) || p.OwnerType != null :
                        !ReferenceEquals(p.OwnerType, _method.DeclaringType) || p.OwnerMethod != null)) return false;
                return p.Constraints.All(t => Visit(t, depth + 1));
            }
            if (type is GenericInstSig instance) return instance.Arguments.All(t => Visit(t, depth + 1));
            return type.ElementType == null || Visit(type.ElementType, depth + 1);
        }
        return Visit(signature, 0);
    }
}
