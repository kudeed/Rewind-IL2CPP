using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Forward one original managed byref without reading or copying its pointee.
    /// Native register allocation is represented by the original SSA Param identity;
    /// the caller ABI, rather than a fixed register number, identifies that argument.
    /// </summary>
    private bool DispatchForwardedByRefArgument(Node call, Node argument, AbiParam parameter,
        ClosedInterfaceDispatchContract binding)
    {
        if (parameter is not { Role: ParamRole.Argument, Pass: PassKind.Integer, Count: 1,
                Size: 8, IsDouble: false, Type: ByRefSig { ElementType: { } held } expected } ||
            parameter.ArgumentIndex < 0 || parameter.ArgumentIndex >= binding.ParameterTypes.Length ||
            !ReferenceEquals(expected, binding.ParameterTypes[parameter.ArgumentIndex]) ||
            !ClosedInterfaceDispatchContract.IsClosedByRefElement(_m, held) ||
            Peek(argument) is not SRef { Location: HDeref { Pointer: HArg source } location } semantic ||
            source.Index < 0 || source.Index >= _method.Parameters.Length ||
            _method.IsGenericDefinition || _l.MethodArguments.Length != 0)
            return false;

        ParamDef original = _method.Parameters[source.Index];
        AbiParam[] incoming = _abi.Params.Where(p => p.Role == ParamRole.Argument &&
            p.ArgumentIndex == source.Index).ToArray();
        if (incoming.Length != 1) return false;
        AbiParam incomingAbi = incoming[0];
        TypeSig owner = _l.ClassArguments.Length == 0 ? _method.DeclaringType.Sig
            : _m.Sigs.GenericInst(_method.DeclaringType, _l.ClassArguments);

        bool Current()
        {
            if (!_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
                incomingAbi is not { Pass: PassKind.Integer, Count: 1, Size: 8, IsDouble: false } ||
                !_abi.Params.Contains(incomingAbi) || !ReferenceEquals(incomingAbi.Type, expected) ||
                source.Index < 0 || source.Index >= _method.Parameters.Length ||
                !ReferenceEquals(_method.Parameters[source.Index], original) || original.Position != source.Index ||
                !ClosedInterfaceDispatchContract.InflateParameter(_m, _method.DeclaringType, owner,
                    original, out TypeSig currentType) || !ReferenceEquals(currentType, expected) ||
                !ReferenceEquals(source.Type, expected) || !ReferenceEquals(location.Type, held) ||
                !ReferenceEquals(location.Pointer, source) || !ReferenceEquals(semantic.Location, location) ||
                !ReferenceEquals(semantic.Type, held) ||
                !_sem.TryGetValue(argument, out Sem? current) || !ReferenceEquals(current, semantic) ||
                !UnwrittenInterfaceArgument(source) ||
                !ReferenceEquals(RetainedInterfaceSearchProof.Argument(call, parameter.Position), argument) ||
                argument is not { Dead: false, Op: Op.Param, Type: VT.I64, In.Length: 0, Aux: null, Block: null })
                return false;

            Node? native;
            long identity;
            if (_fn.Regs.IsStackPosition(incomingAbi.Position))
            {
                int offset = _fn.Regs.StackOffsetOf(incomingAbi.Position);
                if (!_fn.StackParams.TryGetValue(offset, out native)) return false;
                identity = Function.StackParamBase + offset;
            }
            else
            {
                int register = _fn.Regs.IntRegisterOf(incomingAbi.Position);
                if (register < 0 || register >= _fn.Regs.IntArgs.Length ||
                    !_fn.Params.TryGetValue(_fn.Regs.IntArgs[register], out native)) return false;
                identity = _fn.Regs.IntArgs[register];
            }
            return ReferenceEquals(native, argument) && argument.Imm == identity &&
                _fn.Params.Values.Concat(_fn.StackParams.Values).Count(n => ReferenceEquals(n, argument)) == 1 &&
                !_fn.Blocks.Any(b => b.Phis.Contains(argument) || b.Nodes.Contains(argument));
        }

        // Search-collapse and snapshot witnesses must still see the original caller
        // parameter, semantic dereference, metadata and ABI after this builder finishes.
        return binding.BindForwardedByRefArgument(Current);
    }
}
