using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record ClosedIncomingInterfaceArgument(TypeSig Type, Func<bool> Current);
    private sealed class ClosedIncomingInterfaceUse
    {
        internal readonly HashSet<ClosedIncomingInterfaceArgument> Arguments = [];
        internal readonly HashSet<HField> Fields = [];
    }

    private readonly Dictionary<HArg, ClosedIncomingInterfaceArgument> _closedIncomingInterfaceArguments = [];
    private ClosedIncomingInterfaceUse? _closedIncomingInterfaceUse;

    // BindParameters uses the instantiated ABI, while MethodDef retains its original
    // open signature. Recover a closed type only from that same original argument;
    // an HArg.Type annotation or same-position foreign !0 is not its provenance.
    private TypeSig? DispatchIncomingArgumentType(HArg argument)
    {
        TypeSig? declaration = argument.Index == -1 ? (_method.IsStatic ? null : _method.DeclaringType.Sig)
            : argument.Index >= 0 && argument.Index < _method.Parameters.Length
                ? _method.Parameters[argument.Index].Type : null;
        if (declaration == null || argument.Type == null || SameDispatchType(declaration, argument.Type))
            return declaration;
        if (!_closedIncomingInterfaceArguments.TryGetValue(argument, out var proof))
        {
            if (_closedIncomingInterfaceUse == null || !_building || _peeking != 0 ||
                CaptureClosedIncomingInterfaceArgument(argument) is not { } captured) return null;
            proof = captured;
            _closedIncomingInterfaceArguments.Add(argument, proof);
        }
        if (!proof.Current()) return null;
        _closedIncomingInterfaceUse?.Arguments.Add(proof);
        return proof.Type;
    }

    private ClosedIncomingInterfaceArgument? CaptureClosedIncomingInterfaceArgument(HArg argument)
    {
        // This extension is for a closed class instantiation, not a method generic,
        // a fully shared runtime argument or a reconstruction of an aggregate lane.
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64) || !_abi.Known ||
            _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
            _l.MethodArguments.Length != 0 || _method.GenericParameters.Length != 0 ||
            _method.IsGenericDefinition || _l.ClassArguments.Length == 0 ||
            _method.Index < 0 || _method.Index >= _m.Methods.Length ||
            !ReferenceEquals(_m.Methods[_method.Index], _method) ||
            _method.DeclaringType.Methods.Count(m => ReferenceEquals(m, _method)) != 1)
            return null;
        TypeDef owner = _method.DeclaringType;
        TypeSig[] classArguments = _l.ClassArguments, argumentValues = [.. classArguments];
        if (classArguments.Length != owner.GenericParameters.Length) return null;
        TypeSig closedOwner = _m.Sigs.GenericInst(owner, classArguments);
        TypeSig? Declared()
        {
            if (!ClosedInterfaceDispatchContract.InflateMember(_m, owner, closedOwner,
                    closedOwner, false, out _)) return null;
            if (argument.Index == -1) return _method.IsStatic ? null : closedOwner;
            if (argument.Index < 0 || argument.Index >= _method.Parameters.Length ||
                _method.Parameters[argument.Index].Position != argument.Index) return null;
            return ClosedInterfaceDispatchContract.InflateMember(_m, owner, closedOwner,
                _method.Parameters[argument.Index].Type, false, out TypeSig type) ? type : null;
        }
        if (Declared() is not { } expected || !ReferenceEquals(argument.Type, expected)) return null;
        AbiParam[] matches = _abi.Params.Where(p => argument.Index == -1
            ? p.Role == ParamRole.This : p.Role == ParamRole.Argument && p.ArgumentIndex == argument.Index).ToArray();
        if (matches.Length != 1 || matches[0] is not
            { Pass: PassKind.Integer, Count: 1, IsDouble: false, Position: >= 0 and <= 7,
                Size: 1 or 2 or 4 or 8, Type: { } abiType } parameter ||
            !ReferenceEquals(abiType, expected) ||
            argument.Index == -1 && (parameter.Size != 8 || parameter.ArgumentIndex != -1) ||
            !_fn.Params.TryGetValue(parameter.Position, out Node? incoming) ||
            incoming is not { Op: Op.Param, Dead: false, Type: VT.I64, In.Length: 0, Aux: null } ||
            incoming.Imm != parameter.Position ||
            _fn.Params.Values.Count(n => ReferenceEquals(n, incoming)) != 1 ||
            !_sem.TryGetValue(incoming, out Sem? meaning)) return null;

        bool BoundArgument() => _sem.TryGetValue(incoming, out Sem? current) && ReferenceEquals(current, meaning) &&
            (meaning is SVal value && ReferenceEquals(value.Expr, argument) &&
                !(argument.Index == -1 && owner.IsValueType) ||
             meaning is SRef reference && argument.Index == -1 && owner.IsValueType &&
                ReferenceEquals(reference.Location, argument) && ReferenceEquals(reference.Type, expected));
        if (!BoundArgument()) return null;

        MethodDef method = _method;
        int methodIndex = method.Index, argumentIndex = argument.Index, ownerIndex = owner.Index;
        uint methodToken = method.Token, ownerToken = owner.Token, ownerFlags = owner.Flags;
        ushort methodFlags = method.Flags, methodImplFlags = method.ImplFlags;
        TypeSig methodReturn = method.ReturnType, abiReturn = _abi.ReturnType;
        ReturnKind returnKind = _abi.Return;
        int returnSize = _abi.ReturnSize, returnCount = _abi.ReturnCount;
        bool returnDouble = _abi.ReturnIsDouble;
        bool valueType = owner.IsValueType, enumType = owner.IsEnum, byRefLike = owner.IsByRefLike;
        GenericParam[] variables = owner.GenericParameters, variableValues = [.. variables];
        var variableState = variables.Select(v => (v.Index, v.Position, v.Flags, v.OwnerType, v.OwnerMethod, v.IsMethodParameter)).ToArray();
        ParamDef[] parameters = method.Parameters, parameterValues = [.. parameters];
        var parameterState = parameters.Select(p => (p.Position, p.Attrs, p.Type)).ToArray();
        List<AbiParam> abiParameters = _abi.Params;
        AbiParam[] abiValues = [.. abiParameters];
        Node[] inputContainer = incoming.In;
        Block? incomingBlock = incoming.Block;
        ulong incomingAddress = incoming.Addr;

        bool Current() => ReferenceEquals(_l.Method, method) && ReferenceEquals(_l.Function, _fn) &&
            ReferenceEquals(_l.Abi, _abi) && ReferenceEquals(_method, method) &&
            method.Index == methodIndex && method.Token == methodToken && method.Flags == methodFlags &&
            method.ImplFlags == methodImplFlags && ReferenceEquals(method.ReturnType, methodReturn) &&
            method.GenericParameters.Length == 0 && ReferenceEquals(_fn.Regs, RegisterModel.Arm64) &&
            ReferenceEquals(method.DeclaringType, owner) && methodIndex >= 0 && methodIndex < _m.Methods.Length &&
            ReferenceEquals(_m.Methods[methodIndex], method) && owner.Methods.Count(m => ReferenceEquals(m, method)) == 1 &&
            owner.Index == ownerIndex && owner.Token == ownerToken && owner.Flags == ownerFlags &&
            owner.IsValueType == valueType && owner.IsEnum == enumType && owner.IsByRefLike == byRefLike &&
            ReferenceEquals(owner.GenericParameters, variables) && variables.SequenceEqual(variableValues) &&
            variables.Select(v => (v.Index, v.Position, v.Flags, v.OwnerType, v.OwnerMethod, v.IsMethodParameter)).SequenceEqual(variableState) &&
            ReferenceEquals(_l.ClassArguments, classArguments) && classArguments.SequenceEqual(argumentValues) &&
            _l.MethodArguments.Length == 0 && ReferenceEquals(method.Parameters, parameters) &&
            parameters.SequenceEqual(parameterValues) &&
            parameters.Select(p => (p.Position, p.Attrs, p.Type)).SequenceEqual(parameterState) &&
            argument.Index == argumentIndex && ReferenceEquals(argument.Type, expected) &&
            _abi.Known && !_abi.UsesFullySharedRuntime && !_abi.UsesFullySharedReturnBuffer &&
            ReferenceEquals(_abi.ReturnType, abiReturn) && _abi.Return == returnKind &&
            _abi.ReturnSize == returnSize && _abi.ReturnCount == returnCount && _abi.ReturnIsDouble == returnDouble &&
            ReferenceEquals(_abi.Params, abiParameters) && abiParameters.Count == abiValues.Length &&
            abiParameters.Zip(abiValues).All(p => ReferenceEquals(p.First, p.Second)) &&
            _fn.Params.TryGetValue(parameter.Position, out Node? current) && ReferenceEquals(current, incoming) &&
            _fn.Params.Values.Count(n => ReferenceEquals(n, incoming)) == 1 &&
            incoming is { Op: Op.Param, Dead: false, Type: VT.I64, Aux: null } &&
            incoming.Imm == parameter.Position && ReferenceEquals(incoming.In, inputContainer) && incoming.In.Length == 0 &&
            ReferenceEquals(incoming.Block, incomingBlock) && incoming.Addr == incomingAddress &&
            BoundArgument() && ReferenceEquals(Declared(), expected);
        return Current() ? new(expected, Current) : null;
    }

    private bool BindClosedIncomingInterfaceArguments(ClosedInterfaceDispatchContract? binding)
    {
        if (_closedIncomingInterfaceUse is not { Arguments.Count: > 0 } use) return true;
        if (binding == null) return false;
        var arguments = use.Arguments.ToArray();
        var fields = new List<Func<bool>>();
        foreach (HField expression in use.Fields)
        {
            FieldDef field = expression.Field;
            TypeDef owner = field.DeclaringType;
            TypeSig? declared = expression.DeclaringType, type = expression.Type, objectType = expression.Object?.Type;
            HExpr? instance = expression.Object;
            HVar? variable = (instance as HLocal)?.Variable;
            TypeSig raw = field.Type;
            int index = field.Index, offset = field.Offset;
            uint token = field.Token, flags = owner.Flags;
            ushort attrs = field.Attrs;
            bool valueType = owner.IsValueType;
            FieldDef[] ownerFields = owner.Fields, ownerFieldValues = [.. ownerFields];
            var ownerSizes = owner.Sizes;
            fields.Add(() => ReferenceEquals(expression.Field, field) && ReferenceEquals(expression.DeclaringType, declared) &&
                ReferenceEquals(expression.Type, type) && ReferenceEquals(expression.Object, instance) &&
                ReferenceEquals(expression.Object?.Type, objectType) &&
                (variable == null || instance is HLocal local && ReferenceEquals(local.Variable, variable)) &&
                field.Index == index && field.Offset == offset && field.Token == token && field.Attrs == attrs &&
                ReferenceEquals(field.Type, raw) && ReferenceEquals(field.DeclaringType, owner) &&
                owner.Flags == flags && owner.IsValueType == valueType &&
                ReferenceEquals(owner.Fields, ownerFields) && ownerFields.SequenceEqual(ownerFieldValues) &&
                Equals(owner.Sizes, ownerSizes) &&
                owner.Fields.Count(f => ReferenceEquals(f, field)) == 1 &&
                index >= 0 && index < _m.Fields.Length && ReferenceEquals(_m.Fields[index], field) &&
                ReferenceEquals(ExactDispatchFieldType(expression, 0), type));
        }
        bool Current()
        {
            ClosedIncomingInterfaceUse? previous = _closedIncomingInterfaceUse;
            _closedIncomingInterfaceUse = null; // Revalidate only; never acquire a new dependency here.
            try { return arguments.All(a => a.Current()) && fields.All(current => current()); }
            finally { _closedIncomingInterfaceUse = previous; }
        }
        return binding.BindIncomingArgument(Current);
    }
}
