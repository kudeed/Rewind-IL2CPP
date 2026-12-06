using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly List<InterfaceFloatingArgumentWitness> _interfaceFloatingArguments = [];

    private sealed class InterfaceFloatingArgumentWitness(Func<bool> semantic, Func<Func<bool>?> seal)
    {
        private bool _sealed;
        private Func<bool>? _dependencies;
        internal bool Current() => semantic() && (!_sealed || _dependencies?.Invoke() == true);
        internal void Complete()
        {
            if (_sealed) return;
            _dependencies = semantic() ? seal() : null;
            _sealed = true;
        }
    }

    private void CompleteInterfaceFloatingArgumentsAfterBuild()
    {
        foreach (InterfaceFloatingArgumentWitness witness in _interfaceFloatingArguments)
            witness.Complete();
    }

    private bool DispatchFloatingArgument(Node call, AbiParam parameter,
        ClosedInterfaceDispatchContract binding, HashSet<Node> consumed)
    {
        if (parameter is not { Role: ParamRole.Argument, Pass: PassKind.Float, Count: 1,
                Position: >= 16 and <= 23, Type: PrimitiveSig expected } ||
            parameter.ArgumentIndex < 0 || parameter.ArgumentIndex >= binding.ParameterTypes.Length ||
            !ReferenceEquals(expected, binding.ParameterTypes[parameter.ArgumentIndex]) ||
            expected.Element is not (Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8) ||
            !ReferenceEquals(expected, _m.Sigs.Primitive(expected.Element)) ||
            parameter.IsDouble != (expected.Element == Il2CppTypeEnum.R8) ||
            parameter.Size != (parameter.IsDouble ? 8 : 4)) return false;
        ArgSlot[] slots = InterfaceRegisterParameters.Slots(parameter).ToArray();
        Node?[] found = slots.Select(slot => InterfaceRegisterParameters.Input(call, slot)).ToArray();
        if (found.Any(n => n is not { Dead: false, Type: VT.I32 })) return false;
        Node[] inputs = found.Select(n => n!).ToArray();
        Sem low = Peek(inputs[0]);
        Sem? high = inputs.Length == 2 ? Peek(inputs[1]) : null;
        HExpr[] roots;
        bool ScalarType(HExpr expression) => expression is HLocal local
            ? ReferenceEquals(local.Variable.Type, expected) &&
                (expression.Type == null || ReferenceEquals(expression.Type, expected))
            : ReferenceEquals(expression.Type, expected);
        if (!parameter.IsDouble && low is SVal single && ScalarType(single.Expr))
            roots = [single.Expr];
        else if (parameter.IsDouble && low is SHalf { High: false } lo &&
            high is SHalf { High: true } hi && ScalarType(lo.Whole) && ScalarType(hi.Whole) &&
            SameValue(lo.Whole, hi.Whole))
            roots = [lo.Whole, hi.Whole];
        else if (low is SVal { Expr: HConst { Value: int } lowBits } &&
            inputs[0] is { Op: Op.Const, Type: VT.I32 } &&
            ReferenceEquals(lowBits.Type, _int) &&
            (!parameter.IsDouble || high is SVal { Expr: HConst { Value: int, Type: { } highType } } &&
                ReferenceEquals(highType, _int) && inputs[1] is { Op: Op.Const, Type: VT.I32 }))
            roots = parameter.IsDouble ? [lowBits, ((SVal)high!).Expr] : [lowBits];
        else return false;

        var locals = new HashSet<HVar>();
        Func<bool>? expression = CaptureFloatingArgumentExpressions(roots, false, locals);
        if (expression == null) return false;
        bool SemanticCurrent()
        {
            if (!expression() || parameter.ArgumentIndex >= binding.ParameterTypes.Length ||
                !ReferenceEquals(binding.ParameterTypes[parameter.ArgumentIndex], expected)) return false;
            for (int i = 0; i < inputs.Length; i++)
                if (inputs[i] is not { Dead: false, Type: VT.I32 } ||
                    !ReferenceEquals(InterfaceRegisterParameters.Input(call, slots[i]), inputs[i]) ||
                    !_sem.TryGetValue(inputs[i], out Sem? current) ||
                    !ReferenceEquals(current, i == 0 ? low : high)) return false;
            return low switch
            {
                SVal value => ReferenceEquals(value.Expr, roots[0]) &&
                    (high == null || high is SVal upper && ReferenceEquals(upper.Expr, roots[1])),
                SHalf lower => !lower.High && ReferenceEquals(lower.Whole, roots[0]) &&
                    high is SHalf upper && upper.High && ReferenceEquals(upper.Whole, roots[1]) &&
                    SameValue(lower.Whole, upper.Whole),
                _ => false,
            };
        }

        // Phi copies and ordinary local coalescing have finished at the Build boundary.
        // Freeze only definitions on this argument's dependency graph at that boundary;
        // unrelated statements may be appended without invalidating the proof.
        var witness = new InterfaceFloatingArgumentWitness(SemanticCurrent,
            () => CaptureFloatingArgumentDefinitions(locals));
        if (!binding.BindFloatingArgument(witness.Current)) return false;
        _interfaceFloatingArguments.Add(witness);
        consumed.UnionWith(inputs);
        return true;
    }

    private Func<bool>? CaptureFloatingArgumentDefinitions(HashSet<HVar> roots)
    {
        var locals = new HashSet<HVar>(roots);
        var captured = new HashSet<HVar>();
        var owners = new HashSet<HBlock>();
        var checks = new List<Func<bool>>();
        HAssign[] Writes(HVar variable) => _h.Blocks.SelectMany(b => b.Statements)
            .OfType<HAssign>().Where(a => a.Target is HLocal l && ReferenceEquals(l.Variable, variable)).ToArray();
        while (locals.FirstOrDefault(v => !captured.Contains(v)) is { } variable)
        {
            if (captured.Count >= 128 || !_h.Locals.Contains(variable) || variable.AddressTaken) return null;
            captured.Add(variable);
            HAssign[] writes = Writes(variable);
            if (writes.Length == 0) return null;
            TypeSig type = variable.Type;
            checks.Add(() => _h.Locals.Contains(variable) && !variable.AddressTaken &&
                ReferenceEquals(variable.Type, type) && Writes(variable).SequenceEqual(writes));
            foreach (HAssign write in writes)
            {
                HBlock[] matches = _h.Blocks.Where(b => b.Statements.Contains(write)).ToArray();
                if (matches.Length != 1) return null;
                HBlock owner = matches[0]; owners.Add(owner);
                HExpr target = write.Target, value = write.Value;
                ulong address = write.Address;
                Func<bool>? shape = CaptureFloatingArgumentExpressions([target, value], true, locals);
                if (shape == null) return null;
                checks.Add(() => _h.Blocks.Contains(owner) && owner.Statements.Contains(write) &&
                    ReferenceEquals(write.Target, target) && ReferenceEquals(write.Value, value) &&
                    write.Address == address && shape());
            }
        }
        // Freeze the relative order of dependency definitions and observable reads,
        // calls, writes and control boundaries, not the entire Statements array.
        // Pure unrelated statements can be inserted without moving a dependency
        // across an effect; HIR-only scope/order changes cannot borrow the native epoch.
        foreach (HBlock owner in owners)
        {
            int scope = owner.Scope;
            HStmt[] anchors = owner.Statements.Where(OrderAnchor).ToArray();
            checks.Add(() => _h.Blocks.Contains(owner) && owner.Scope == scope &&
                owner.Statements.Where(OrderAnchor).SequenceEqual(anchors));
        }
        bool OrderAnchor(HStmt statement) => statement switch
        {
            HAssign assign => assign.Target is not HLocal local || locals.Contains(local.Variable) ||
                !FloatingArgumentOrderIgnorableValue(assign.Value),
            HEval evaluate => !FloatingArgumentOrderIgnorableValue(evaluate.Expression),
            _ => true,
        };
        return checks.All(check => check()) ? () => checks.All(check => check()) : null;
    }

    // IsPure is the builder's expression-materialization contract. It intentionally
    // includes field/dereference/array reads and is not a no-read/no-throw contract.
    // This local order proof may ignore only total value expressions. In particular
    // every read, call, checked operation and unknown expression remains an anchor.
    private static bool FloatingArgumentOrderIgnorableValue(HExpr expression)
    {
        var seen = new HashSet<HExpr>();
        var safe = new HashSet<HExpr>();
        bool Value(HExpr node)
        {
            if (safe.Contains(node)) return true;
            if (seen.Count >= 512 || !seen.Add(node)) return false;
            bool result = node switch
            {
                HConst constant => constant.Value is null or bool or char or sbyte or byte or short or ushort or
                    int or uint or long or ulong or float or double,
                HArg or HLocal => true,
                HUnary unary => (unary.Op is HUnaryOp.Neg or HUnaryOp.Not or HUnaryOp.LogicalNot) &&
                    Value(unary.Operand),
                HBinary binary => (binary.Op is HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or
                    HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor or HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn ||
                    binary.Op == HBinaryOp.Div && binary.Type is PrimitiveSig
                        { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 } &&
                        binary.Left.Type is PrimitiveSig { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 } &&
                        binary.Right.Type is PrimitiveSig { Element: Il2CppTypeEnum.R4 or Il2CppTypeEnum.R8 }) &&
                    Value(binary.Left) && Value(binary.Right),
                HConv convert => (convert.Kind is HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                    HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.R4 or HConvKind.R8 or
                    HConvKind.RUn or HConvKind.I or HConvKind.U) && Value(convert.Operand),
                HCompare compare => (compare.Op is HCompareOp.Eq or HCompareOp.Ne or HCompareOp.Lt or HCompareOp.Le or
                    HCompareOp.Gt or HCompareOp.Ge or HCompareOp.LtUn or HCompareOp.LeUn or HCompareOp.GtUn or HCompareOp.GeUn) &&
                    Value(compare.Left) && Value(compare.Right),
                HSelect select => Value(select.Condition) && Value(select.WhenTrue) && Value(select.WhenFalse),
                _ => false,
            };
            if (result) safe.Add(node);
            return result;
        }
        return Value(expression);
    }

    private Func<bool>? CaptureFloatingArgumentNativeParameter(AbiParam parameter)
    {
        var checks = new List<Func<bool>>();
        bool Capture(Dictionary<int, Node> table, int key, long identity, VT type)
        {
            if (!table.TryGetValue(key, out Node? node) ||
                node is not { Dead: false, Op: Op.Param, In.Length: 0, Aux: null, Block: null } ||
                node.Type != type || node.Imm != identity) return false;
            checks.Add(() => table.TryGetValue(key, out Node? current) && ReferenceEquals(current, node) &&
                node is { Dead: false, Op: Op.Param, In.Length: 0, Aux: null, Block: null } &&
                node.Type == type && node.Imm == identity &&
                _fn.Params.Values.Concat(_fn.StackParams.Values).Count(n => ReferenceEquals(n, node)) == 1 &&
                !_fn.Blocks.Any(b => b.Nodes.Contains(node) || b.Phis.Contains(node)));
            return true;
        }
        if (_fn.Regs.IsStackPosition(parameter.Position))
        {
            int offset = _fn.Regs.StackOffsetOf(parameter.Position);
            if (!Capture(_fn.StackParams, offset, Function.StackParamBase + offset, VT.I64)) return null;
        }
        else if (parameter.Pass == PassKind.Float && parameter.Position is >= 16 and <= 23)
        {
            int register = parameter.Position - 16;
            int low = _fn.Regs.FloatLane(register, 0), high = _fn.Regs.FloatLane(register, 1);
            if (!Capture(_fn.Params, low, low, VT.I32) ||
                parameter.IsDouble && !Capture(_fn.Params, high, high, VT.I32)) return null;
        }
        else if (parameter.Pass == PassKind.Integer && parameter.Position is >= 0 and <= 7)
        {
            int register = _fn.Regs.IntArgs[parameter.Position];
            if (!Capture(_fn.Params, register, register, VT.I64)) return null;
        }
        else return null;
        return checks.All(check => check()) ? () => checks.All(check => check()) : null;
    }

    private Func<bool>? CaptureFloatingArgumentExpressions(IEnumerable<HExpr> roots, bool stored,
        HashSet<HVar> locals)
    {
        var checks = new List<Func<bool>>();
        var seen = new HashSet<HExpr>();
        bool Add(HExpr node)
        {
            if (seen.Contains(node)) return true;
            if (seen.Count >= 512) return false;
            seen.Add(node);
            TypeSig? type = node.Type;
            checks.Add(() => ReferenceEquals(node.Type, type));
            switch (node)
            {
                case HArg arg:
                {
                    int index = arg.Index;
                    AbiParam[] matches = _abi.Params.Where(p => index < 0
                        ? p.Role == ParamRole.This : p.Role == ParamRole.Argument && p.ArgumentIndex == index).ToArray();
                    if (!_abi.Known || _abi.UsesFullySharedRuntime || matches.Length != 1 ||
                        index < -1 || index >= _method.Parameters.Length ||
                        index == -1 && _method.IsStatic || _method.IsGenericDefinition ||
                        _l.MethodArguments.Length != 0) return false;
                    AbiParam incoming = matches[0];
                    Func<bool>? native = CaptureFloatingArgumentNativeParameter(incoming);
                    if (native == null) return false;
                    ParamDef? original = index >= 0 ? _method.Parameters[index] : null;
                    TypeSig owner = _l.ClassArguments.Length == 0 ? _method.DeclaringType.Sig
                        : _m.Sigs.GenericInst(_method.DeclaringType, _l.ClassArguments);
                    checks.Add(() => arg.Index == index && _abi.Params.Contains(incoming) && native() &&
                        _abi.Params.Count(p => index < 0 ? p.Role == ParamRole.This :
                            p.Role == ParamRole.Argument && p.ArgumentIndex == index) == 1 &&
                        (type == null || ReferenceEquals(type, incoming.Type)) &&
                        (original == null ? !_method.IsStatic && ReferenceEquals(incoming.Type, owner) :
                            index < _method.Parameters.Length && ReferenceEquals(_method.Parameters[index], original) &&
                            original.Position == index &&
                            ClosedInterfaceDispatchContract.InflateParameter(_m, _method.DeclaringType, owner,
                                original, out TypeSig actual) && ReferenceEquals(actual, incoming.Type)) &&
                        UnwrittenInterfaceArgument(arg));
                    return true;
                }
                case HLocal local:
                {
                    HVar variable = local.Variable; TypeSig declared = variable.Type;
                    locals.Add(variable);
                    checks.Add(() => ReferenceEquals(local.Variable, variable) && _h.Locals.Contains(variable) &&
                        !variable.AddressTaken && ReferenceEquals(variable.Type, declared) &&
                        (type == null || ReferenceEquals(type, declared)));
                    return true;
                }
                case HConst constant:
                {
                    object? value = constant.Value;
                    checks.Add(() => value switch
                    {
                        float f => constant.Value is float current &&
                            BitConverter.SingleToInt32Bits(f) == BitConverter.SingleToInt32Bits(current),
                        double d => constant.Value is double current &&
                            BitConverter.DoubleToInt64Bits(d) == BitConverter.DoubleToInt64Bits(current),
                        _ => Equals(constant.Value, value),
                    });
                    return true;
                }
                case HBinary binary:
                {
                    HBinaryOp op = binary.Op; HExpr left = binary.Left, right = binary.Right;
                    if (op is not (HBinaryOp.Add or HBinaryOp.Sub or HBinaryOp.Mul or HBinaryOp.Div or
                        HBinaryOp.And or HBinaryOp.Or or HBinaryOp.Xor or HBinaryOp.Shl or HBinaryOp.Shr or HBinaryOp.ShrUn) ||
                        op == HBinaryOp.Div && (type == null || !IsFloat(type))) return false;
                    checks.Add(() => binary.Op == op && ReferenceEquals(binary.Left, left) && ReferenceEquals(binary.Right, right));
                    return Add(left) && Add(right);
                }
                case HUnary unary:
                {
                    HUnaryOp op = unary.Op; HExpr operand = unary.Operand;
                    checks.Add(() => unary.Op == op && ReferenceEquals(unary.Operand, operand));
                    return Add(operand);
                }
                case HConv convert:
                {
                    HConvKind kind = convert.Kind; HExpr operand = convert.Operand;
                    if (kind is not (HConvKind.I1 or HConvKind.U1 or HConvKind.I2 or HConvKind.U2 or
                        HConvKind.I4 or HConvKind.U4 or HConvKind.I8 or HConvKind.U8 or HConvKind.R4 or HConvKind.R8 or
                        HConvKind.RUn or HConvKind.I or HConvKind.U)) return false;
                    checks.Add(() => convert.Kind == kind && ReferenceEquals(convert.Operand, operand));
                    return Add(operand);
                }
                case HCompare comparison:
                {
                    HCompareOp op = comparison.Op; HExpr left = comparison.Left, right = comparison.Right;
                    checks.Add(() => comparison.Op == op && ReferenceEquals(comparison.Left, left) &&
                        ReferenceEquals(comparison.Right, right));
                    return Add(left) && Add(right);
                }
                case HSelect select:
                {
                    HExpr condition = select.Condition, yes = select.WhenTrue, no = select.WhenFalse;
                    checks.Add(() => ReferenceEquals(select.Condition, condition) &&
                        ReferenceEquals(select.WhenTrue, yes) && ReferenceEquals(select.WhenFalse, no));
                    return Add(condition) && Add(yes) && Add(no);
                }
                case HCall call when stored:
                {
                    MethodDef method = call.Method; TypeSig? owner = call.DeclaringType, constrained = call.Constrained;
                    TypeSig returned = method.ReturnType; ushort flags = method.Flags;
                    HExpr? receiver = call.This; HExpr[] arguments = call.Arguments, values = [.. arguments];
                    TypeSig[] generics = call.MethodArguments, types = [.. generics];
                    bool virtualCall = call.Virtual;
                    checks.Add(() => ReferenceEquals(call.Method, method) && ReferenceEquals(method.ReturnType, returned) &&
                        method.Flags == flags && ReferenceEquals(call.DeclaringType, owner) &&
                        ReferenceEquals(call.Constrained, constrained) && ReferenceEquals(call.This, receiver) &&
                        ReferenceEquals(call.Arguments, arguments) && call.Arguments.SequenceEqual(values) &&
                        ReferenceEquals(call.MethodArguments, generics) && call.MethodArguments.SequenceEqual(types) &&
                        call.Virtual == virtualCall);
                    return (receiver == null || Add(receiver)) && values.All(Add);
                }
                case HField field when stored:
                {
                    FieldDef definition = field.Field; HExpr? receiver = field.Object; TypeSig? owner = field.DeclaringType;
                    TypeSig declared = definition.Type; int offset = definition.Offset; uint flags = definition.Attrs;
                    checks.Add(() => ReferenceEquals(field.Field, definition) && ReferenceEquals(field.Object, receiver) &&
                        ReferenceEquals(field.DeclaringType, owner) && ReferenceEquals(definition.Type, declared) &&
                        definition.Offset == offset && definition.Attrs == flags);
                    return receiver == null || Add(receiver);
                }
                case HElement element when stored:
                {
                    HExpr array = element.Array, index = element.Index;
                    checks.Add(() => ReferenceEquals(element.Array, array) && ReferenceEquals(element.Index, index));
                    return Add(array) && Add(index);
                }
                case HDeref dereference when stored:
                {
                    HExpr pointer = dereference.Pointer;
                    checks.Add(() => ReferenceEquals(dereference.Pointer, pointer));
                    return Add(pointer);
                }
                case HAddressOf address when stored:
                {
                    HExpr target = address.Target;
                    checks.Add(() => ReferenceEquals(address.Target, target));
                    return Add(target);
                }
                default: return false;
            }
        }
        return roots.All(Add) && checks.All(check => check()) ? () => checks.All(check => check()) : null;
    }
}
