using Rewind.Analysis.Arm64;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, RetainedRuntimeInterfaceCast> _runtimeInterfaceCastSources = [];

    // The certified effectful helper has already run and been materialized. This
    // records its immutable result; it never re-evaluates or replaces the cast.
    private void RecordRuntimeInterfaceCast(Node call, Node source, Node klass, HTypeExpr test,
        HLocal captured, TypeSig target, bool tail, bool fullRuntimeContract)
    {
        if (!fullRuntimeContract || tail || !_building || _peeking != 0 || !ReferenceEquals(_node, call) ||
            _m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || _fn.Problems.Count != 0 ||
            test.Op != HTypeOp.RuntimeIsInst || !ReferenceEquals(test.Target, target) ||
            !ReferenceEquals(test.Type, target) || test.Operand is not (HArg or HLocal or HConst { Value: null }) ||
            !ClosedInterfaceDispatchContract.IsClosedInterface(_m, target) ||
            call is not { Dead: false, Op: Op.Call, Type: VT.None, Addr: > 0, Block: { } block,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false, Target: > 0 } info } ||
            !ReferenceEquals(Input(call, ArgSlotKind.IntReg, 0), source) ||
            !ReferenceEquals(Input(call, ArgSlotKind.IntReg, 1), klass) ||
            _p.Helpers.At(info.Target) is not { Kind: HelperKind.ManagedClassIsInst, IntArgs: 2,
                NoReturn: false, ReturnsValue: true, RuntimeIsInstEffects: true } helper ||
            !_m.Image.TrySpan(call.Addr, 4, out _) ||
            !_hblock.TryGetValue(block, out HBlock? emitted) || !ReferenceEquals(emitted, _cur)) return;
        uint word = _m.Image.U32(call.Addr);
        var instruction = A64Decoder.Decode(word, call.Addr);
        if (instruction.Op != A64Op.Bl || instruction.Target != info.Target) return;
        Node[] returns = block.Nodes.Where(n => n is { Dead: false, Op: Op.Proj, Type: VT.I64,
                Imm: CallResult.IntReturn, In.Length: 1 } && ReferenceEquals(n.In[0], call)).ToArray();
        if (returns is not [var result] || !ClosedInterfaceProducerReturn.UniqueProjection(_fn, result) ||
            !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, result) ||
            !_sem.TryGetValue(result, out Sem? meaning) || meaning is not SVal { Expr: HLocal held } ||
            !ReferenceEquals(held.Variable.Type, target) || !ReferenceEquals(held.Type, target) ||
            !ReferenceEquals(captured.Variable.Type, target) || !ReferenceEquals(captured.Type, target) ||
            DispatchOperandType(test.Operand!) is not { } operandType ||
            BooleanInvokerSignatureEpoch.Capture(_m, [target, operandType]) is not { } signatures) return;
        _interfaceSearchEpoch ??= TypedInterfaceIntegerSnapshot.Epoch.Capture(_fn);
        if (_interfaceSearchEpoch is not { } epoch) return;
        var image = _m.Image; ulong address = call.Addr, helperAddress = info.Target;
        HExpr operand = test.Operand!;
        TypeSig? operandAnnotation = operand.Type;
        HVar? operandVariable = (operand as HLocal)?.Variable;
        TypeSig? operandDeclaration = operandVariable?.Type;
        HExpr originalSource = ReferenceEquals(held.Variable, captured.Variable) ? test : captured;

        bool OneWrite(HVar variable, HExpr value)
        {
            if (variable.AddressTaken || !_h.Locals.Contains(variable) || _phiVar.Values.Contains(variable) ||
                !ReferenceEquals(variable.Type, target)) return false;
            int writes = 0; bool escaped = false;
            foreach (HBlock bodyBlock in _hblock.Values)
            foreach (HStmt statement in bodyBlock.Statements)
            {
                if (statement is HAssign { Target: HLocal local } assignment && ReferenceEquals(local.Variable, variable))
                {
                    if (++writes != 1 || !ReferenceEquals(bodyBlock, emitted) || assignment.Address != address ||
                        !ReferenceEquals(local.Type, target) || !ReferenceEquals(assignment.Value, value)) return false;
                }
                FinallyFolding.Visit(statement, expression =>
                {
                    if (expression is HAddressOf { Target: HLocal addressed } && ReferenceEquals(addressed.Variable, variable))
                        escaped = true;
                });
            }
            return writes == 1 && !escaped;
        }
        bool Current() => _fn.Problems.Count == 0 && epoch.Unchanged(_fn) && signatures.Unchanged() &&
            ReferenceEquals(_m.Image, image) && image.TrySpan(address, 4, out _) && image.U32(address) == word &&
            ReferenceEquals(_p.Helpers.At(helperAddress), helper) &&
            ReferenceEquals(test.Target, target) && ReferenceEquals(test.Type, target) &&
            test.Op == HTypeOp.RuntimeIsInst && ReferenceEquals(test.Operand, operand) &&
            ReferenceEquals(operand.Type, operandAnnotation) &&
            ReferenceEquals(DispatchOperandType(operand), operandType) &&
            (operandVariable == null || ReferenceEquals(operandVariable.Type, operandDeclaration)) &&
            ReferenceEquals(captured.Type, target) && ReferenceEquals(held.Type, target) &&
            _sem.TryGetValue(result, out Sem? current) && ReferenceEquals(current, meaning) &&
            ReferenceEquals(((SVal)current!).Expr, held) &&
            OneWrite(captured.Variable, test) &&
            (ReferenceEquals(held.Variable, captured.Variable) || OneWrite(held.Variable, captured));
        if (Current()) _runtimeInterfaceCastSources[result] =
            new(result, call, held.Variable, originalSource, target, Current);
    }
}

internal sealed class RetainedRuntimeInterfaceCast(Node receiver, Node producer, HVar variable,
    HExpr expression, TypeSig type, Func<bool> current)
{
    internal bool Current => current();
    internal bool Matches(Node actualReceiver, Node actualProducer, HVar actualVariable,
        HExpr actualExpression, TypeSig actualType) =>
        ReferenceEquals(actualReceiver, receiver) && ReferenceEquals(actualProducer, producer) &&
        ReferenceEquals(actualVariable, variable) && ReferenceEquals(actualExpression, expression) &&
        ReferenceEquals(actualType, type) && Current;
}
