using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly Dictionary<(Node Low, Node High), WholeAggregateCallArgumentProof.Evidence>
        _wholeAggregateCallResults = [];

    private bool ExactWholeAggregateMethod(Node call, MethodDef method, MethodAbi abi)
    {
        if (!WholeAggregateCallArgumentProof.DirectMethod(call, method) ||
            !ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 ||
            !ReferenceEquals(chosen.Method, method) || !ReferenceEquals(chosen.Abi, abi))
            return false;
        CallTarget target = _p.Resolve(((CallInfo)call.Aux!).Target);
        return !target.Forwarded && target.Helper == null && target.Insts.Count == 0 &&
            target.Methods.Count == 1 && ReferenceEquals(target.Methods[0], method) &&
            ReferenceEquals(_p.Abi.For(method, [], []), abi) &&
            WholeAggregateCallArgumentProof.SameAbi(abi, new Aapcs64Abi(_m, _p.Layouts).For(method, [], []));
    }

    // This hook observes the assignment FinishRegisterStruct has already emitted.
    // It does not create another evaluation, change _sem, or remove diagnostics.
    private void RecordWholeAggregateCallResult(Node call, HExpr expression, TypeSig type,
        HVar variable, HAssign assignment, Dictionary<int, Node> projections)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || !_building || _peeking != 0 ||
            !ReferenceEquals(_node, call) || !ReferenceEquals(_block, call.Block) ||
            !_hblock.TryGetValue(_block, out HBlock? emitted) || !ReferenceEquals(emitted, _cur) ||
            !_h.Locals.Contains(variable) || expression is not HCall invocation ||
            !ChosenCalls.TryGetValue(call, out var chosen) ||
            !ExactWholeAggregateMethod(call, invocation.Method, chosen.Abi))
            return;
        var evidence = WholeAggregateCallArgumentProof.Capture(_fn, _cfg, call, invocation,
            type, chosen.Abi, variable, assignment, _cur, projections, _p.Layouts);
        if (evidence != null)
            _wholeAggregateCallResults[(evidence.Low, evidence.High)] = evidence;
    }

    // Argument-only entry point. Returns, delegates, field loads, stack copies,
    // phis and changed lanes never consult this table.
    private HExpr? WholeAggregateCallArgument(Node call, MethodDef method, MethodAbi abi,
        AbiParam argument, int position, IReadOnlyList<Node?> registers)
    {
        if (_m.Image.Arch != CpuArch.Arm64 || _ptr != 8 || !_building || _peeking != 0 ||
            !ReferenceEquals(_node, call) || !ReferenceEquals(_block, call.Block) ||
            !_hblock.TryGetValue(_block, out HBlock? current) || !ReferenceEquals(current, _cur) ||
            registers.Count != 2 || registers[0] is not { } low || registers[1] is not { } high ||
            !_wholeAggregateCallResults.TryGetValue((low, high), out var source) ||
            !ExactWholeAggregateMethod(call, method, abi) ||
            !ExactWholeAggregateMethod(source.Producer, source.Invocation.Method, source.Abi) ||
            source.Producer.Block is not { } sourceBlock ||
            !_hblock.TryGetValue(sourceBlock, out HBlock? emitted) ||
            !ReferenceEquals(emitted, source.EmittedIn) ||
            !WholeAggregateCallArgumentProof.ArgumentContract(call, method, abi, argument,
                position, registers, source) ||
            !WholeAggregateCallArgumentProof.Retained(source, _fn, _cfg, _h, call, _cur, _p.Layouts))
            return null;
        return new HLocal(source.Variable) { Type = source.Type };
    }
}
