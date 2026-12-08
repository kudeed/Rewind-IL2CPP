using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal sealed partial class UnusedMethodInfoInput
{
    // Bind the receiver already selected by the real HIR build. This admits no
    // new receiver expression and never turns a physical helper result into a
    // managed result. Capture separately proves actual loss of incoming GP0 and
    // no observation of the hidden MethodInfo register in the native consumer.
    private static bool CaptureRestoredReceiver(ProgramAnalysis program, Function function,
        HMethod body, Node call, MethodDef method, MethodAbi abi, HCall invocation,
        List<Func<bool>> checks, out Node? restored)
    {
        restored = null;
        MethodDef caller = body.Method;
        if (!ReferenceEquals(invocation.ReceiverIndependentTarget, method) ||
            invocation.This is not HArg { Index: -1 } receiver || invocation.UnusedAddressReceiver != null ||
            caller.IsStatic || caller.IsConstructor || caller.IsGenericDefinition ||
            caller.GenericParameters.Length != 0 || caller.Address != function.Address ||
            !UniqueDefinition(program.Model, function.Address, caller) ||
            !ReferenceEquals(caller.DeclaringType, method.DeclaringType) ||
            !ReferenceEquals(receiver.Type, caller.DeclaringType.Sig) ||
            !NoReceiverExceptionState(function) || method.IsStatic ||
            abi.Params.Count < 2 || abi.Params[0] is not { Role: ParamRole.This, Pass: PassKind.Integer,
                Position: 0, Count: 1, Size: 8 } ||
            call.In.Length != abi.Params.Count ||
            !function.Params.TryGetValue(function.Regs.IntArgs[0], out Node? self) ||
            self is not { Dead: false, Op: Op.Param, Type: VT.I64, Aux: null, In.Length: 0 } ||
            self.Imm != function.Regs.IntArgs[0]) return false;
        MethodAbi callerAbi = program.Abi.For(caller, [], []);
        bool CallerThis() => callerAbi.Known && !callerAbi.UsesFullySharedRuntime &&
            callerAbi.Params.Count(p => p.Role == ParamRole.This) == 1 &&
            callerAbi.Params.Single(p => p.Role == ParamRole.This) is
                { Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 } parameter &&
            ReferenceEquals(parameter.Type, caller.DeclaringType.Sig);
        if (!CallerThis()) return false;
        Func<bool> source = () => true;
        if (!ReferenceEquals(call.In[0], self) &&
            !CaptureInputSources(program, function, call, method, 0, out source)) return false;
        checks.Add(() => ReferenceEquals(body.Method, caller) && !caller.IsStatic &&
            !caller.IsConstructor && !caller.IsGenericDefinition && caller.GenericParameters.Length == 0 &&
            caller.Address == function.Address && UniqueDefinition(program.Model, function.Address, caller) &&
            ReferenceEquals(caller.DeclaringType, method.DeclaringType) &&
            ReferenceEquals(receiver.Type, caller.DeclaringType.Sig) && receiver.Index == -1 &&
            ReferenceEquals(invocation.This, receiver) && invocation.UnusedAddressReceiver == null &&
            CallerThis() && NoReceiverExceptionState(function) && source() &&
            function.Params.TryGetValue(function.Regs.IntArgs[0], out Node? current) && ReferenceEquals(current, self) &&
            self is { Dead: false, Op: Op.Param, Type: VT.I64, Aux: null, In.Length: 0 } &&
            self.Imm == function.Regs.IntArgs[0]);
        restored = self;
        return true;
    }

    // The existing exception projection remains the sole authority for ordinary
    // hidden-input trimming in protected methods. Receiver replacement needs an
    // independent EH transaction before this deliberately narrow scope can grow.
    private static bool NoReceiverExceptionState(Function function) =>
        function.TryRegions.Count == 0 && function.Blocks.All(block => block.Scope == -1 &&
            block.Phis.Concat(block.Nodes).All(node => node.Aux is not ExceptionScalarState &&
                node.In.All(input => input.Aux is not ExceptionScalarState)));
}
