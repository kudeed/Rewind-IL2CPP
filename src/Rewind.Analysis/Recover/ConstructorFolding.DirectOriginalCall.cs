using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ConstructorFolding
{
    // A shared branch tail already contains the exact original constructor call.
    // Once FoldWithEnding substitutes the edge's receiver and arguments, allocation
    // and this call are adjacent. Rebuilding the constructor's own body is unnecessary:
    // preserve this exact metadata method and arguments in one verifiable newobj.
    private static bool TryFoldDirectOriginalCall(HBlock block, int at, HLocal target, TypeSig type)
    {
        if (type.Definition is not { IsValueType: false } definition || target.Variable.AddressTaken ||
            target.Variable.Type.Key != type.Key || at < 0 || at + 1 >= block.Statements.Count ||
            block.Statements[at] is not HAssign { Target: HLocal allocated, Value: HTypeExpr { Op: HTypeOp.Allocate } allocation } ||
            !ReferenceEquals(allocated.Variable, target.Variable) || allocation.Target.Key != type.Key ||
            block.Statements[at + 1] is not HEval { Expression: HCall call } ||
            call.Method.Name != ".ctor" || call.Method.IsStatic || call.Virtual ||
            !ReferenceEquals(call.Method.DeclaringType, definition) ||
            (call.DeclaringType ?? call.Method.DeclaringType.Sig).Key != type.Key ||
            call.This is not HLocal self || !ReferenceEquals(self.Variable, target.Variable) ||
            call.MethodArguments.Length != 0 || call.NativeArgumentMap != null ||
            call.NativeIndirectCdecl || call.ElidedNativeReceiver || call.ReceiverIndependent ||
            call.Constrained != null || call.Alternatives.Count != 0 ||
            call.Arguments.Length != call.Method.Parameters.Length ||
            call.Arguments.Any(argument => argument is not (HConst or HLocal) || Mentions(argument, target.Variable)))
            return false;

        block.Statements[at] = new HAssign(target, new HNewObject
        {
            Constructor = call.Method,
            DeclaringType = call.DeclaringType,
            Arguments = call.Arguments,
            Type = type,
        }) { Address = block.Statements[at].Address };
        block.Statements.RemoveAt(at + 1);
        return true;
    }
}
