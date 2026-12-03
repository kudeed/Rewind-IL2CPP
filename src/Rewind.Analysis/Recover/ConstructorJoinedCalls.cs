using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ConstructorFolding
{
    /// <summary>
    /// A constructor can already be a call while its fresh receiver arrives through a join. Once
    /// FoldWithEnding maps that call back to each allocation, it is the ordinary allocate/ctor pair;
    /// do not require the called constructor to have been inlined a second time.
    /// </summary>
    private static bool TryFoldDirectConstructor(HBlock block, int at, HLocal target, TypeSig type)
    {
        HVar created = target.Variable;
        if (created.AddressTaken || type.Definition is not { IsValueType: false } owner) return false;
        List<HStmt> statements = block.Statements;
        for (int i = at + 1; i < statements.Count && i - at <= MostStarts; i++)
        {
            HStmt statement = statements[i];
            if (!Mentions(statement, created))
            {
                if (statement is not (HAssign { Target: HLocal } or HEval)) return false;
                continue;
            }
            if (statement is not HEval { Expression: HCall
                {
                    Method: { Name: ".ctor", IsStatic: false } constructor,
                    This: HLocal self, Virtual: false, Constrained: null, ReceiverIndependentTarget: null, NativeCopyTarget: null,
                    MethodArguments.Length: 0,
                } call } || !ReferenceEquals(self.Variable, created) ||
                !ReferenceEquals(constructor.DeclaringType, owner) || !constructor.ReturnType.IsVoid ||
                constructor.Parameters.Length != call.Arguments.Length ||
                call.Arguments.Any(argument => Mentions(argument, created)) ||
                call.Alternatives.Any(other => !ReferenceEquals(other, constructor))) return false;
            TypeSig declared = call.DeclaringType ?? constructor.DeclaringType.Sig;
            if (declared.Key != type.Key) return false;
            statements[i] = new HAssign(target, new HNewObject
            {
                Constructor = constructor, DeclaringType = call.DeclaringType,
                Arguments = call.Arguments, Type = type,
            }) { Address = statements[at].Address };
            statements.RemoveAt(at);
            return true;
        }
        return false;
    }
}
