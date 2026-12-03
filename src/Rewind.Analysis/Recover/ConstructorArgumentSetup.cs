using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ConstructorFolding
{
    /// <summary>
    /// Inlining can put argument preparation after the empty Object constructor but before the
    /// derived constructor's real work. Move only that empty prefix past independent local setup,
    /// then require the ordinary complete constructor-body match. Keep setup statements intact.
    /// </summary>
    private static bool TryFoldWithArgumentSetup(HBlock block, int at, HLocal target, TypeSig type,
        ProgramAnalysis program, MethodPipeline pipeline)
    {
        if (NoAround || type.Definition is not { IsValueType: false } || target.Variable.AddressTaken) return false;
        List<HStmt> statements = block.Statements;
        var empty = new List<HStmt>();
        var setup = new List<HStmt>();
        int end = at + 1;
        for (; end < statements.Count && end - at <= MostStarts; end++)
        {
            HStmt statement = statements[end];
            if (statement is HEval { Expression: HCall
                {
                    Method: { Name: ".ctor", IsStatic: false, Parameters.Length: 0,
                        DeclaringType: { BaseType: null, IsValueType: false, ReflectionName: "System.Object" } },
                    Virtual: false, Arguments.Length: 0, This: HLocal self,
                } } && ReferenceEquals(self.Variable, target.Variable))
            {
                empty.Add(statement);
                continue;
            }
            if (empty.Count == 0 || statement is not HAssign { Target: HLocal } ||
                Mentions(statement, target.Variable)) break;
            setup.Add(statement);
        }
        if (empty.Count == 0 || setup.Count == 0) return false;

        // No constructor that stores fields, runs user code or observes memory is commuted here.
        // The original setup order (including calls that can fail) stays unchanged; the object has
        // not escaped, and the sole crossed calls are Object::.ctor on its fresh non-null instance.
        var trial = new HBlock
        {
            Id = block.Id, Scope = block.Scope,
            Statements = [.. statements.Take(at + 1), .. setup, .. empty, .. statements.Skip(end)],
        };
        if (!TryFold(trial, at, target, type, program, pipeline)) return false;
        block.Statements = trial.Statements;
        return true;
    }
}
