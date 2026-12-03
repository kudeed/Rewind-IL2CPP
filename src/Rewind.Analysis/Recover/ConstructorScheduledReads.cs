using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ConstructorFolding
{
    /// <summary>
    /// An independent field read can be scheduled between the last stores of an inlined constructor.
    /// Keep the read and its position relative to all other reads/calls, but commute it past plain writes
    /// to the still-private new object. The ordinary full constructor matcher must then accept the result.
    /// </summary>
    private static bool TryFoldWithScheduledReads(HBlock block, int at, HLocal target, TypeSig type,
        ProgramAnalysis program, MethodPipeline pipeline)
    {
        if (NoAround || type.Definition is not { IsValueType: false } || target.Variable.AddressTaken ||
            !ConstructorTypeHasNoFinalizer(type)) return false;
        HVar created = target.Variable;
        var statements = new List<HStmt>(block.Statements);
        bool changed = false;
        bool IsCreated(HExpr? expression) => expression is HLocal local && ReferenceEquals(local.Variable, created);
        bool PrivateWrite(HStmt statement) => statement is HAssign
            { Target: HField { Object: { } owner, Field.IsStatic: false }, Value: var value } &&
            IsCreated(owner) && !Mentions(value, created);
        bool EmptyBase(HStmt statement) => statement is HEval { Expression: HCall
            {
                Method: { Name: ".ctor", IsStatic: false, Parameters.Length: 0,
                    DeclaringType: { BaseType: null, IsValueType: false, ReflectionName: "System.Object" } },
                Virtual: false, Constrained: null, ReceiverIndependentTarget: null, NativeCopyTarget: null, MethodArguments.Length: 0,
                Alternatives.Count: 0, Arguments.Length: 0, This: { } self,
            } } && IsCreated(self);
        // Repeated adjacent swaps let several independent reads keep their original order while the final
        // stores become contiguous. No call, second read, branch or possibly throwing expression is crossed.
        for (int round = 0; round < MostStarts; round++)
        {
            bool moved = false;
            for (int i = at + 1; i + 1 < statements.Count && i - at <= MostStarts; i++)
            {
                HStmt statement = statements[i];
                if (statement is not (HAssign or HEval)) break;
                // The new object must not have been copied, addressed, passed to user code or published.
                // Only the runtime's empty Object constructor and direct writes to its fields can name it.
                if (Mentions(statement, created) && !PrivateWrite(statement) && !EmptyBase(statement)) break;
                if (statement is not HAssign
                    {
                        Target: HLocal held,
                        Value: HField { Object: HArg or HLocal, Field.IsStatic: false } read,
                    } || held.Variable.AddressTaken || ReferenceEquals(held.Variable, created) ||
                    Mentions(read, created)) continue;
                HStmt next = statements[i + 1];
                if (!PrivateWrite(next) || next is not HAssign { Value: HConst or HArg or HLocal } ||
                    Mentions(next, held.Variable)) continue;
                statements[i] = next;
                statements[i + 1] = statement;
                moved = changed = true;
            }
            if (!moved) break;
        }
        if (!changed) return false;
        var trial = new HBlock { Id = block.Id, Scope = block.Scope, Statements = statements };
        if (!TryFold(trial, at, target, type, program, pipeline) &&
            !TryFoldAround(trial, at, target, type, program, pipeline)) return false;
        block.Statements = trial.Statements;
        return true;
    }

    /// <summary>A failing read must not expose newly advanced initialization to a user finalizer.</summary>
    private static bool ConstructorTypeHasNoFinalizer(TypeSig type)
    {
        var seen = new HashSet<TypeDef>();
        for (TypeDef? definition = type.Definition; definition != null && seen.Add(definition);
             definition = definition.BaseType?.Definition)
        {
            if (definition is { ReflectionName: "System.Object", BaseType: null, IsValueType: false }) return true;
            if (definition.HasFinalizer || definition.Methods.Any(m => m.Name == "Finalize" && !m.IsStatic)) return false;
        }
        return false; // An unresolved or cyclic base chain does not prove absence of finalization.
    }
}
