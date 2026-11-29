using Rewind.Analysis.Hir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

internal static partial class ConstructorFolding
{
    /// <summary>
    /// Native code can share the allocation before a choice of constructors. Each arm must independently
    /// reconstruct a complete constructor on that exact allocation; no arm may reach the object uninitialized.
    /// Only a value-only, nonthrowing choice is crossed, and each successor must belong exclusively to it.
    /// </summary>
    private static bool TryFoldAlternativeConstructors(HMethod method, HBlock block, int at, HLocal target,
        TypeSig type, ProgramAnalysis program, MethodPipeline pipeline)
    {
        if (NoFlows || target.Variable.AddressTaken || type.Definition is not { IsValueType: false } ||
            at + 2 != block.Statements.Count || !ConstructorTypeHasNoFinalizer(type)) return false;
        HExpr choice;
        List<HBlock> arms;
        switch (block.Statements[^1])
        {
            case HBranch branch:
                choice = branch.Condition;
                arms = [branch.WhenTrue, branch.WhenFalse];
                break;
            case HSwitch selection:
                choice = selection.Value;
                arms = [.. selection.Targets, selection.Default];
                break;
            default:
                return false;
        }
        arms = arms.Distinct().ToList();
        if (arms.Count is < 2 or > MostStarts || !ConstructorChoiceValue(choice) || Mentions(choice, target.Variable)) return false;
        bool GoesTo(HBlock from, HBlock to) => from.Statements.LastOrDefault() switch
        {
            HJump jump => ReferenceEquals(jump.Target, to),
            HBranch branch => ReferenceEquals(branch.WhenTrue, to) || ReferenceEquals(branch.WhenFalse, to),
            HSwitch selection => ReferenceEquals(selection.Default, to) || selection.Targets.Contains(to),
            _ => false,
        };
        foreach (HBlock arm in arms)
        {
            if (ReferenceEquals(arm, block) || !method.Blocks.Contains(arm) || arm.Scope != block.Scope ||
                ReferenceEquals(arm, method.Blocks[0]) || method.TryRegions.Values.Any(r =>
                    ReferenceEquals(r.Entry, arm) || ReferenceEquals(r.HandlerEntry, arm))) return false;
            foreach (HBlock predecessor in method.Blocks)
                if (!ReferenceEquals(predecessor, block) && GoesTo(predecessor, arm)) return false;
        }

        HStmt allocation = block.Statements[at];
        var replacements = new List<(HBlock Arm, List<HStmt> Statements)>();
        foreach (HBlock arm in arms)
        {
            var trial = new HBlock { Id = arm.Id, Scope = arm.Scope, Statements = [allocation, .. arm.Statements] };
            if (!TryFold(trial, 0, target, type, program, pipeline) &&
                !TryFoldAround(trial, 0, target, type, program, pipeline) &&
                !TryFoldWithArgumentSetup(trial, 0, target, type, program, pipeline) &&
                !TryFoldWithScheduledReads(trial, 0, target, type, program, pipeline)) return false;
            // Do not sink the allocation across any setup call/read in an arm. Its first real operation must
            // remain construction, with argument evaluation that cannot fail, change memory or name the object.
            if (trial.Statements.Count == 0 || trial.Statements[0] is not HAssign
                { Target: HLocal made, Value: HNewObject creation } ||
                !ReferenceEquals(made.Variable, target.Variable) || creation.Type?.Key != type.Key ||
                creation.Arguments.Any(a => !ConstructorChoiceValue(a) || Mentions(a, target.Variable))) return false;
            replacements.Add((arm, trial.Statements));
        }
        foreach (var (arm, statements) in replacements) arm.Statements = statements;
        block.Statements.RemoveAt(at);
        return true;
    }

    private static bool ConstructorChoiceValue(HExpr expression) => expression switch
    {
        HConst or HArg => true,
        HLocal local => !local.Variable.AddressTaken,
        HUnary unary => ConstructorChoiceValue(unary.Operand),
        HCompare compare => ConstructorChoiceValue(compare.Left) && ConstructorChoiceValue(compare.Right),
        HConv conversion => conversion.Kind < HConvKind.OvfI1 && ConstructorChoiceValue(conversion.Operand),
        HBinary binary => HirBuilder.IsPure(binary) && ConstructorChoiceValue(binary.Left) && ConstructorChoiceValue(binary.Right),
        HSelect selection => ConstructorChoiceValue(selection.Condition) && ConstructorChoiceValue(selection.WhenTrue) &&
            ConstructorChoiceValue(selection.WhenFalse),
        _ => false,
    };
}
