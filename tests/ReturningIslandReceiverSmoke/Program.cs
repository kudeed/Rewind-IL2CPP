using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Recover;

internal static class Program
{
    private static int _checks;
    internal static int RuntimeCases;
    internal static void Check(bool condition, string message)
    { _checks++; if (!condition) throw new InvalidOperationException(message); }
    internal static bool Restored(Shape kind) => kind == Shape.Captured;

    private static void Main(string[] args)
    {
        if (args is ["--group", "original-body-provider"])
        {
            ProviderCases.Run();
            Console.WriteLine(JsonSerializer.Serialize(new { group = "original-body-provider", checks = _checks,
                actual_game_executed = false, native_arm64_executed = false }));
            return;
        }
        if (args.Length != 0) throw new ArgumentException("This executable runs only the new returning-island receiver cases.");
        ProofCases.Run();
        PipelineCases.Run();
        Console.WriteLine(JsonSerializer.Serialize(new { checks = _checks, runtime_cases = RuntimeCases,
            actual_game_executed = false, native_arm64_executed = false }));
    }

    internal static List<HExpr> Expressions(HMethod method)
    {
        Type visitor = typeof(HirBuilder).Assembly.GetType("Rewind.Analysis.Recover.FinallyFolding", true)!;
        MethodInfo visit = visitor.GetMethod("Visit", BindingFlags.Static | BindingFlags.NonPublic,
            null, [typeof(HStmt), typeof(Action<HExpr>)], null)!;
        var expressions = new List<HExpr>();
        Action<HExpr> add = expressions.Add;
        foreach (HStmt statement in method.Blocks.SelectMany(b => b.Statements)) visit.Invoke(null, [statement, add]);
        return expressions;
    }
}
