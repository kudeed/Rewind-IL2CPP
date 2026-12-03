using System.Reflection;
using System.Text.Json;
using Rewind.Analysis.Runtime;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

internal static partial class Program
{
    private static (Dictionary<ulong, List<ulong>> Map, JsonElement Report) Nominate(Fixture fixture, int budget = 16)
    {
        Type candidateType = ProofType.GetNestedType("Candidate", All)!;
        Array Candidates(params (ulong Address, int Instructions)[] rows)
        {
            Array array = Array.CreateInstance(candidateType, rows.Length);
            for (int i = 0; i < rows.Length; i++) array.SetValue(Activator.CreateInstance(candidateType,
                All, null, [rows[i].Address, "h1,h77,h77,h77,s8000", rows[i].Instructions], null), i);
            return array;
        }
        string path = Path.GetTempFileName();
        string? previous = Environment.GetEnvironmentVariable("REWIND_STRICT_COPIES_REPORT");
        try
        {
            Environment.SetEnvironmentVariable("REWIND_STRICT_COPIES_REPORT", path);
            // Exercise actual independent Lifts, preparation, typed comparison and the production resolver.
            // The two methods intentionally share a nomination key but may have different physical inputs.
            var map = (Dictionary<ulong, List<ulong>>)Invoke("FindWithBudget", fixture.Analysis,
                Candidates((0x2000, 3)), Candidates((0x1000, 2), (0x3000, 2)), budget)!;
            using var document = JsonDocument.Parse(File.ReadAllText(path));
            return (map, document.RootElement.Clone());
        }
        finally
        {
            Environment.SetEnvironmentVariable("REWIND_STRICT_COPIES_REPORT", previous);
            File.Delete(path);
        }
    }

    private static Function DeepPredecessor(int length)
    {
        var f = new Function { Regs = RegisterModel.Arm64 };
        Block entry = new() { Id = 0 }, shortPath = new() { Id = 1 }, longHead = new() { Id = 2 },
            longTail = new() { Id = 3 }, join = new() { Id = 4 };
        // Ownership validation visits definitions first; the comparer discovers the short path's join
        // before longTail in BFS order, requiring a genuinely deep predecessor-associated value comparison.
        f.Blocks.AddRange([entry, shortPath, longHead, longTail, join]);
        Node p = Parameter(f, 0, VT.I64);
        Node condition = N(f, entry, Op.CmpEq, VT.I1, p, Leaf(f, Op.Const, VT.I64, 0));
        N(f, entry, Op.Branch, VT.None, condition); Edge(entry, shortPath); Edge(entry, longHead);
        N(f, shortPath, Op.Jump, VT.None); Edge(shortPath, join);
        N(f, longHead, Op.Jump, VT.None); Edge(longHead, longTail);
        Node value = p;
        for (int i = 0; i < length; i++) value = N(f, longTail, Op.Add, VT.I64, value, Leaf(f, Op.Const, VT.I64, i + 1));
        N(f, longTail, Op.Jump, VT.None); Edge(longTail, join);
        Node phi = f.NewNode(Op.Phi, VT.I64, join, p, value); join.Phis.Add(phi);
        N(f, join, Op.Return, VT.None, phi);
        return f;
    }

    private static string Outcome(Function left, Function right)
    {
        object?[] args = [left, right, Array.Empty<FrameObject>(), Array.Empty<FrameObject>(), null];
        return Invoke("GraphOutcome", args)!.ToString()!;
    }

    private static void Nomination()
    {
        string Key(params string[] references) => (string)typeof(NearCopyFinder).GetMethod("StrictReferenceKey", All)!
            .Invoke(null, [references])!;
        Check(Key("h1", "h77", "s8000", "s8000") == Key("h1", "h77", "s8000"),
            "Different metadata address materialization counts do not create a false distinction");
        Check(Key("h1", "h77", "h77", "s8000") != Key("h1", "h77", "s8000"),
            "Observable helper call multiplicity is retained in the nomination key");

        Function deepLeft = DeepPredecessor(270), deepRight = DeepPredecessor(270);
        Check((bool)Invoke("ValidGraph", deepLeft, false)! && (bool)Invoke("ValidGraph", deepRight, false)!,
            "Deep comparison fixture has complete typed ownership and an acyclic valid CFG");
        Check(Outcome(deepLeft, deepRight) == "Unknown", "Actual graph comparison budget exhaustion must never become a definitive competitor mismatch");
        Check(Outcome(DeepPredecessor(32), DeepPredecessor(32)) == "Match", "The same predecessor topology matches within the comparison budget");

        var inputs = Nominate(new Fixture(competitor: "inputs"));
        JsonElement resolution = inputs.Report.GetProperty("candidate_resolutions")[0];
        Check(inputs.Map.TryGetValue(0x2000, out var mapped) && mapped.SequenceEqual([0x1000UL]),
            "Actual different-ABI competitor leaves exactly the completely proved method registered");
        Check(resolution.GetProperty("competitors_complete").GetBoolean() && resolution.GetProperty("pool_size").GetInt32() == 2 &&
            resolution.GetProperty("attempted_competitors").GetInt32() == 2, "Every nominated identity was processed");
        Check(resolution.GetProperty("proven_competitors").GetInt32() == 1 && resolution.GetProperty("definitive_mismatches").GetInt32() == 1 &&
            resolution.GetProperty("unknown_competitors").GetInt32() == 0, "Physical ABI disagreement is a definite mismatch only after complete candidate preparation");
        JsonElement competitor = inputs.Report.GetProperty("trace").EnumerateArray().Single(r => r.GetProperty("original").GetString() == "0x3000");
        Check(competitor.GetProperty("classification").GetString() == "DefinitiveMismatch" && competitor.GetProperty("actual_lifts").GetInt32() == 2,
            "Actual TryProve classification and two independent Lifts feed the resolver");
        Check(competitor.GetProperty("observations").EnumerateArray().Any(r => r.GetProperty("stage").GetString() == "physical input compatibility"),
            "Same-run observations identify the actual incompatible physical input");
        Check(inputs.Report.GetProperty("actual_lifts").GetInt32() == 4, "Full two-method competition performs exactly four proof Lifts");

        var graph = Nominate(new Fixture(competitor: "graph"));
        Check(graph.Map.TryGetValue(0x2000, out mapped) && mapped.SequenceEqual([0x1000UL]), "A completely prepared different result is a graph mismatch");
        Check(graph.Report.GetProperty("trace")[1].GetProperty("classification").GetString() == "DefinitiveMismatch",
            "Complete graph disagreement is distinct from unsupported preparation");

        var duplicate = Nominate(new Fixture(competitor: "match"));
        resolution = duplicate.Report.GetProperty("candidate_resolutions")[0];
        Check(duplicate.Map.Count == 0 && !resolution.GetProperty("registered").GetBoolean(), "Two successful proofs cannot choose an arbitrary method identity");
        Check(resolution.GetProperty("competitors_complete").GetBoolean() && resolution.GetProperty("proven_competitors").GetInt32() == 2 &&
            resolution.GetProperty("unknown_competitors").GetInt32() == 0, "Both successful competing proofs remain visible");

        var unknown = Nominate(new Fixture(competitor: "unknown"));
        resolution = unknown.Report.GetProperty("candidate_resolutions")[0];
        Check(unknown.Map.Count == 0 && resolution.GetProperty("competitors_complete").GetBoolean(), "Processing an unknown competitor does not make it a mismatch");
        Check(resolution.GetProperty("proven_competitors").GetInt32() == 1 && resolution.GetProperty("unknown_competitors").GetInt32() == 1,
            "An unsupported competitor blocks even an already successful proof");
        Check(unknown.Report.GetProperty("trace").EnumerateArray().Any(r => r.GetProperty("classification").GetString() == "Unknown" &&
            r.GetProperty("actual_lifts").GetInt32() == 0), "Preflight failure is recorded as Unknown without an invented Lift");

        var insufficient = Nominate(new Fixture(competitor: "inputs"), budget: 1);
        resolution = insufficient.Report.GetProperty("candidate_resolutions")[0];
        Check(insufficient.Map.Count == 0 && !resolution.GetProperty("competitors_complete").GetBoolean(), "Budget cannot turn a partial candidate pool into unique attribution");
        Check(resolution.GetProperty("unprocessed_competitors").GetInt32() == 2 && resolution.GetProperty("attempted_competitors").GetInt32() == 0,
            "Reserve the entire competitor pool before starting any proof");
        Check(insufficient.Report.GetProperty("actual_lifts").GetInt32() == 0 && insufficient.Report.GetProperty("attempted_pairs").GetInt32() == 0,
            "Insufficient pool budget causes no hidden model work");
    }
}
