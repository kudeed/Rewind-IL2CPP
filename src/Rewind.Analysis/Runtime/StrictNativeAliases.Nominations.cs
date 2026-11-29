using Rewind.Model;
using Rewind.Binary;

namespace Rewind.Analysis.Runtime;

internal static partial class StrictNativeAliases
{
    internal const int MaxCompetitors = 8;

    internal static Dictionary<ulong, List<ulong>> Find(ProgramAnalysis program,
        IReadOnlyList<Candidate> copies, IReadOnlyList<Candidate> listed) =>
        // The production admission route requires the positively checked ELF unwind metadata below.
        // Other image formats retain their existing copy-discovery rules.
        program.Model.Image is ElfImage ? FindWithBudget(program, copies, listed, MaxPairs) : [];

    // A candidate is registered only after its entire bounded nomination pool has a determinate result.
    // The test-only budget parameter cannot raise the production limit or permit a partial pool to win.
    private static Dictionary<ulong, List<ulong>> FindWithBudget(ProgramAnalysis program,
        IReadOnlyList<Candidate> copies, IReadOnlyList<Candidate> listed, int requestedBudget)
    {
        int budget = Math.Clamp(requestedBudget, 0, MaxPairs);
        var result = new Dictionary<ulong, List<ulong>>();
        var eligible = listed.Where(x => program.Model.MethodsByAddress.TryGetValue(x.Address, out List<MethodDef>? defs) &&
            defs.Count == 1 && ContractOf(program, defs[0]) != null).ToArray();
        var byKey = eligible.GroupBy(x => x.Key).ToDictionary(g => g.Key, g => g.GroupBy(x => x.Address).Select(x => x.First()).ToArray());
        var trace = new List<object>();
        var resolutions = new List<object>();
        int pairs = 0, lifts = 0, omitted = 0;
        foreach (Candidate copy in copies.OrderByDescending(c => c.Key.Length).ThenBy(c => c.Address))
        {
            Candidate[] methods = byKey.GetValueOrDefault(copy.Key) ?? [];
            // Length ranks existing competitors only; it cannot remove a competing method's identity.
            methods = methods.OrderBy(m => Math.Abs(m.Instructions - copy.Instructions)).ThenBy(m => m.Address).ToArray();
            var nomination = methods.Take(32).Select(m =>
            {
                MethodDef d = program.Model.MethodsByAddress[m.Address][0];
                return new { original = $"0x{m.Address:X}", method_index = d.Index, method_token = $"0x{d.Token:X8}",
                    signature = d.FullName + "(" + string.Join(",", d.Parameters.Select(p => p.Type.ToString())) + ") -> " + d.ReturnType,
                    instructions = m.Instructions };
            }).ToArray();
            var matches = new List<ulong>();
            int attempted = 0, unknown = 0, mismatches = 0;
            string reason;
            if (methods.Length == 0) reason = "no eligible numeric nomination";
            else if (methods.Length > MaxCompetitors) reason = "nomination pool exceeds bounded competitor limit";
            else if (pairs + methods.Length > budget) reason = "insufficient budget for the complete nomination pool";
            else
            {
                foreach (Candidate original in methods)
                {
                    pairs++; attempted++;
                    MethodDef method = program.Model.MethodsByAddress[original.Address][0];
                    var run = new ProofRun();
                    string why;
                    bool accepted = false;
                    if (copy.Instructions > MaxInstructions || original.Instructions > MaxInstructions)
                        why = "instruction budget exceeded before Lift";
                    else accepted = TryProveCore(program, method, copy.Address, run, out why);
                    lifts += run.Lifts;
                    if (run.Outcome == ProofOutcome.Match && accepted) matches.Add(original.Address);
                    else if (run.Outcome == ProofOutcome.DefinitiveMismatch) mismatches++;
                    else unknown++;
                    trace.Add(new { candidate = $"0x{copy.Address:X}", original = $"0x{original.Address:X}", copy.Key,
                        method_index = method.Index, method_token = $"0x{method.Token:X8}",
                        candidate_native_sha256 = run.Candidate?.Sha256, original_native_sha256 = run.Original?.Sha256,
                        attempt = pairs, actual_lifts = run.Lifts, proof_version = "numeric-graph-v1", accepted,
                        classification = run.Outcome.ToString(), status = accepted ? "proved" : "proof rejected", reason = why,
                        observations = run.Observations, details = run.Details });
                    if (!accepted && Environment.GetEnvironmentVariable("REWIND_STRICT_COPIES_TRACE") != null)
                        Console.WriteLine($"strict copies: 0x{copy.Address:X} -> 0x{original.Address:X}: {run.Outcome}: {why}");
                }
                reason = unknown != 0 ? "an unknown competitor prevents unique attribution" :
                    matches.Count == 0 ? "every competitor has a definitive mismatch" :
                    matches.Count > 1 ? "multiple complete proofs leave the method identity ambiguous" : "unique complete proof";
            }
            bool complete = methods.Length != 0 && attempted == methods.Length;
            bool registered = complete && unknown == 0 && matches.Count == 1;
            if (registered) result[copy.Address] = [matches[0]];
            if (resolutions.Count < 48 || attempted != 0)
                resolutions.Add(new { candidate = $"0x{copy.Address:X}", copy.Key, instructions = copy.Instructions,
                    status = registered ? "resolved" : "unresolved", registered,
                    original = registered ? $"0x{matches[0]:X}" : null,
                    competitors_complete = complete, pool_size = methods.Length, attempted_competitors = attempted,
                    proven_competitors = matches.Count, unknown_competitors = unknown, definitive_mismatches = mismatches,
                    unprocessed_competitors = methods.Length - attempted, nomination_candidates = nomination,
                    omitted_nomination_candidates = Math.Max(0, methods.Length - nomination.Length), reason });
            else omitted++;
        }
        if (Environment.GetEnvironmentVariable("REWIND_STRICT_COPIES_REPORT") is { Length: > 0 } report)
            File.WriteAllText(report, System.Text.Json.JsonSerializer.Serialize(new
            {
                schema = "rewind.strict-numeric-alias.v1", nominations = copies.Count, eligible_methods = eligible.Length,
                attempted_pairs = pairs, actual_lifts = lifts, maximum_pairs = MaxPairs, maximum_lifts = MaxPairs * 2,
                maximum_competitors = MaxCompetitors, budget, analysis_sha256 = FileHash(typeof(StrictNativeAliases).Assembly.Location),
                core_sha256 = FileHash(typeof(Il2CppModel).Assembly.Location), accepted = result.Count,
                omitted_nomination_rows = omitted, trace, candidate_resolutions = resolutions,
            }, new System.Text.Json.JsonSerializerOptions { WriteIndented = true }));
        return result;
    }
}
