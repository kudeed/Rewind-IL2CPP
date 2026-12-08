using Rewind.Analysis.Ir;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

internal static partial class Arm64LandingPadSelectorFlow
{
    // A catching root receives x19-x29 as they were at its protected operation,
    // not arbitrary new values. Derive only must-constants from the exact native
    // graph and LSDA records. This supplies inputs to the existing selector proof;
    // it neither removes cleanup roots nor changes their unknown entry state.
    private static void SeedExceptionalSavedRegisters(NativePlan graph, ItaniumExceptionTable table,
        Dictionary<Block, State> roots)
    {
        if (table.CallSites.Count is 0 or > 32768) return;
        var candidates = table.CallSites.Where(site => site.LandingPad != 0)
            .GroupBy(site => site.LandingPad)
            .Where(group => group.All(site => site.Catches) && group.Select(site => site.Filter).Distinct().Count() == 1)
            .Select(group => graph.At[group.Key])
            .Where(block => !ReferenceEquals(block, graph.Function.Entry)).ToHashSet();
        if (candidates.Count == 0) return;

        var words = new Dictionary<ulong, A64Instruction>();
        foreach (A64Block raw in graph.Raw.Values)
            foreach (A64Instruction instruction in raw.Instructions)
                if (!words.TryAdd(instruction.Address, instruction)) return;
        var exceptionalEdges = new Dictionary<ulong, Block>();
        var sources = candidates.ToDictionary(block => block, _ => new HashSet<ulong>());
        ulong previousEnd = graph.Function.Address;
        foreach (CallSite site in table.CallSites.OrderBy(site => site.Start))
        {
            // Overlap, missing words, or a record without an actual call cannot
            // establish a complete source relation. Retain all old unknown roots.
            if (site.Start < previousEnd || site.End <= site.Start || site.End > graph.Function.End ||
                ((site.Start | site.End) & 3) != 0) return;
            previousEnd = site.End;
            if (site.LandingPad == 0) continue;
            Block target = graph.At[site.LandingPad];
            bool hasCall = false;
            for (ulong pc = site.Start; pc < site.End; pc += 4)
            {
                if (!words.TryGetValue(pc, out A64Instruction instruction)) return;
                if (instruction.IsCall)
                {
                    // These are the AAPCS64 calls whose existing Writes contract
                    // preserves x19-x29, including an indirect BLR. No callee
                    // purity, nonthrowing behavior or guessed target is needed.
                    if (instruction.Op == A64Op.Bl ? instruction.Target == 0 :
                        instruction.Op != A64Op.Blr || instruction.Rn >= 31) return;
                    hasCall = true;
                }
                exceptionalEdges.Add(pc, target);
                if (sources.TryGetValue(target, out HashSet<ulong>? points)) points.Add(pc);
            }
            if (!hasCall) return;
        }

        // Start with the ordinary entry and every non-catching/ambiguous root.
        // Catch roots are reached through the actual exceptional predecessors.
        // A root whose complete source set is not reached gets the original
        // unknown input below; an isolated exceptional cycle cannot prove itself.
        var inputs = roots.Where(pair => !candidates.Contains(pair.Key))
            .ToDictionary(pair => pair.Key, pair => pair.Value.Copy());
        var work = new Queue<Block>(inputs.Keys);
        var pending = inputs.Keys.ToHashSet();
        var exceptionInputs = new Dictionary<Block, State>();
        var visited = new HashSet<ulong>();
        var unknownSources = new HashSet<Block>();
        int steps = 0;
        void Join(Block target, State state)
        {
            bool changed;
            if (inputs.TryGetValue(target, out State? before)) changed = before.Meet(state);
            else { inputs.Add(target, state.Copy()); changed = true; }
            if (changed && pending.Add(target)) work.Enqueue(target);
        }
        for (int phase = 0; phase < 2; phase++)
        {
            while (work.TryDequeue(out Block? block))
            {
                pending.Remove(block);
                if (++steps > 262144) return; // No roots have been refined yet.
                State state = inputs[block].Copy();
                foreach (A64Instruction instruction in graph.Raw[block].Instructions)
                {
                    State before = state.Copy();
                    Transfer(state, instruction);
                    if (!exceptionalEdges.TryGetValue(instruction.Address, out Block? target)) continue;
                    visited.Add(instruction.Address);
                    State raised = roots[target].Copy();
                    if (candidates.Contains(target))
                        for (int register = 19; register <= 29; register++)
                            if (before.Registers[register] == state.Registers[register])
                                raised.Registers[register] = before.Registers[register];
                    // Every instruction boundary in the LSDA interval contributes,
                    // not just calls. Before/after agreement covers non-call faults
                    // and refuses a write inside the interval even if later restored.
                    // Transfer's unknown/atomic kills also reach the landing input.
                    if (exceptionInputs.TryGetValue(target, out State? prior)) prior.Meet(raised);
                    else exceptionInputs.Add(target, raised.Copy());
                    Join(target, raised);
                }
                foreach (Block successor in block.Succs) Join(successor, state);
            }
            if (phase != 0) break;
            foreach (Block root in candidates)
                if (sources[root].Count == 0 || sources[root].Any(pc => !visited.Contains(pc)))
                {
                    unknownSources.Add(root);
                    Join(root, roots[root]);
                }
        }
        foreach (Block root in candidates)
        {
            if (unknownSources.Contains(root) || !exceptionInputs.TryGetValue(root, out State? state)) continue;
            for (int register = 19; register <= 29; register++)
                roots[root].Registers[register] = state.Registers[register];
        }
    }
}
