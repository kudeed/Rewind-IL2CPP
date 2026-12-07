using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;
using Rewind.Binary;

namespace Rewind.Analysis.Arm64;

/// <summary>
/// C++ exception handling as clang compiles it for AArch64 (the Itanium ABI), turned into the try regions the
/// rest of the pipeline knows from x64.
///
/// IL2CPP writes every managed try as "try { ... } catch (Il2CppExceptionWrapper&amp; e) { ... }". The calls in
/// the try block are listed in the function's exception table with a landing pad: code in the function itself
/// that the unwinder jumps to with the exception in x0 and the matched clause in x1. It calls
/// __cxa_begin_catch, which hands back the wrapper (whose first field is the managed exception), tests the
/// exception's class for each managed catch clause and leaves the C++ handler through __cxa_end_catch, after
/// which the code of the managed catch block runs as ordinary code of the function; or it throws the wrapper on
/// (__cxa_allocate_exception, __cxa_throw). A finally is the same with a handler that only keeps the exception.
///
/// So a landing pad is the handler of a try region, from the pad to the calls of __cxa_end_catch, and the code
/// after each of those is where the handler continues: what a catch funclet's continuation is on x64. The
/// region is the code that leads to the calls the pad protects. Try regions inside one another are not taken
/// apart yet; such a function says so.
/// </summary>
public sealed partial class A64Lifter
{
    private static readonly bool NoWidenedTries = Environment.GetEnvironmentVariable("REWIND_NO_WIDENED_TRIES") != null;
    private static readonly bool NoNestedHandlerEntries = Environment.GetEnvironmentVariable("REWIND_NO_NESTED_HANDLER_ENTRIES") != null;
    private string? _ehFailure;
    private readonly Dictionary<Block, int> _gates = [];
    private readonly Dictionary<Block, (int Region, long Selector, List<int> Lost)> _landings = [];
    private ulong _beginCatch, _endCatch, _allocateException;
    private bool _importsKnown;

    private bool Fail(string why)
    {
        _ehFailure = why;
        return false;
    }

    private void FindUnwindImports()
    {
        if (_importsKnown) return;
        _importsKnown = true;
        if (_image is not ElfImage elf) return;
        foreach (var (stub, name) in elf.ImportStubs)
            switch (name)
            {
                case "__cxa_begin_catch": _beginCatch = stub; break;
                case "__cxa_end_catch": _endCatch = stub; break;
                case "__cxa_allocate_exception": _allocateException = stub; break;
            }
    }

    /// <summary>Branches whose way is known before lifting (a landing pad's test of the clause it was entered for).</summary>
    private readonly HashSet<Block> _decided = [];

    /// <summary>The code a landing pad leads to: clang gives calls separate pads that only jump to one shared handler.</summary>
    internal ulong CanonicalPad(ulong pad)
    {
        for (int hop = 0; hop < 4 && _image.IsMapped(pad, 4); hop++)
        {
            A64Instruction first = A64Decoder.Decode(_image.U32(pad), pad);
            if (first.Op != A64Op.B) break;
            pad = first.Target;
        }
        return pad;
    }

    /// <summary>
    /// Whether a call site holds a call of the program, and not only the runtime's own calls of a handler: the
    /// landing pad of an __cxa_end_catch (where clang has the catch's destructors run when ending the catch
    /// throws) is no try region of the program.
    /// </summary>
    private bool ProtectsProgramCalls(CallSite site)
    {
        for (ulong at = site.Start; at < site.End && _image.IsMapped(at, 4); at += 4)
        {
            A64Instruction i = A64Decoder.Decode(_image.U32(at), at);
            if (i.IsCall && !IsUnwindCall(i)) return true;
        }
        return false;
    }

    private bool IsUnwindCall(in A64Instruction i) =>
        i.Op == A64Op.Bl && i.Target != 0 && (i.Target == _beginCatch || i.Target == _endCatch || i.Target == _allocateException);

    /// <summary>The first instruction after the prologue (stack allocation, register saves, frame pointer).</summary>
    private ulong PrologueEnd(ulong start)
    {
        ulong at = start;
        for (int k = 0; k < 24 && _image.IsMapped(at, 4); k++, at += 4)
        {
            A64Instruction i = A64Decoder.Decode(_image.U32(at), at);
            bool part = (i.Op == A64Op.SubImm && !i.SetFlags && i.Rd == A64Instruction.Sp && i.Rn == A64Instruction.Sp) ||
                        (i.Op is A64Op.Stp or A64Op.Str && i.Rn == A64Instruction.Sp) ||
                        (i.Op == A64Op.AddImm && !i.SetFlags && i.Rd == 29 && i.Rn == A64Instruction.Sp) ||
                        i.Op == A64Op.Nop;
            if (!part) break;
        }
        return at;
    }

    /// <summary>
    /// Builds the try regions of a function whose exception table has landing pads that catch: tags each block
    /// with its region, puts a gate before each region's entry and a landing block before its handler. False
    /// when the shape is not one this handles.
    /// </summary>
    private bool PlanRegions(ItaniumExceptionTable table, List<ulong> pads, Dictionary<Block, A64Block> rawOf, Dictionary<ulong, Block> blockAt)
    {
        foreach (ulong pad in pads)
            if (!blockAt.ContainsKey(pad)) return Fail("landing pad not decoded");
        // A pad that ends a catch before beginning one passes the exception out of a handler it was raised in: it
        // leaves that catch and goes on to the handler around it. That end of a catch ends no handler.
        var passing = new HashSet<Block>();
        foreach (ulong address in pads)
        {
            Block b = blockAt[address];
            for (int hop = 0; hop < 4 && rawOf.TryGetValue(b, out A64Block? raw); hop++)
            {
                if (raw.Instructions.Any(i => i.Op == A64Op.Bl && i.Target == _beginCatch && _beginCatch != 0)) break;
                if (raw.Instructions.Count != 0 && raw.Instructions[^1].Op == A64Op.Bl && raw.Instructions[^1].Target == _endCatch && _endCatch != 0)
                {
                    passing.Add(b);
                    break;
                }
                if (b.Succs.Count != 1) break;
                b = b.Succs[0];
            }
        }
        bool EndsCatch(Block b) => !passing.Contains(b) && rawOf.TryGetValue(b, out A64Block? raw) && raw.Instructions.Count != 0 &&
                                   raw.Instructions[^1].Op == A64Op.Bl && raw.Instructions[^1].Target == _endCatch;
        HashSet<Block> Reach(Block from)
        {
            var seen = new HashSet<Block>();
            var work = new Stack<Block>();
            work.Push(from);
            while (work.Count > 0)
            {
                Block b = work.Pop();
                if (!seen.Add(b) || EndsCatch(b)) continue;
                foreach (Block s in b.Succs) work.Push(s);
            }
            return seen;
        }

        var sites = table.CallSites.Where(c => c.Catches && ProtectsProgramCalls(c)).ToList();
        // All catching LSDA entries may contribute B-only stubs to a shared handler,
        // including entries whose protected range contains only runtime unwind calls.
        var landingPadEntries = table.CallSites.Where(c => c.Catches).Select(c => c.LandingPad).ToHashSet();
        var padSelector = new long[pads.Count];
        for (int i = 0; i < pads.Count; i++)
        {
            var filters = sites.Where(c => CanonicalPad(c.LandingPad) == pads[i]).Select(c => c.Filter).Distinct().ToList();
            if (filters.Count != 1) return Fail("a landing pad entered for different catch clauses");
            padSelector[i] = filters[0];
        }
        // Decide selector branches against all original predecessors at once.
        // A path-local prefix pass would miss callee-saved copies across calls,
        // register compares and W truncation, and could prune an unknown merge
        // before the complete must-analysis ever sees that incoming edge.
        _decided.Clear();
        int additionalSelectorFolds = Arm64LandingPadSelectorFlow.Apply(
            _ctx, _fn, table, rawOf, blockAt, _decided);
        // Capture the actual must-analysis result before diagnostics can observe
        // the graph. The catch-exit relation may reuse only these exact choices,
        // never an arbitrary surviving successor of a native conditional.
        var selectorFoldSuccessors = _decided.ToDictionary(block => block, block => block.Succs.Single());
        if (additionalSelectorFolds != 0)
            ObserveExceptionPlan("landing-selector-constant-flow", () => new {
                folded = additionalSelectorFolds,
                branches = _decided.Select(block => new {
                    pc = $"0x{rawOf[block].Instructions[^1].Address:X}",
                    kept = $"0x{block.Succs.Single().Start:X}"
                }).ToArray()
            });

        // Pads whose code meets belong to one try region: clang gives calls pads of their own where the registers
        // need different fixing up before the shared handler.
        var reach = pads.Select(p => Reach(blockAt[p])).ToList();
        int[] parent = Enumerable.Range(0, pads.Count).ToArray();
        int Find(int x) => parent[x] == x ? x : parent[x] = Find(parent[x]);
        for (int i = 0; i < pads.Count; i++)
            for (int j = i + 1; j < pads.Count; j++)
                if (reach[i].Overlaps(reach[j])) parent[Find(i)] = Find(j);
        var roots = Enumerable.Range(0, pads.Count).Select(Find).Distinct().OrderBy(r => pads[r]).ToList();
        int count = roots.Count;
        int[] regionOfPad = Enumerable.Range(0, pads.Count).Select(i => roots.IndexOf(Find(i))).ToArray();
        int SitesOf(int pad) => sites.Count(c => CanonicalPad(c.LandingPad) == pads[pad]);
        var primary = new int[count];
        for (int t = 0; t < count; t++)
            primary[t] = Enumerable.Range(0, pads.Count).Where(i => regionOfPad[i] == t).OrderByDescending(SitesOf).ThenBy(i => pads[i]).First();
        for (int t = 0; t < count; t++) _fn.TryRegions.Add(new TryRegionInfo { Index = t, Funclet = pads[primary[t]] });
        int RegionOfCall(ulong address)
        {
            foreach (CallSite site in table.CallSites)
                if (address >= site.Start && address < site.End)
                    return site.Catches && ProtectsProgramCalls(site) && pads.IndexOf(CanonicalPad(site.LandingPad)) is int pad and >= 0 ? regionOfPad[pad] : -1;
            return -1;
        }
        var selector = new long[count];
        for (int t = 0; t < count; t++)
        {
            var filters = Enumerable.Range(0, pads.Count).Where(i => regionOfPad[i] == t).Select(i => padSelector[i]).Distinct().ToList();
            if (filters.Count != 1) return Fail("the landing pads of one try region enter different catch clauses");
            selector[t] = filters[0];
        }

        // The other pads of a region: their own code is dropped (the region is entered through its main pad), and
        // what they set before joining it is lost - unless the main pad sets it alike.
        // Use the same retained roots as the later live walk before dropping
        // secondary code. Reach() above stops at end-catch, but a primary
        // handler's normal continuation can still enter a secondary prefix.
        var retainedReach = new HashSet<Block>();
        var retainedWork = new Stack<Block>();
        retainedWork.Push(_fn.Entry);
        foreach (int mainPad in primary) retainedWork.Push(blockAt[pads[mainPad]]);
        while (retainedWork.TryPop(out Block? retained))
            if (retainedReach.Add(retained))
                foreach (Block successor in retained.Succs) retainedWork.Push(successor);
        var dropped = new HashSet<Block>();
        var retainedFramePrefixes = new Dictionary<int, RetainedFrameLandingPrefix>();
        var padLost = new SortedSet<int>[count];
        for (int t = 0; t < count; t++)
        {
            padLost[t] = [];
            HashSet<Block> main = reach[primary[t]];
            var others = Enumerable.Range(0, pads.Count).Where(i => regionOfPad[i] == t && i != primary[t]).ToList();
            var mainOwn = new HashSet<Block>(main);
            foreach (int other in others) mainOwn.ExceptWith(reach[other]);
            var mainWrites = new Dictionary<int, uint>();
            foreach (Block b in mainOwn)
                foreach (A64Instruction ins in rawOf[b].Instructions)
                    foreach (int v in WrittenVariables(ins))
                        mainWrites[v] = ins.Word;
            // Inspect the complete secondary-private set before any effect or
            // register proof. Its first block can contain an effect while a
            // later block is still entered by retained ordinary control flow.
            foreach (int other in others)
                foreach (Block b in reach[other])
                {
                    if (!main.Contains(b) && retainedReach.Contains(b))
                    {
                        ObserveExceptionPlan("secondary-pad-retained-entry", () => new {
                            region = t, pad = $"0x{pads[other]:X}", block = $"0x{b.Start:X}"
                        });
                        return Fail("a secondary landing pad prefix is also reached by retained control flow");
                    }
                }
            bool HasUnprovedEffects(Block prefix) => rawOf[prefix].Instructions.Any(i =>
                i.Op is not (A64Op.Nop or A64Op.B) &&
                !(i.Op == A64Op.Orr && !i.SetFlags && i.Rn == A64Instruction.Zr &&
                  i.Amount == 0 && i.Rd < 31) &&
                !(i.Op == A64Op.AddImm && !i.SetFlags && i.Imm == 0 && i.Rd < 31) &&
                !(i.Op == A64Op.MovZ && i.Rd < 31));
            foreach (int other in others)
            {
                Block[] otherPrivate = reach[other].Where(block => !main.Contains(block)).ToArray();
                Block[] primaryPrivate = main.Where(block => !reach[other].Contains(block)).ToArray();
                // Replacement is a relation between landing-pad entries, even
                // when the other entry is already the shared suffix and has no
                // private block to visit. A missing side is not an effect proof.
                bool EquivalentCompletePrefix()
                {
                    // A complete existing setup proof may replace this whole
                    // private prefix by the retained primary prefix: it compares
                    // every GP definition and the exact ordered STR X0,[SP,#imm]
                    // stream on both paths. A matching store word alone is not
                    // that proof, nor permission for arbitrary memory effects.
                    foreach (Block b in otherPrivate)
                        foreach (A64Instruction instruction in rawOf[b].Instructions)
                            foreach (int variable in WrittenVariables(instruction))
                                if (mainWrites.TryGetValue(variable, out uint expected) && expected != instruction.Word &&
                                    Arm64LandingPadSelectorSetup.Equivalent(
                                        _image, _fn, selector[t], variable, expected, instruction,
                                        blockAt[pads[primary[t]]], mainOwn, blockAt[pads[other]],
                                        reach[other], main, landingPadEntries, rawOf)) return true;
                    return false;
                }
                // Replacing a secondary route may also introduce effects
                // from the primary. Inspect both paths relative to this
                // other pad, including primary blocks shared with a third
                // pad. Same-width copies alone prove no store equivalence.
                // This gate never depends on the number of folded branches.
                CatchExitPrefixRelation? catchExit = null;
                if ((otherPrivate.Any(HasUnprovedEffects) || primaryPrivate.Any(HasUnprovedEffects)) &&
                    !EquivalentCompletePrefix())
                {
                    RetainedFrameLandingPrefix? retained = ProveRetainedFrameLandingPrefix(t,
                        blockAt[pads[primary[t]]], blockAt[pads[other]], primaryPrivate, otherPrivate,
                        table, regionOfPad, landingPadEntries, rawOf, blockAt, selectorFoldSuccessors);
                    if (retained != null)
                    {
                        retainedFramePrefixes.Add(t, retained);
                        continue; // This exact alternate store remains live; it is not an equivalent prefix.
                    }
                    catchExit = ProveCatchExitPrefix(t, selector[t], blockAt[pads[primary[t]]], blockAt[pads[other]],
                        primaryPrivate, otherPrivate, table, sites, pads, regionOfPad, primary, reach,
                        landingPadEntries, rawOf, blockAt, selectorFoldSuccessors);
                    if (catchExit == null)
                        return Fail("secondary landing pad prefix has unproved effects after selector folding");
                    ObserveExceptionPlan("catch-exit-prefix-equivalent", () => new {
                        schema = "managed-catch-exit-prefix-relation-v1", region = t, selector = selector[t],
                        primary_pad = $"0x{pads[primary[t]]:X}", other_pad = $"0x{pads[other]:X}",
                        inner_region = catchExit.InnerRegion, saved_selector_register = catchExit.SelectorRegister,
                        passing_end_catch = $"0x{catchExit.PassingEnd:X}", normal_end_catch = $"0x{catchExit.NormalEnd:X}",
                        common_begin_catch = $"0x{catchExit.CommonBegin:X}",
                        interpretation = "Existing managed catch lowering; native clobbers are dead before observation. No helper purity claim."
                    });
                }
                // The old per-instruction check below only sees writes made by
                // the secondary. A primary-only definition would overwrite an
                // incoming value on that route; LostRegister at the landing is
                // then overwritten too. No capture or liveness proof covers it.
                HashSet<int> otherWrites = otherPrivate.SelectMany(block => rawOf[block].Instructions)
                    .SelectMany(WrittenVariables).ToHashSet();
                int[] unmatchedPrimaryWrites = primaryPrivate.SelectMany(block => rawOf[block].Instructions)
                    .SelectMany(WrittenVariables).Where(variable => !otherWrites.Contains(variable)).Distinct().Order().ToArray();
                if (unmatchedPrimaryWrites.Length != 0 &&
                    (catchExit == null || unmatchedPrimaryWrites.Any(variable => !catchExit.CoversPrimaryWrite(variable))))
                {
                    ObserveExceptionPlan("pad-primary-register-setup-unmatched", () => new {
                        region = t, selector = selector[t], primary_pad = $"0x{pads[primary[t]]:X}",
                        other_pad = $"0x{pads[other]:X}", variables = unmatchedPrimaryWrites,
                        primary_blocks = primaryPrivate.Select(block => new { block.Id,
                            start = $"0x{block.Start:X}", end = $"0x{block.End:X}" }).ToArray(),
                        other_blocks = otherPrivate.Select(block => new { block.Id,
                            start = $"0x{block.Start:X}", end = $"0x{block.End:X}" }).ToArray()
                    });
                    return Fail("the landing pads of one try region set up registers differently");
                }
                foreach (Block b in otherPrivate)
                {
                    dropped.Add(b);
                    foreach (A64Instruction ins in rawOf[b].Instructions)
                        foreach (int v in ins.IsCall ? [] : WrittenVariables(ins))
                        {
                            if (mainWrites.TryGetValue(v, out uint word))
                            {
                                if (word != ins.Word && !Arm64LandingPadSelectorSetup.Equivalent(
                                        _image, _fn, selector[t], v, word, ins, blockAt[pads[primary[t]]], mainOwn,
                                        blockAt[pads[other]], reach[other], main, landingPadEntries, rawOf))
                                {
                                    ObserveExceptionPlan("pad-register-setup-mismatch", () => new {
                                        region = t, selector = selector[t], variable = v,
                                        primary_pad = $"0x{pads[primary[t]]:X}", other_pad = $"0x{pads[other]:X}",
                                        expected_word = $"{word:X8}", actual_word = $"{ins.Word:X8}",
                                        actual_pc = $"0x{ins.Address:X}", actual_op = ins.Op.ToString(),
                                        main_writers = mainOwn.SelectMany(block => rawOf[block].Instructions)
                                            .Where(instruction => WrittenVariables(instruction).Contains(v))
                                            .Select(instruction => new { pc = $"0x{instruction.Address:X}",
                                                word = $"{instruction.Word:X8}", op = instruction.Op.ToString(),
                                                instruction.Rd, instruction.Rn, instruction.Rm,
                                                instruction.Is64, instruction.Imm }).ToArray(),
                                        primary_blocks = mainOwn.Select(block => new { block.Id,
                                            start = $"0x{block.Start:X}", end = $"0x{block.End:X}" }).ToArray(),
                                        other_blocks = reach[other].Where(block => !main.Contains(block)).Select(block => new {
                                            block.Id, start = $"0x{block.Start:X}", end = $"0x{block.End:X}" }).ToArray()
                                    });
                                    return Fail("the landing pads of one try region set up registers differently");
                                }
                                continue;
                            }
                            padLost[t].Add(v);
                        }
                }
            }
        }

        // Code reached neither from the entry nor from a landing pad - the ways the settled tests leave - is gone.
        var live = new HashSet<Block>();
        var walk = new Stack<Block>();
        walk.Push(_fn.Blocks[0]);
        for (int t = 0; t < count; t++) walk.Push(blockAt[pads[primary[t]]]);
        foreach (RetainedFrameLandingPrefix prefix in retainedFramePrefixes.Values) walk.Push(prefix.Alternate);
        while (walk.Count > 0)
        {
            Block b = walk.Pop();
            if (dropped.Contains(b) || !live.Add(b)) continue;
            foreach (Block s in b.Succs) walk.Push(s);
        }
        foreach (Block b in _fn.Blocks)
            if (!live.Contains(b)) dropped.Add(b);
        var parentBlocks = _fn.Blocks.Where(b => !dropped.Contains(b)).ToList();
        var deadPredecessors = UnreachableExceptionPredecessors(_fn.Entry,
            primary.Select(index => blockAt[pads[index]])
                .Concat(retainedFramePrefixes.Values.Select(prefix => prefix.Alternate)), dropped);

        // The handlers: from each landing pad up to where it ends the catch.
        var handlerOf = new Dictionary<Block, int>();
        var continuations = new List<Block>[count];
        for (int t = 0; t < count; t++)
        {
            continuations[t] = [];
            Block pad = blockAt[pads[primary[t]]];
            var work = new Stack<Block>();
            work.Push(pad);
            if (retainedFramePrefixes.TryGetValue(t, out RetainedFrameLandingPrefix? retainedPrefix))
                work.Push(retainedPrefix.Alternate);
            while (work.Count > 0)
            {
                Block b = work.Pop();
                if (handlerOf.TryGetValue(b, out int other))
                {
                    if (other != t) return Fail($"two handlers share code (0x{b.Start:X})");
                    continue;
                }
                handlerOf[b] = t;
                bool ends = EndsCatch(b);
                foreach (Block s in b.Succs)
                    if (ends)
                    {
                        if (!continuations[t].Contains(s)) continuations[t].Add(s);
                    }
                    else work.Push(s);
            }
        }
        var handlerCalls = new List<(int Handler, int Region)>();
        foreach (var (b, t) in handlerOf)
        {
            if (b.Preds.FirstOrDefault(p => !handlerOf.ContainsKey(p) && !dropped.Contains(p)) is { } outsider)
                return Fail($"a handler is also reached by the function's own code (0x{b.Start:X} from 0x{outsider.Start:X})");
            foreach (A64Instruction ins in rawOf[b].Instructions)
                if (ins.IsCall && !IsUnwindCall(ins) && RegionOfCall(ins.Address) is int u and >= 0) handlerCalls.Add((t, u));
        }
        for (int t = 0; t < count; t++)
            if (continuations[t].Any(handlerOf.ContainsKey)) return Fail("a catch continues inside a handler");

        // A conditional block may start with an unprotected call and saving its result,
        // then branch to two protected paths (including a cold managed throw). Give the
        // branch its own block before computing the common dominator of those paths.
        // Keep handler blocks intact: their clause-selection proof uses the original
        // comparison/branch block, and continuations still enter the original prefix.
        if (!SplitUnprotectedBranchPrefixes(parentBlocks, handlerOf, rawOf, blockAt, RegionOfCall)) return false;

        // Which regions the calls of each block of the function's own code belong to (-1: none).
        var callRegions = new Dictionary<Block, HashSet<int>>();
        foreach (Block b in parentBlocks)
        {
            if (handlerOf.ContainsKey(b) || !rawOf.TryGetValue(b, out A64Block? raw)) continue;
            foreach (A64Instruction ins in raw.Instructions)
            {
                if (!ins.IsCall || IsUnwindCall(ins)) continue;
                if (!callRegions.TryGetValue(b, out HashSet<int>? set)) callRegions[b] = set = [];
                set.Add(RegionOfCall(ins.Address));
            }
        }
        // (A call that no landing pad protects cannot throw, or is outside every try: either way it belongs to no region.)
        if (callRegions.Values.Any(s => s.Count(r => r >= 0) > 1)) return Fail("a block mixes calls of different try regions");
        var protectedCalls = new List<Block>[count];
        for (int t = 0; t < count; t++)
            protectedCalls[t] = callRegions.Where(kv => kv.Value.Contains(t)).Select(kv => kv.Key).ToList();

        // Control flow of the function's own code, with the exceptional edges from protected calls to where
        // their handler continues.
        var own = parentBlocks.Where(b => !handlerOf.ContainsKey(b)).ToList();
        var ownSet = new HashSet<Block>(own);
        var succs = new Dictionary<Block, List<Block>>();
        var preds = new Dictionary<Block, List<Block>>();
        foreach (Block b in own)
        {
            succs[b] = b.Succs.Where(ownSet.Contains).ToList();
            preds[b] = b.Preds.Where(ownSet.Contains).ToList();
        }
        for (int t = 0; t < count; t++)
            foreach (Block from in protectedCalls[t])
                foreach (Block to in continuations[t])
                    if (ownSet.Contains(to) && !succs[from].Contains(to))
                    {
                        succs[from].Add(to);
                        preds[to].Add(from);
                    }
        Dictionary<Block, Block> idom = X64Lifter.Dominators(own[0], succs, preds);
        bool Dominates(Block a, Block b)
        {
            for (Block? x = b; x != null; x = idom.TryGetValue(x, out Block? up) && !ReferenceEquals(up, x) ? up : null)
                if (ReferenceEquals(x, a)) return true;
            return false;
        }

        var found = new List<(int Region, Block Entry, HashSet<Block> Body)>();
        for (int t = 0; t < count; t++)
        {
            List<Block> must = protectedCalls[t];
            if (must.Count == 0 || must.Any(b => !idom.ContainsKey(b))) continue; // nothing in it can raise an exception
            Block entry = must[0];
            foreach (Block b in must.Skip(1))
                while (!Dominates(entry, b)) entry = idom[entry];
            HashSet<Block> Body(Block start)
            {
                var blocks = new HashSet<Block>(must) { start };
                var work = new Stack<Block>(must);
                while (work.Count > 0)
                {
                    Block b = work.Pop();
                    if (ReferenceEquals(b, start)) continue;
                    foreach (Block p in preds[b])
                        if (!continuations[t].Contains(p) && Dominates(start, p) && blocks.Add(p)) work.Push(p);
                }
                return blocks;
            }
            var body = Body(entry);
            // A way into the protected code that passes by its first block (code the compiler shares between
            // two paths, a branch around the first call): the try statement starts higher up, where all the ways
            // in meet.
            for (int round = 0; round < 8 && !NoWidenedTries; round++)
            {
                Block? stray = null;
                foreach (Block b in body)
                {
                    if (ReferenceEquals(b, entry)) continue;
                    foreach (Block p in preds[b])
                        if (!body.Contains(p) && !continuations[t].Contains(p)) { stray = p; break; }
                    if (stray != null) break;
                }
                if (stray == null) break;
                Block widened = entry;
                for (int guard = 0; guard < 256 && !Dominates(widened, stray) && idom.TryGetValue(widened, out Block? up) && !ReferenceEquals(up, widened); guard++)
                    widened = up;
                if (!Dominates(widened, stray) || ReferenceEquals(widened, entry)) break;
                entry = widened;
                body = Body(entry);
            }
            if (body.Any(continuations[t].Contains)) return Fail("the catch continues inside its own try region");
            if (ReferenceEquals(entry, own[0])) return Fail("try region entry not found");
            found.Add((t, entry, body));
        }

        // Outermost first: a region's code is carved out of the scope its try statement is in.
        var made = new List<(int Region, Block Entry, HashSet<Block> Body)>();
        foreach (var (t, entry, body) in found.OrderByDescending(f => f.Body.Count))
        {
            int outer = entry.Scope;
            if (body.Any(b => b.Scope != outer)) return Fail("try regions overlap");
            // A handler of a try statement nested in this one runs inside it too: where it continues (the
            // shared code of a finally, say) is no way in from outside. (Funclets elsewhere; here pads are inline.)
            bool NestedHandler(Block p) => !NoNestedHandlerEntries && handlerOf.TryGetValue(p, out int u) && u != t &&
                                           found.Any(f => f.Region == u && f.Body.IsSubsetOf(body));
            foreach (Block b in body)
                foreach (Block p in b.Preds)
                {
                    if (body.Contains(p)) continue;
                    // LiftCore removes these same unreachable predecessors after
                    // gate insertion. They cannot be another way into this try.
                    if (deadPredecessors.Contains(p))
                    {
                        ObserveExceptionPlan("discarded-unreachable-predecessor-ignored", () => new {
                            region = t, entry = $"0x{entry.Start:X}", block = $"0x{b.Start:X}",
                            predecessor = $"0x{p.Start:X}", reachable_from_retained_entry_or_pad = false
                        });
                        continue;
                    }
                    if (!ReferenceEquals(b, entry) && NestedHandler(p)) continue;
                    if (!ReferenceEquals(b, entry))
                    {
                        ObserveExceptionPlan("multiple-region-entries", () => new {
                            region = t, entry = $"0x{entry.Start:X}", block = $"0x{b.Start:X}",
                            predecessor = $"0x{p.Start:X}", predecessor_is_handler = handlerOf.ContainsKey(p),
                            predecessor_is_continuation = continuations[t].Contains(p),
                            predecessor_is_own_code = ownSet.Contains(p)
                        });
                        return Fail("try region entered in several places" + (Environment.GetEnvironmentVariable("REWIND_EH_DEBUG") != null ? $" (0x{b.Start:X} from 0x{p.Start:X}, entry 0x{entry.Start:X}, pred is {(handlerOf.ContainsKey(p) ? "a handler block" : continuations[t].Contains(p) ? "a continuation" : ownSet.Contains(p) ? "own code" : "other")})" : ""));
                    }
                }
            foreach (Block b in body) b.Scope = 2 * t;
            _fn.TryRegions[t].Outer = outer;
            made.Add((t, entry, body));
        }
        // Every call a region protects is inside it (and not in one nested in it that catches for itself).
        foreach (var (b, regions) in callRegions)
            foreach (int r in regions)
                if (r >= 0 && b.Scope != 2 * r)
                {
                    ObserveExceptionPlan("protected-call-outside-region", () => new {
                        region = r, actual_scope = b.Scope, block = b.Id,
                        start = $"0x{b.Start:X}", end = $"0x{b.End:X}",
                        regions = callRegions[b].ToArray(),
                        planned = found.Select(plan => new { region = plan.Region,
                            entry = $"0x{plan.Entry.Start:X}",
                            blocks = plan.Body.Select(part => part.Id).ToArray() }).ToArray()
                    });
                    return Fail("a protected call outside its try region");
                }
        bool Encloses(int region, int scope)
        {
            for (int s = scope, guard = 0; s >= 0 && guard < 64; guard++, s = _fn.TryRegions[s >> 1].Outer)
                if (s == 2 * region) return true;
            return false;
        }
        // A handler's own calls are protected by a region around its try statement, if by any.
        foreach (var (handler, region) in handlerCalls)
            if (!Encloses(region, _fn.TryRegions[handler].Outer))
            {
                ObserveExceptionPlan("try-inside-catch", () => new {
                    handler, region, actual_outer = _fn.TryRegions[handler].Outer,
                    planned = found.Select(plan => new { region = plan.Region,
                        entry = $"0x{plan.Entry.Start:X}", outer = _fn.TryRegions[plan.Region].Outer,
                        blocks = plan.Body.Select(part => part.Id).ToArray() }).ToArray(),
                    handler_blocks = handlerOf.Where(pair => pair.Value == handler).Select(pair => new {
                        pair.Key.Id, start = $"0x{pair.Key.Start:X}", end = $"0x{pair.Key.End:X}" }).ToArray()
                });
                return Fail("try inside a catch clause");
            }

        foreach (var (t, entry, body) in made)
        {
            // Callee-saved registers the protected code writes: the unwinder gives the handler their values as
            // they were at the call that raised the exception, which one path into the handler cannot say.
            var lost = new SortedSet<int>(padLost[t]);
            foreach (Block b in body)
                foreach (A64Instruction ins in rawOf[b].Instructions)
                {
                    for (byte r = 19; r <= 29; r++)
                        if (A64Cfg.Writes(ins, r)) lost.Add(r);
                    if (A64Cfg.IsFpDestination(ins) && ins.Rd is >= 8 and < 16)
                        for (int lane = 0; lane < 2; lane++) lost.Add(LaneVar(ins.Rd, lane));
                    if (ins.Vector && ins.Op is A64Op.Ldr or A64Op.Ldp or A64Op.LdrLit)
                        foreach (byte v in ins.Op == A64Op.Ldp ? new[] { ins.Rd, ins.Ra } : new[] { ins.Rd })
                            if (v is >= 8 and < 16)
                                for (int lane = 0; lane < 2; lane++) lost.Add(LaneVar(v, lane));
                }

            PlanExceptionScalarStates(t, lost, table, pads, regionOfPad, primary, reach,
                rawOf, blockAt, handlerOf, dropped, RegionOfCall);
            if (retainedFramePrefixes.TryGetValue(t, out RetainedFrameLandingPrefix? retainedPrefix) &&
                !PlanRetainedFramePrefixChoice(t, retainedPrefix, table, rawOf, handlerOf, dropped, RegionOfCall))
                return Fail("secondary landing pad prefix has unproved effects after selector folding");
            var gate = new Block { Id = _fn.Blocks.Count, Start = entry.Start, End = entry.Start, Scope = _fn.TryRegions[t].Outer };
            _fn.Blocks.Add(gate);
            var landing = new Block { Id = _fn.Blocks.Count, Start = pads[primary[t]], End = pads[primary[t]], Scope = 2 * t + 1 };
            _fn.Blocks.Add(landing);
            // The entry edges were checked before any gates were inserted. An outer region can share
            // this entry, in which case its new gate now owns the incoming edge. Use the current edges
            // so the nested gate stays reachable; backedges from this region's body still bypass it.
            var outside = entry.Preds.Where(p => !body.Contains(p)).Distinct().ToList();
            foreach (Block p in outside)
                for (int i = 0; i < p.Succs.Count; i++)
                    if (ReferenceEquals(p.Succs[i], entry))
                    {
                        p.Succs[i] = gate;
                        gate.Preds.Add(p);
                    }
            entry.Preds.RemoveAll(outside.Contains);
            gate.Succs.Add(landing);
            landing.Preds.Add(gate);
            gate.Succs.Add(entry);
            entry.Preds.Add(gate);
            Block pad = blockAt[pads[primary[t]]];
            if (retainedPrefix != null)
            {
                landing.Succs.Add(retainedPrefix.Alternate);
                retainedPrefix.Alternate.Preds.Add(landing);
            }
            landing.Succs.Add(pad);
            pad.Preds.Add(landing);
            _gates[gate] = t;
            _landings[landing] = (t, selector[t], lost.ToList());
        }
        foreach (var (b, t) in handlerOf) b.Scope = 2 * t + 1;
        return true;
    }

    /// <summary>A branch whose way was settled before lifting: a plain jump to the one successor left.</summary>
    private bool LiftDecided(Block block)
    {
        if (!_decided.Contains(block) || block.Succs.Count != 1) return false;
        _b.Raw(Op.Jump, VT.None);
        return true;
    }

    /// <summary>The variables an instruction writes: general registers, and all four lanes of a SIMD/FP register it sets.</summary>
    private static IEnumerable<int> WrittenVariables(A64Instruction ins)
    {
        for (byte r = 0; r <= 30; r++)
            if (A64Cfg.Writes(ins, r)) yield return r;
        var vectors = new List<byte>();
        if (A64Cfg.IsFpDestination(ins)) vectors.Add(ins.Rd);
        if (ins.Vector && ins.Op is A64Op.Ldr or A64Op.Ldp or A64Op.LdrLit)
        {
            vectors.Add(ins.Rd);
            if (ins.Op == A64Op.Ldp) vectors.Add(ins.Ra);
        }
        foreach (byte v in vectors)
            for (int lane = 0; lane < 4; lane++) yield return LaneVar(v, lane);
    }

    /// <summary>The gate of a try region: "was an exception raised in the region?", the way into the handler.</summary>
    private void LiftGate(Block block, int region)
    {
        _b.CurrentAddr = block.Start;
        Node raised = _b.Raw(Op.Idiom, VT.I1);
        raised.Imm = (long)IdiomKind.TryEntry;
        raised.Aux = region;
        _b.Raw(Op.Branch, VT.None, raised);
    }

    /// <summary>
    /// Entering a landing pad: the exception in x0 (only handed to __cxa_begin_catch), the clause in x1, the
    /// scratch registers undefined, the callee-saved registers the region changes lost.
    /// </summary>
    private void LiftLanding(Block block, (int Region, long Selector, List<int> Lost) landing)
    {
        _b.CurrentAddr = block.Start;
        Clobber();
        SetVar(1, C(VT.I64, landing.Selector));
        foreach (int variable in landing.Lost)
        {
            if (ReadExceptionScalar(landing.Region, variable)) continue;
            Node lost = _b.Raw(Op.Idiom, VarTypes[variable]);
            lost.Imm = (long)IdiomKind.LostRegister;
            lost.Aux = variable;
            SetVar(variable, lost);
        }
        if (_exceptionScalarStates.TryGetValue((landing.Region, LandingPrefixChoice), out ExceptionScalarState? prefixChoice))
        {
            Node choice = _b.Load(prefixChoice.Address, VT.I32);
            prefixChoice.RecordRead(choice);
            _b.Raw(Op.Branch, VT.None, _b.Raw(Op.CmpNe, VT.I1, choice, C(VT.I32, 0)));
        }
        else _b.Raw(Op.Jump, VT.None);
    }

    /// <summary>What a call leaves undefined: the scratch registers, the flags, the upper halves of v8-v15.</summary>
    private void Clobber()
    {
        for (int r = 0; r <= 18; r++) SetVar(r, _b.Undef(VT.I64));
        SetVar(30, _b.Undef(VT.I64));
        for (int v = 0; v < 32; v++)
        {
            if (v is < 8 or >= 16)
            {
                SetLane(v, 0, _b.Undef(VT.I32));
                SetLane(v, 1, _b.Undef(VT.I32));
            }
            SetLane(v, 2, _b.Undef(VT.I32));
            SetLane(v, 3, _b.Undef(VT.I32));
        }
        SetVar(VarFlags, _b.Undef(VT.Flags));
    }

    /// <summary>The runtime's own calls in a handler: they stand for the catch and are not calls of the program.</summary>
    private bool LiftUnwindCall(in A64Instruction i)
    {
        if (!IsUnwindCall(i) || (_block.Scope & 1) == 0 || _block.Scope < 0) return false;
        int region = _block.Scope >> 1;
        Clobber();
        if (i.Target == _beginCatch)
        {
            // The caught object: the wrapper, whose first field is the managed exception.
            Node wrapper = _b.Raw(Op.Idiom, VT.I64);
            wrapper.Imm = (long)IdiomKind.CaughtWrapper;
            wrapper.Aux = region;
            SetVar(0, wrapper);
        }
        else if (i.Target == _allocateException)
        {
            // The copy of the wrapper that "throw e" throws: memory of its own, like the frame slot MSVC uses.
            SetVar(0, _b.Add(Var(VarSp), C(VT.I64, -0x300000 - 0x1000L * region)));
        }
        return true;
    }
}
