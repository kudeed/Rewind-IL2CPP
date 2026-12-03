using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Passes;

/// <summary>
/// Gives each lifetime of a reused stack slot a place of its own.
///
/// The C++ compiler puts locals whose lifetimes do not overlap into the same stack memory: a struct of one type,
/// and later a struct of another type in the same bytes. Read as one object, that memory holds two different
/// types. Here the accesses to a stack object are grouped by which writes their reads see (reaching definitions,
/// per piece of the object, with every access that spans several pieces tying them together); each group after
/// the first moves to fresh stack memory. No group can observe another's data, so the program means the same.
/// Applied only to the objects the high-level form found contradictory.
///
/// The same goes for the memory above the return address, the space the caller set aside for the function (the
/// home slots of the register arguments, the stack arguments): the compiler keeps locals there as well, a spilled
/// "this" in one place, an enum to box and then a caught exception in the next. What that memory held on entry
/// is a stack argument, though: a group that reads it stays where the caller put it.
/// </summary>
public static class StackSplitting
{
    private static readonly bool BelowOnly = Environment.GetEnvironmentVariable("REWIND_NO_CALLER_SLOTS") != null;
    private static readonly bool KeepTopHalves = Environment.GetEnvironmentVariable("REWIND_NO_TOP_HALVES") != null;

    /// <summary>
    /// A stack address goes into a stack slot the compiler also writes 32 bits at a time (an outgoing argument:
    /// an address for one call, an int for the next); as values, the slot is two cells, and the address is cut
    /// in two - "address >> 32" here, "trunc(rsp) + c" (no stack address any more) for the bottom. Where paths
    /// meet the cells are merged, and every later call is handed the two halves joined as what the slot
    /// "holds". True when that is all that happens to the top half: followed through narrowing, merging and
    /// joining, every use is an input of a call that does not take it - or takes the bottom half of the slot
    /// only (an int, a float), where it is the top half of the joined value. The address then went nowhere,
    /// and is not kept in a value after all.
    /// </summary>
    internal static bool TopHalfEndsNowhere(Node user, int input, Function fn, Func<Node, int, int>? escapeExtent,
        Func<Node, int, bool>? lowHalfOnly, ref Dictionary<Node, List<(Node User, int Input)>>? uses)
    {
        if (user.Op != Op.ShrU || input != 0 || !user.In[1].IsConstValue(32) || escapeExtent == null) return false;
        uses ??= UsesOf(fn);
        // What is followed: the half itself (32 bits; the shift before it is narrowed counts as that), and
        // 64-bit values that have it as their top half.
        var seen = new HashSet<Node> { user };
        var work = new Stack<(Node Value, bool Joined)>();
        work.Push((user, false));
        while (work.Count > 0)
        {
            var (value, joined) = work.Pop();
            if (!uses.TryGetValue(value, out var users)) continue;
            foreach (var (by, at) in users)
            {
                bool next;
                if (by.Op is Op.Call or Op.TailCall)
                {
                    if (escapeExtent(by, at) == StackPromotion.NotTaken) continue;
                    if (joined && lowHalfOnly != null && lowHalfOnly(by, at)) continue;
                    return false;
                }
                else if (by.Op == Op.Phi) next = joined;
                else if (by.Op == Op.Trunc && ReferenceEquals(value, user)) next = false; // the shifted address, narrowed: the half
                else if (by.Op == Op.Trunc && joined && by.Type.Bits() <= 32) continue;  // the bottom half of a joined value: not this
                else if (by.Op == Op.Concat && !joined && at == 0 && !ReferenceEquals(value, user)) next = true;
                else return false;
                if (seen.Count > 512) return false;
                if (seen.Add(by)) work.Push((by, next));
            }
        }
        return true;
    }

    private static Dictionary<Node, List<(Node User, int Input)>> UsesOf(Function fn)
    {
        var found = new Dictionary<Node, List<(Node User, int Input)>>();
        void Note(Node n)
        {
            for (int i = 0; i < n.In.Length; i++)
            {
                if (!found.TryGetValue(n.In[i], out var list)) found[n.In[i]] = list = [];
                list.Add((n, i));
            }
        }
        foreach (Block b in fn.Blocks)
        {
            foreach (Node phi in b.Phis)
                if (!phi.Dead) Note(phi);
            foreach (Node n in b.Nodes)
                if (!n.Dead) Note(n);
        }
        return found;
    }

    private static readonly bool NoUntakenLoads = Environment.GetEnvironmentVariable("REWIND_NO_UNTAKEN_LOADS") != null;

    /// <summary>Every use of the value is an input of a call that does not take it.</summary>
    private static bool OnlyUntaken(Node load, Function fn, Func<Node, int, int> escapeExtent, ref Dictionary<Node, List<(Node User, int Input)>>? uses)
    {
        uses ??= UsesOf(fn);
        if (!uses.TryGetValue(load, out var users) || users.Count == 0) return false;
        foreach (var (user, input) in users)
            if (user.Op is not (Op.Call or Op.TailCall) || escapeExtent(user, input) != StackPromotion.NotTaken) return false;
        return true;
    }

    private static readonly bool NoMergedArguments = Environment.GetEnvironmentVariable("REWIND_NO_MERGED_ARGUMENTS") != null;

    /// <summary>
    /// One call reached from several paths, each with a stack object of its own to hand over: the address the
    /// call takes is merged from theirs. Where that is all the merged address is for - every use is an input of
    /// a call that reaches a known number of bytes through it - the calls that take it; null otherwise. The
    /// address is then kept in no value that could be used elsewhere: each call reads or writes one of the
    /// objects, and which one is the only thing not known.
    /// </summary>
    internal static List<(Node Call, int Input, int Extent)>? MergedArgument(Node phi, Function fn, Func<Node, int, int>? escapeExtent,
        ref Dictionary<Node, List<(Node User, int Input)>>? uses)
    {
        if (NoMergedArguments || escapeExtent == null || phi.Op != Op.Phi) return null;
        uses ??= UsesOf(fn);
        if (!uses.TryGetValue(phi, out var users) || users.Count == 0 || users.Count > 8) return null;
        var calls = new List<(Node Call, int Input, int Extent)>();
        foreach (var (by, at) in users)
        {
            if (by.Op != Op.Call || by.Block == null) return null;
            int extent = escapeExtent(by, at);
            if (extent <= 0) return null;
            calls.Add((by, at, extent));
        }
        return calls;
    }

    /// <summary>A merged address used exclusively for direct, fixed-width reads and writes.</summary>
    private static List<(Node User, int Extent, bool Reads, bool Writes)>? MergedMemory(Node phi, Function fn,
        ref Dictionary<Node, List<(Node User, int Input)>>? uses)
    {
        uses ??= UsesOf(fn);
        var graph = uses;
        var accesses = new List<(Node, int, bool, bool)>();
        var terminals = new HashSet<Node>();
        var active = new HashSet<Node>();
        var finished = new HashSet<Node>();
        // A second address phi still selects an original address. Follow its
        // complete use closure, but never infer a footprint from an arithmetic,
        // call, cycle, escaping value or only some of its consumers.
        bool Visit(Node value)
        {
            if (finished.Contains(value)) return true;
            if (value.Op != Op.Phi || value.Type != VT.I64 || value.Block == null ||
                value.In.Length != value.Block.Preds.Count || !active.Add(value) ||
                active.Count + finished.Count > 64 ||
                !graph.TryGetValue(value, out var users) || users.Count is < 1 or > 32) return false;
            foreach (var (by, input) in users)
            {
                if (by.Op == Op.Phi)
                {
                    if (!Visit(by)) return false;
                    continue;
                }
                if (input != 0 || by.Block == null) return false;
                if (by.Op == Op.Load && by.In.Length == 1 && by.Type.Bytes() is > 0 and <= 16)
                {
                    if (terminals.Add(by)) accesses.Add((by, by.Type.Bytes(), true, false));
                }
                else if (by.Op == Op.Store && by.In.Length == 2 && by.In[1].Type.Bytes() is > 0 and <= 16)
                {
                    if (terminals.Add(by)) accesses.Add((by, by.In[1].Type.Bytes(), false, true));
                }
                else return false;
                if (accesses.Count > 32) return false;
            }
            active.Remove(value);
            finished.Add(value);
            return true;
        }
        return Visit(phi) && accesses.Count != 0 ? accesses : null;
    }

    /// <summary>When set, told what was decided for each object (for debugging).</summary>
    public static Action<string>? Trace;
    public static bool Detail = Environment.GetEnvironmentVariable("REWIND_SPLIT_DETAIL") != null;

    private sealed class Access(Node user, int input, int start, int end, bool uses, bool defines)
    {
        public Node User = user;
        public int Input = input;
        public int Start = start, End = end;
        public bool Uses = uses, Defines = defines;
        // The pointer is derived at User, but its original memory event is At.
        // An indexed store is only a weak definition of this bounded range.
        public bool BoundedDerived;
        public int Id;
        /// <summary>
        /// For a way into a merged address (User: the merged value, Input: the way in): the call the merged
        /// address is handed to. The access happens there, and only when that way was taken - so what it writes
        /// adds to what the object may hold and replaces nothing.
        /// </summary>
        public Node? At;
        public Node Where => At ?? User;
        /// <summary>
        /// Set where the access can be told to one way in: the block that way comes from. The call stands in the
        /// block the ways meet in with nothing written to the object before it, and that block leads nowhere
        /// else - so what the call finds in the object is what was there at the end of that block, and what it
        /// writes is written on that way only. The access is then counted there, like any other.
        /// </summary>
        public Block? Path;
    }

    /// <summary>Splits the stack objects covering <paramref name="offsets"/>; returns how many lifetimes moved.</summary>
    /// <param name="removable">True for a call that does nothing but write the memory behind that input (a fill, the destination of a copy).</param>
    /// <param name="lenient">
    /// Objects (by the offset the high-level form named) where a read that only goes to call inputs no call takes is
    /// no read: slots of a number that held a struct or another number for a while. Elsewhere such a read still ties
    /// what it sees together (a struct copied through a temporary keeps the type the call it ends at gives it).
    /// </param>
    public static int Run(Function fn, IEnumerable<int> offsets, Func<Node, int, int>? escapeExtent = null, Func<Node, int, bool>? writesOnly = null,
        Func<Node, int, bool>? readsOnly = null, Func<Node, int, bool>? removable = null, Func<int, int>? reach = null, Func<Node, int, bool>? lowHalfOnly = null,
        ISet<int>? lenient = null)
    {
        Trace?.Invoke($"function 0x{fn.Address:X}");
        // Win64 keeps a return address at entry SP; ARM64 keeps it in LR, so its first
        // stack argument starts at SP itself. Neither the return address nor its bytes are locals.
        int callerArea = fn.Regs.CallerArea;
        bool Owned(int offset) => offset < 0 || (offset >= callerArea && !BelowOnly);
        // An address kept in a value (stored, merged) can be used from anywhere, but only to get at the object it
        // points to: as far as that object is known to extend (reach), else everything above it.
        int Reach(int at) => reach?.Invoke(at) is int known and > 0 ? at + known : int.MaxValue;
        // A handler is entered from anywhere in its region: it sees what the region's blocks wrote, each write.
        var handlerOf = new Dictionary<Block, int>();
        foreach (var (gate, region) in fn.TryGates()) handlerOf[gate.Succs[0]] = region;
        if (!fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? sp0)) return 0;
        bool IsStackAddress(Node n, out int offset)
        {
            offset = 0;
            if (ReferenceEquals(n, sp0)) return true;
            if (n.Op != Op.Add || !ReferenceEquals(n.In[0], sp0) || !n.In[1].IsConst) return false;
            long value = IrBuilder.SImm(n.In[1]);
            if (value is <= -0x4000000 or >= 0x4000000) return false;
            offset = (int)value;
            return true;
        }

        // Every use of a stack address of the function's own memory.
        var all = new List<Access>();
        var untaken = new List<Access>();
        var escaped = new List<(int Start, int End, Node By)>();
        var boundedEscape = BoundedStackEscapes.Analyze(fn);
        var boundedMemory = BoundedStackEscapes.AnalyzeMemory(fn);
        Dictionary<Node, List<(Node User, int Input)>>? uses = null;
        foreach (Block b in fn.Blocks)
            foreach (Node n in b.Nodes)
            {
                if (n.Dead) continue;
                for (int i = 0; i < n.In.Length; i++)
                {
                    if (!IsStackAddress(n.In[i], out int at) || !Owned(at)) continue;
                    if (n.Op == Op.Load && i == 0)
                    {
                        // What a call captures in its stack slots that it does not take (an outgoing slot used as
                        // a temporary in between, read at each call): no read of what the memory holds.
                        var read = new Access(n, i, at, at + n.Type.Bytes(), true, false);
                        if (!NoUntakenLoads && lenient is { Count: > 0 } && escapeExtent != null && OnlyUntaken(n, fn, escapeExtent, ref uses)) untaken.Add(read);
                        else all.Add(read);
                    }
                    else if (n.Op == Op.Store && i == 0) all.Add(new Access(n, i, at, at + n.In[1].Type.Bytes(), false, true));
                    // SP itself is an owned address on ARM64. A canonical offset only derives
                    // another address: all of that address's uses are checked independently.
                    else if (n.Op == Op.Add && i == 0 && IsStackAddress(n, out _)) { }
                    else if (n.Op is Op.Call)
                    {
                        int extent = escapeExtent?.Invoke(n, i) ?? -1;
                        if (extent == StackPromotion.NotTaken) continue; // what the slot held before: no argument of this call
                        bool reads = !(writesOnly?.Invoke(n, i) ?? false) || extent <= 0;
                        bool writes = !(readsOnly?.Invoke(n, i) ?? false) || extent <= 0;
                        all.Add(new Access(n, i, at, extent > 0 ? at + extent : int.MaxValue, reads, writes));
                    }
                    // The top half of an address, cut off where the address went into a stack slot kept as two
                    // 32-bit cells (an outgoing argument), that no call takes afterwards.
                    else if (!KeepTopHalves && TopHalfEndsNowhere(n, i, fn, escapeExtent, lowHalfOnly, ref uses)) { }
                    else if (fn.TryRegions.Count == 0 && n.Op == Op.Add &&
                        boundedMemory(n, i) is { } memory && (long)at + memory.Extent <= int.MaxValue)
                    {
                        // All consumers are the proven original load/store nodes.
                        // Preserve their timing and one common base; a variable
                        // index does not establish a whole-range strong store.
                        foreach (Node terminal in memory.Terminals)
                            all.Add(new Access(n, i, at, at + memory.Extent, true, terminal.Op == Op.Store)
                                { At = terminal, BoundedDerived = true });
                    }
                    else if (boundedEscape(n, i) is > 0 and var extent && (long)at + extent <= int.MaxValue)
                        escaped.Add((at, at + extent, n)); // every original consumer stays in the proved range
                    else escaped.Add((at, Reach(at), n)); // kept in a value, stored, combined: not followed
                }
            }
        foreach (Block b in fn.Blocks)
            foreach (Node phi in b.Phis)
            {
                if (phi.Dead) continue;
                bool any = false, every = true;
                foreach (Node input in phi.In)
                {
                    if (IsStackAddress(input, out int at) && Owned(at)) any = true;
                    else every = false;
                }
                if (!any) continue;
                // A merged address that is only handed to calls: each way in is an access those calls make.
                if (every && MergedArgument(phi, fn, escapeExtent, ref uses) is { } handed)
                {
                    for (int way = 0; way < phi.In.Length; way++)
                    {
                        IsStackAddress(phi.In[way], out int at);
                        foreach (var (call, input, extent) in handed)
                            all.Add(new Access(phi, way, at, at + extent, !(writesOnly?.Invoke(call, input) ?? false), !(readsOnly?.Invoke(call, input) ?? false)) { At = call });
                    }
                    continue;
                }
                if (every && MergedMemory(phi, fn, ref uses) is { } memory)
                {
                    for (int way = 0; way < phi.In.Length; way++)
                    {
                        IsStackAddress(phi.In[way], out int at);
                        foreach (var (user, extent, reads, writes) in memory)
                            all.Add(new Access(phi, way, at, at + extent, reads, writes) { At = user });
                    }
                    continue;
                }
                for (int input = 0; input < phi.In.Length; input++)
                    if (IsStackAddress(phi.In[input], out int at) && Owned(at))
                    {
                        // Keep the selected object escaped, but do not freeze unrelated
                        // slots beyond an exhaustively proved fixed/bounded footprint.
                        int? extent = boundedEscape(phi, input);
                        int end = extent is > 0 && (long)at + extent.Value <= int.MaxValue
                            ? at + extent.Value : Reach(at);
                        escaped.Add((at, end, phi));
                    }
            }

        // How far a call given a stack address may reach when its extent is not known: the function's locals end
        // at the return address; above it, as far as anything here touches that memory.
        int above = callerArea;
        foreach (Access a in all)
            if (a.Start >= callerArea) above = Math.Max(above, a.End != int.MaxValue ? a.End : a.Start + 8);
        int Top(int at) => at < 0 ? 0 : above;

        // Moved lifetimes go below everything the function uses (earlier rounds' moves included).
        int lowest = 0;
        foreach (Access a in all) lowest = Math.Min(lowest, a.Start);
        foreach (var e in escaped) lowest = Math.Min(lowest, e.Start);
        int moved = 0, nextBase = Math.Min(-0x40000, (lowest & ~0xFF) - 0x100);
        var done = new HashSet<int>();
        // An address can only observe another access during an execution in
        // which both events occur. Keep the global escape barrier everywhere
        // except wholly separate original CFG branches, with no EH edges.
        // In particular, one-way reachability, a loop, a common initialization,
        // or an unknown event block still keeps the original barrier.
        var reachable = new Dictionary<Block, HashSet<Block>>();
        HashSet<Block> ReachableFrom(Block from)
        {
            if (reachable.TryGetValue(from, out var found)) return found;
            var seen = new HashSet<Block>();
            var work = new Stack<Block>(); work.Push(from);
            while (work.TryPop(out Block? block))
            {
                if (!seen.Add(block)) continue;
                foreach (Block next in block.Succs) work.Push(next);
            }
            reachable[from] = seen;
            return seen;
        }
        bool SeparateEscape(Node escape, List<Access> accesses)
        {
            if (fn.TryRegions.Count != 0 || escape.Block is not { Scope: -1 } from || accesses.Count == 0) return false;
            HashSet<Block> afterEscape = ReachableFrom(from);
            foreach (Access access in accesses)
            {
                if (access.Where.Block is not { Scope: -1 } at || afterEscape.Contains(at) ||
                    ReachableFrom(at).Contains(from)) return false;
            }
            return true;
        }
        var unobservedParks = new Dictionary<Node, bool>();
        bool UnobservedAddressPark(Node store)
        {
            if (unobservedParks.TryGetValue(store, out bool known)) return known;
            unobservedParks[store] = false;
            if (fn.TryRegions.Count != 0 || store.Block is not { Scope: -1 } ||
                store.Op != Op.Store || store.In.Length != 2 || store.In[1].Type != VT.I64 ||
                !IsStackAddress(store.In[0], out int parked) || parked >= 0 || (long)parked + 8 > 0 ||
                !IsStackAddress(store.In[1], out _)) return false;
            // The saved address cannot reach a consumer if every read is on a
            // separate path or observes only bytes explicitly overwritten first.
            // Retain the store, every memory event and all reaching definitions.
            // Unknown/derived aliases stay barriers unless their entire original
            // CFG branch is mutually unreachable with this store as well.
            var eventAtStore = new List<Access> { new(store, 0, parked, parked + 8, false, true) };
            bool ReplacedBeforeObservedRead(Access read)
            {
                // Only the original direct load is narrowed here. Its complete
                // value-use closure must consume no more than the low word.
                // Unknown consumers retain the full original read width.
                if (read.At != null || read.User.Op != Op.Load || read.Input != 0 ||
                    read.User.Block is not { Scope: -1 } readBlock) return false;
                int observedEnd = Math.Min(read.End, Top(read.Start));
                uses ??= UsesOf(fn);
                if (read.User.Type == VT.I64 && uses.TryGetValue(read.User, out var consumers) && consumers.Count != 0 &&
                    consumers.All(use => use.User.Op == Op.Call &&
                        (escapeExtent?.Invoke(use.User, use.Input) == StackPromotion.NotTaken ||
                         lowHalfOnly?.Invoke(use.User, use.Input) == true)))
                    observedEnd = Math.Min(observedEnd, read.Start + 4);
                int live = 0;
                for (int bit = 0; bit < 8; bit++)
                    if (parked + bit >= read.Start && parked + bit < observedEnd) live |= 1 << bit;
                if (live == 0) return true;
                int readAt = readBlock.Nodes.IndexOf(read.User);
                if (readAt < 0) return false;
                int first = 0;
                if (ReferenceEquals(store.Block, readBlock))
                {
                    int parkedAt = readBlock.Nodes.IndexOf(store);
                    if (parkedAt < 0) return false;
                    first = parkedAt + 1;
                }
                if (first > readAt) return false;
                // Every path into this basic block executes these original
                // explicit stores before the load. Only their exact bytes kill
                // the saved address; calls/weak indexed writes never do.
                for (int at = first; at < readAt; at++)
                {
                    Node overwrite = readBlock.Nodes[at];
                    if (overwrite.Dead || overwrite.Op != Op.Store || overwrite.In.Length != 2 ||
                        !IsStackAddress(overwrite.In[0], out int start)) continue;
                    int width = overwrite.In[1].Type.Bytes();
                    if (width is <= 0 or > 16) continue;
                    for (int bit = 0; bit < 8; bit++)
                        if (parked + bit >= start && (long)parked + bit < (long)start + width) live &= ~(1 << bit);
                }
                return live == 0;
            }
            foreach (Access read in all.Concat(untaken))
                if (read.Uses && read.Start < parked + 8 && parked < Math.Min(read.End, Top(read.Start)) &&
                    !SeparateEscape(read.Where, eventAtStore) && !ReplacedBeforeObservedRead(read)) return false;
            foreach (var other in escaped)
                if (!ReferenceEquals(other.By, store) && other.Start < parked + 8 && parked < other.End &&
                    !SeparateEscape(other.By, eventAtStore)) return false;
            unobservedParks[store] = true;
            return true;
        }
        foreach (int offset in offsets.OrderBy(o => o))
        {
            if (!Owned(offset) || done.Contains(offset)) continue;
            List<Access> pool = untaken.Count == 0 || lenient!.Contains(offset) ? all : [.. all, .. untaken];
            // The object: everything that overlaps the offset, transitively.
            int start = offset, end = offset + 1;
            bool grew = true;
            while (grew)
            {
                grew = false;
                foreach (Access a in pool)
                {
                    int aEnd = Math.Min(a.End, Top(a.Start));
                    if (a.Start < end && start < aEnd && (a.Start < start || aEnd > end))
                    {
                        start = Math.Min(start, a.Start);
                        end = Math.Max(end, aEnd);
                        grew = true;
                    }
                }
            }
            for (int o = start; o < end; o++) done.Add(o);
            var accesses = pool.Where(a => a.Start < end && start < Math.Min(a.End, Top(a.Start))).ToList();
            bool BlocksSplit((int Start, int End, Node By) escape) =>
                escape.Start < end && start < escape.End && !SeparateEscape(escape.By, accesses) &&
                !UnobservedAddressPark(escape.By);
            if (escaped.Any(BlocksSplit))
            {
                Trace?.Invoke($"object [{start}, {end}) at {offset}: its address is kept in a value ({Function.Describe(escaped.First(BlocksSplit).By)})");
                if (Trace != null && Detail)
                    foreach (Access a in all.Where(a => a.End == int.MaxValue && a.Start < end && start < Top(a.Start)).Take(12))
                    {
                        string text = Function.Describe(a.User);
                        Trace($"    reach unknown from {a.Start}: {(text.Length > 150 ? text[..150] : text)}");
                    }
                continue;
            }
            if (accesses.Count < 2 || accesses.Count > 400)
            {
                Trace?.Invoke($"object [{start}, {end}) at {offset}: {accesses.Count} accesses");
                continue;
            }
            // Calls see the whole object from their address on.
            foreach (Access a in accesses) a.End = Math.Min(a.End, end);
            if (accesses.Any(a => a.Start < start || a.End > end)) continue;

            // Pieces: between every access boundary.
            var bounds = new SortedSet<int>();
            foreach (Access a in accesses)
            {
                bounds.Add(a.Start);
                bounds.Add(a.End);
            }
            int[] edges = bounds.ToArray();
            int pieces = edges.Length - 1;
            // Keep every real interval while bounding total state by the former
            // dense maximum: 64 pieces times 400 accesses. Sparse states below
            // contain only nonempty sets; absence means exactly the old empty set.
            const int intervalAccessBudget = 64 * 400;
            if ((long)pieces * accesses.Count > intervalAccessBudget)
            {
                Trace?.Invoke($"object [{start}, {end}) at {offset}: {pieces} intervals exceed the access-state budget");
                continue;
            }
            int PieceOf(int at) => Array.BinarySearch(edges, at);
            for (int i = 0; i < accesses.Count; i++) accesses[i].Id = i;
            int entryBase = accesses.Count; // one "whatever was there" definition per piece

            var parent = new int[accesses.Count + pieces];
            for (int i = 0; i < parent.Length; i++) parent[i] = i;
            int Find(int x)
            {
                while (parent[x] != x) x = parent[x] = parent[parent[x]];
                return x;
            }
            void Union(int a, int b) => parent[Find(a)] = Find(b);
            // One way into a merged address is one address, whichever call takes it: its accesses stay together.
            var ways = new Dictionary<(Node, int), int>();
            foreach (Access a in accesses)
            {
                if (a.At == null) continue;
                if (ways.TryGetValue((a.User, a.Input), out int first)) Union(a.Id, first);
                else ways[(a.User, a.Input)] = a.Id;
            }

            // Reaching definitions per piece, block by block.
            foreach (Access a in accesses)
            {
                a.Path = null;
                if (a.At == null || a.BoundedDerived) continue;
                Block join = a.User.Block!;
                if (!ReferenceEquals(a.At.Block, join) || a.Input >= join.Preds.Count || join.Preds[a.Input].Succs.Count != 1) continue;
                int callAt = join.Nodes.IndexOf(a.At);
                bool writtenBefore = false;
                foreach (Access other in accesses)
                    if (other.Defines && !ReferenceEquals(other.Where, a.At) && ReferenceEquals(other.Where.Block, join) && join.Nodes.IndexOf(other.Where) < callAt)
                    {
                        writtenBefore = true;
                        break;
                    }
                if (!writtenBefore) a.Path = join.Preds[a.Input];
            }
            var byBlock = accesses.GroupBy(a => a.Path ?? a.Where.Block!)
                .ToDictionary(g => g.Key, g => g.OrderBy(a => a.Path != null ? int.MaxValue : a.Where.Block!.Nodes.IndexOf(a.Where)).ToList());
            var cfg = new Cfg(fn);
            var outSets = new Dictionary<Block, HashSet<int>[]>();
            var entrySets = new Dictionary<Block, HashSet<int>[]>();
            HashSet<int>[] In(Block b)
            {
                var sets = new Dictionary<int, HashSet<int>>();
                if (ReferenceEquals(b, fn.Entry))
                    for (int p = 0; p < pieces; p++) Cell(sets, p).Add(entryBase + p);
                foreach (Block pred in b.Preds)
                    if (outSets.TryGetValue(pred, out Dictionary<int, HashSet<int>>? o)) Merge(sets, o);
                if (handlerOf.TryGetValue(b, out int region))
                    foreach (Block inside in fn.Blocks)
                    {
                        if (!fn.IsProtectedBy(inside, region)) continue;
                        // A write-only call establishes its whole output only on normal return.
                        // An exception can expose incoming bytes beside any prefix it wrote. Keep
                        // the block's entering definitions as well as all its writes: a handler
                        // that observes either version must still tie those lifetimes together.
                        if (entrySets.TryGetValue(inside, out HashSet<int>[]? entering))
                            for (int p = 0; p < pieces; p++) sets[p].UnionWith(entering[p]);
                        if (outSets.TryGetValue(inside, out HashSet<int>[]? o))
                            for (int p = 0; p < pieces; p++) sets[p].UnionWith(o[p]);
                        if (!byBlock.TryGetValue(inside, out List<Access>? written)) continue;
                        foreach (Access a in written)
                            if (a.Defines)
                                for (int p = PieceOf(a.Start); p < PieceOf(a.End); p++) Cell(sets, p).Add(a.Id);
                    }
                return sets;
            }
            void Step(Access a, Dictionary<int, HashSet<int>> sets, bool record)
            {
                int first = PieceOf(a.Start), last = PieceOf(a.End);
                if (record && a.Uses)
                    for (int p = first; p < last; p++)
                        if (sets.TryGetValue(p, out HashSet<int>? definitions))
                            foreach (int d in definitions) Union(a.Id, d);
                if (a.Defines)
                    for (int p = first; p < last; p++)
                    {
                        if (a.BoundedDerived || a.At != null && a.Path == null) Cell(sets, p).Add(a.Id); // on one way in only: what was there may still be
                        else sets[p] = [a.Id];
                    }
            }
            bool changed = true;
            for (int round = 0; changed && round < 32; round++)
            {
                changed = false;
                foreach (Block b in cfg.ReversePostOrder)
                {
                    HashSet<int>[] sets = In(b);
                    if (!entrySets.TryGetValue(b, out HashSet<int>[]? before) ||
                        !Enumerable.Range(0, pieces).All(p => before[p].SetEquals(sets[p])))
                    {
                        entrySets[b] = sets.Select(set => new HashSet<int>(set)).ToArray();
                        changed = true;
                    }
                    if (byBlock.TryGetValue(b, out List<Access>? list))
                        foreach (Access a in list) Step(a, sets, record: false);
                    if (!outSets.TryGetValue(b, out Dictionary<int, HashSet<int>>? old) || !Same(old, sets))
                    {
                        outSets[b] = sets;
                        changed = true;
                    }
                }
            }
            if (changed)
            {
                Trace?.Invoke($"object [{start}, {end}) at {offset}: lifetimes did not settle");
                continue; // did not settle: leave the object as it is
            }
            foreach (Block b in cfg.ReversePostOrder)
            {
                if (!byBlock.TryGetValue(b, out List<Access>? list)) continue;
                Dictionary<int, HashSet<int>> sets = In(b);
                foreach (Access a in list) Step(a, sets, record: true);
            }

            // Groups; the largest stays where it is (or the ones that read what the caller left there).
            // A lifetime made of writes alone is never read: its stores and fills do nothing.
            foreach (var unread in accesses.GroupBy(a => Find(a.Id)).ToList())
            {
                if (unread.Any(a => a.Uses) || !unread.All(a => a.At == null && (a.User.Op == Op.Store || (removable?.Invoke(a.User, a.Input) ?? false)))) continue;
                foreach (Access a in unread)
                {
                    a.User.Dead = true;
                    a.User.Block!.Nodes.Remove(a.User);
                    accesses.Remove(a);
                }
                Trace?.Invoke($"object [{start}, {end}) at {offset}: writes that nothing reads removed");
                moved++;
            }
            // A removed copy also stops reading its source, here or in another object.
            accesses.RemoveAll(a => a.User.Dead || a.At is { Dead: true });
            all.RemoveAll(a => a.User.Dead || a.At is { Dead: true });
            var groups = accesses.GroupBy(a => Find(a.Id)).OrderByDescending(g => g.Count()).ToList();
            if (Trace != null && Detail)
                foreach (Access a in accesses.OrderBy(a => a.Where.Block!.Id).ThenBy(a => a.Where.Block!.Nodes.IndexOf(a.Where)))
                {
                    string text = Function.Describe(a.User);
                    Trace($"    {a.Where.Block} [{a.Start}, {a.End}) {(a.Uses ? "reads" : "")}{(a.Defines ? " writes" : "")} group {Find(a.Id)}: {(text.Length > 90 ? text[..90] : text)}");
                }
            Trace?.Invoke($"object [{start}, {end}) at {offset}: {accesses.Count} accesses, {pieces} pieces, {groups.Count} lifetimes");
            if (groups.Count < 2) continue;
            // What the caller left above the return address is read where it is; the other lifetimes move.
            var entered = new HashSet<int>();
            for (int p = 0; p < pieces; p++)
                if (edges[p] >= callerArea)
                    entered.Add(Find(entryBase + p));
            List<IGrouping<int, Access>> moving = groups.Any(g => entered.Contains(g.Key))
                ? groups.Where(g => !entered.Contains(g.Key)).ToList()
                : groups.Skip(1).ToList();
            int size = end - start;
            foreach (var group in moving)
            {
                int newStart = nextBase;
                nextBase -= Math.Max(0x100, (size + 0xFF) & ~0xFF);
                // (Several calls may take one merged address: its way in is given the new address once.)
                var redirected = new HashSet<(Node, int)>();
                foreach (Access a in group)
                {
                    if (!redirected.Add((a.User, a.Input))) continue;
                    // The new address stands before what uses it: for a way into a merged address, at the end
                    // of the block that way comes from.
                    Block block = a.At != null && !a.BoundedDerived ? a.User.Block!.Preds[a.Input] : a.User.Block!;
                    Node constant = fn.NewNode(Op.Const, VT.I64, block);
                    constant.Imm = newStart + (a.Start - start);
                    Node address = fn.NewNode(Op.Add, VT.I64, block, sp0, constant);
                    int at = a.At != null && !a.BoundedDerived ? Math.Max(0, block.Nodes.Count - 1) : block.Nodes.IndexOf(a.User);
                    block.Nodes.Insert(at, constant);
                    block.Nodes.Insert(at + 1, address);
                    a.User.In[a.Input] = address;
                }
                moved++;
            }
        }
        return moved;
    }




}
