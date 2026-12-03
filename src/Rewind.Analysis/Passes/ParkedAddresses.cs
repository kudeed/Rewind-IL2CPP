using Rewind.Analysis.Ir;
using Rewind.Analysis.X64;

namespace Rewind.Analysis.Passes;

/// <summary>
/// Resolves stack addresses the compiler parks in stack slots.
///
/// A register holding the address of a local ("this" for calls on a struct, a captured variable for a finally
/// block) is saved to a stack slot when registers run out or a try statement begins, and read back later. Left
/// as it is, the address has been "stored somewhere" - which every later analysis must take to mean that the
/// local can be reached from anywhere. When every write that can reach a read of the slot parks the same
/// address, the read is that address; with all its reads resolved, the slot plays no part in the program.
/// </summary>
public static class ParkedAddresses
{
    private static readonly bool Tracing = Environment.GetEnvironmentVariable("REWIND_PARK_TRACE") != null;
    private static readonly bool NoPartialParks = Environment.GetEnvironmentVariable("REWIND_NO_PARTIAL_PARKS") != null;

    private static void Trace(string text)
    {
        if (Tracing) Console.WriteLine("  [park] " + text);
    }

    private enum Kind { Park, Other, Partial }
    private readonly record struct Target(int Offset, Node? EntryReference = null);

    /// <summary>
    /// Writes every "stack pointer + constant + constant" as one "stack pointer + constant". The builder folds
    /// these as it goes, but replacing a value by a stack address (a parked address read back, a promoted slot
    /// that held one) leaves the two-step form behind, and the stack analyses know only the one-step form.
    /// </summary>
    public static bool Canonicalize(Function fn)
    {
        if (!fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? sp0)) return false;
        bool any = false;
        // Inline epilogues can return the same fixed SP through distinct SSA
        // expressions. Prove every incoming displacement before exposing it to
        // parking and frame analyses; never choose one arm or infer a cycle.
        var replace = new Dictionary<Node, Node>();
        foreach (Block block in fn.Blocks)
            foreach (Node phi in block.Phis)
            {
                if (phi.Dead || FixedStackOffset(phi, sp0, []) is not int offset) continue;
                Node constant = fn.NewNode(Op.Const, VT.I64, null); constant.Imm = offset;
                Node address = fn.NewNode(Op.Add, VT.I64, block, sp0, constant);
                block.Nodes.Insert(0, address);
                replace.Add(phi, address);
                phi.Dead = true;
            }
        if (replace.Count != 0)
        {
            foreach (Block block in fn.Blocks)
            {
                block.Phis.RemoveAll(n => n.Dead);
                foreach (Node node in block.Phis.Concat(block.Nodes))
                    for (int i = 0; i < node.In.Length; i++)
                        if (replace.TryGetValue(node.In[i], out Node? address)) node.In[i] = address;
            }
            any = true;
        }
        for (int round = 0; round < 6; round++)
        {
            bool changed = false;
            foreach (Block b in fn.Blocks)
                foreach (Node n in b.Nodes)
                {
                    if (n.Dead || n.Op is not (Op.Add or Op.Sub) || n.Type != VT.I64 || !n.In[1].IsConst) continue;
                    if (n.In[0] is not { Op: Op.Add, Dead: false } inner || !ReferenceEquals(inner.In[0], sp0) || !inner.In[1].IsConst) continue;
                    Node sum = fn.NewNode(Op.Const, VT.I64, null);
                    sum.Imm = IrBuilder.SImm(inner.In[1]) + (n.Op == Op.Add ? IrBuilder.SImm(n.In[1]) : -IrBuilder.SImm(n.In[1]));
                    n.Op = Op.Add;
                    n.In = [sp0, sum];
                    changed = true;
                }
            if (!changed) break;
            any = true;
        }
        return any;
    }

    private static int? FixedStackOffset(Node node, Node sp, HashSet<Node> visiting)
    {
        if (node.Type != VT.I64 || visiting.Count >= 32) return null;
        if (ReferenceEquals(node, sp)) return 0;
        if (!visiting.Add(node)) return null;
        try
        {
            if (node.Op is Op.Add or Op.Sub && node.In.Length == 2 && node.In[1].IsConst &&
                FixedStackOffset(node.In[0], sp, visiting) is int basis)
            {
                long delta = IrBuilder.SImm(node.In[1]);
                if (delta is <= -0x4000000 or >= 0x4000000) return null;
                long result = basis + (node.Op == Op.Add ? delta : -delta);
                return result is > -0x4000000 and < 0x4000000 ? (int)result : null;
            }
            if (node.Op != Op.Phi || node.In.Length == 0) return null;
            int? common = null;
            foreach (Node input in node.In)
            {
                int? offset = FixedStackOffset(input, sp, visiting);
                if (offset == null || common != null && common != offset) return null;
                common = offset;
            }
            return common;
        }
        finally { visiting.Remove(node); }
    }

    /// <param name="escapeExtent">For a stack address passed as input <c>index</c> of a call: how many bytes the callee may touch, or -1.</param>
    /// <param name="exceptionEdge">Only before normalization: whether this original call may enter a region's handler. Null uses the conservative whole-region model.</param>
    /// <param name="doesNotRetain">Independent complete-body proof that a consumed call input neither escapes nor is returned.</param>
    /// <param name="entryReferences">Exact own-ABI entry parameters whose reference identity must survive private parking. Only used with the early complete exception/alias proof.</param>
    /// <param name="privateStore">Independent, unchanged-IR proof that this precise pointer store and all its aliases stay disjoint from the eight-byte parking cell.</param>
    public static bool Run(Function fn, Func<Node, int, int>? escapeExtent = null, Func<Node, int, bool>? exceptionEdge = null,
        Func<Node, int, bool>? doesNotRetain = null, IReadOnlySet<Node>? entryReferences = null,
        Func<Node, int, bool>? privateStore = null)
    {
        if (!fn.Params.TryGetValue(fn.Regs.StackPointer, out Node? sp0)) return false;

        int? Stack(Node n)
        {
            long k = 0;
            for (int depth = 0; depth < 8; depth++)
            {
                if (ReferenceEquals(n, sp0)) return k is > -0x4000000 and < 0x4000000 ? (int)k : null;
                if (n.Op == Op.Add && n.In[1].IsConst) k += IrBuilder.SImm(n.In[1]);
                else if (n.Op == Op.Sub && n.In[1].IsConst) k -= IrBuilder.SImm(n.In[1]);
                else return null;
                n = n.In[0];
            }
            return null;
        }

        Target? Parked(Node value, int slot)
        {
            if (Stack(value) is int offset) return new Target(offset);
            // A caller-owned byref cannot alias a private cell below the entry stack pointer. Do not
            // apply this fact to incoming stack arguments, arbitrary native pointers, or a late load.
            if (exceptionEdge != null && slot <= -8 && value is { Op: Op.Param, Type: VT.I64, Dead: false } &&
                entryReferences?.Contains(value) == true && fn.Params.Values.Any(p => ReferenceEquals(p, value)))
                return new Target(0, value);
            return null;
        }

        var slots = new HashSet<int>();
        foreach (Block b in fn.Blocks)
            foreach (Node n in b.Nodes)
                if (!n.Dead && n.Op == Op.Store && n.In[1].Type == VT.I64 && Stack(n.In[0]) is int at && Parked(n.In[1], at) != null)
                    slots.Add(at);
        if (slots.Count == 0) return false;

        var handlerOf = new Dictionary<Block, int>();
        foreach (var (gate, region) in fn.TryGates()) handlerOf[gate.Succs[0]] = region;
        var cfg = new Cfg(fn);
        Dictionary<Node, int[]>? exceptional = null;
        if (exceptionEdge != null)
        {
            exceptional = [];
            foreach (Block block in fn.Blocks)
                foreach (Node call in block.Nodes)
                    if (!call.Dead && call.Op is Op.Call or Op.TailCall)
                        exceptional[call] = handlerOf.Values.Distinct().Where(region => exceptionEdge(call, region)).ToArray();
        }
        bool changed = false;
        foreach (int slot in slots.OrderBy(s => s))
        {
            bool resolved = Resolve(fn, sp0, slot, Stack, value => Parked(value, slot), escapeExtent, handlerOf, cfg, exceptional, doesNotRetain, privateStore);
            changed |= resolved;
            // A carrier proof belongs to the unchanged IR. Rebuild that proof before another
            // parking cell can consume it; even a successful substitution changes the snapshot.
            if (resolved && privateStore != null) break;
        }
        if (changed)
            foreach (Block b in fn.Blocks) b.Nodes.RemoveAll(n => n.Dead);
        return changed;
    }

    /// <summary>
    /// The new exceptional-edge proof does not recover aliases. An address at or below the private
    /// parking cell may not be exported, merged, or transformed into an untracked address. Direct
    /// accesses and call inputs are accounted for by Resolve's exact-width events and extent proof.
    /// </summary>
    private static bool EscapedExceptionSlot(Function fn, int slot, Func<Node, int?> stack,
        Func<Node, int, bool>? privateStore)
    {
        foreach (Block block in fn.Blocks)
        {
            foreach (Node phi in block.Phis)
                if (!phi.Dead && phi.In.Any(input => stack(input) is int at && at < (long)slot + 8)) return true;
            foreach (Node node in block.Nodes)
            {
                if (node.Dead) continue;
                for (int i = 0; i < node.In.Length; i++)
                {
                    if (stack(node.In[i]) is not int at || at >= (long)slot + 8) continue;
                    if (node.Op is Op.Load or Op.Store && i == 0 || node.Op is Op.Call or Op.TailCall) continue;
                    if (node.Op is Op.Add or Op.Sub && i == 0 && node.In.Length == 2 && node.In[1].IsConst && stack(node) != null) continue;
                    if (node.Op is Op.CmpEq or Op.CmpNe or Op.CmpLtS or Op.CmpLtU or Op.CmpLeS or Op.CmpLeU) continue;
                    if (node.Op == Op.Store && i == 1 && privateStore?.Invoke(node, slot) == true) continue;
                    return true;
                }
            }
        }
        return false;
    }

    private static bool Resolve(Function fn, Node sp0, int slot, Func<Node, int?> stack, Func<Node, Target?> parkedValue, Func<Node, int, int>? escapeExtent,
        Dictionary<Block, int> handlerOf, Cfg cfg, Dictionary<Node, int[]>? exceptional, Func<Node, int, bool>? doesNotRetain,
        Func<Node, int, bool>? privateStore)
    {
        int end = slot + 8;
        bool Overlaps(int start, int size) => start < end && slot < start + size;

        // Non-call aliases still need the original global privacy proof. A call may use the old
        // value here, but only a separate non-retention proof lets a later complete park end that
        // lifetime. A bounded access alone says nothing about a retained pointer.
        if (exceptional != null && EscapedExceptionSlot(fn, slot, stack, privateStore)) return false;

        // Writes and reads of the slot, in block order.
        var events = new Dictionary<Block, List<(Node Node, bool IsDef, Kind Kind, Target Target)>>();
        bool reachable = false; // some call may touch the slot through an address it is given
        foreach (Block b in fn.Blocks)
        {
            List<(Node, bool, Kind, Target)>? list = null;
            foreach (Node n in b.Nodes)
            {
                if (n.Dead) continue;
                if (n.Op == Op.Store && stack(n.In[0]) is int at && Overlaps(at, n.In[1].Type.Bytes()))
                {
                    Target? target = at == slot && n.In[1].Type == VT.I64 ? parkedValue(n.In[1]) : null;
                    (list ??= []).Add((n, true, target != null ? Kind.Park : Kind.Other, target ?? default));
                }
                else if (n.Op == Op.Load && stack(n.In[0]) is int from && Overlaps(from, n.Type.Bytes()))
                    (list ??= []).Add((n, false, Kind.Other, default));
                else if (n.Op is Op.Call or Op.TailCall)
                {
                    // A call handed a stack address may read and write the object there: as much of it as is known,
                    // else anything at and after the address.
                    bool touches = false;
                    for (int i = 0; i < n.In.Length; i++)
                    {
                        if (stack(n.In[i]) is not int arg || arg >= end) continue;
                        int extent = escapeExtent?.Invoke(n, i) ?? -1;
                        if (extent == StackPromotion.NotTaken || extent == 0 || extent > 0 && slot >= (long)arg + extent) continue;
                        if (exceptional != null && doesNotRetain?.Invoke(n, i) != true) return false;
                        touches = true;
                    }
                    if (touches)
                    {
                        (list ??= []).Add((n, true, Kind.Other, default));
                        reachable = true;
                    }
                }
            }
            if (list != null) events[b] = list;
        }

        // Which writes can be the last one before each point (each write replaces the slot's content).
        var defsOut = new Dictionary<Block, HashSet<Node?>>();
        var throwOut = new Dictionary<(Block Block, int Region), HashSet<Node?>>();
        HashSet<Node?> In(Block b)
        {
            if (ReferenceEquals(b, fn.Entry)) return [null]; // null: whatever the slot held on entry
            var set = new HashSet<Node?>();
            bool handler = handlerOf.TryGetValue(b, out int region);
            foreach (Block p in b.Preds)
            {
                bool synthetic = exceptional != null && handler && p.Terminator is { Op: Op.Branch, In.Length: 1 } gate &&
                    Function.IsTryEntry(gate.In[0]) && (int)gate.In[0].Aux! == region &&
                    p.Succs.Count == 2 && ReferenceEquals(p.Succs[0], b);
                if (!synthetic && defsOut.TryGetValue(p, out HashSet<Node?>? o)) set.UnionWith(o);
            }
            if (handler && exceptional != null)
            {
                foreach (var (edge, reaching) in throwOut)
                    if (edge.Region == region) set.UnionWith(reaching);
                return set;
            }
            // Without original call-site proof every write in the region remains a possible exception input.
            if (handler)
                foreach (Block inside in fn.Blocks)
                {
                    if (!fn.IsProtectedBy(inside, region)) continue;
                    if (defsOut.TryGetValue(inside, out HashSet<Node?>? o)) set.UnionWith(o);
                    if (events.TryGetValue(inside, out var written))
                        foreach (var e in written)
                            if (e.IsDef) set.Add(e.Node);
                }
            return set;
        }
        bool moving = true;
        for (int round = 0; moving && round < 64; round++)
        {
            moving = false;
            foreach (Block b in cfg.ReversePostOrder)
            {
                HashSet<Node?> outSet;
                if (exceptional != null)
                {
                    outSet = In(b);
                    var atCalls = new Dictionary<int, HashSet<Node?>>();
                    HashSet<Node> writes = events.TryGetValue(b, out var ordered) ? ordered.Where(e => e.IsDef).Select(e => e.Node).ToHashSet() : [];
                    foreach (Node node in b.Nodes)
                    {
                        if (node.Dead) continue;
                        bool written = writes.Contains(node);
                        if (exceptional.TryGetValue(node, out int[]? entered))
                            foreach (int region in entered)
                            {
                                if (!atCalls.TryGetValue(region, out var reaching)) atCalls[region] = reaching = [];
                                // A callee can throw before or after writing any part of the old
                                // value. Neither exit proves a complete new definition of the cell.
                                reaching.UnionWith(outSet);
                                if (written) reaching.Add(node);
                            }
                        if (written) outSet = [node];
                    }
                    foreach (var (region, reaching) in atCalls)
                        if (!throwOut.TryGetValue((b, region), out var oldCalls) || !oldCalls.SetEquals(reaching))
                        {
                            throwOut[(b, region)] = reaching;
                            moving = true;
                        }
                }
                else if (events.TryGetValue(b, out var list) && list.LastOrDefault(e => e.IsDef) is { Node: not null } last) outSet = [last.Node];
                else outSet = In(b);
                if (!defsOut.TryGetValue(b, out HashSet<Node?>? old) || !old.SetEquals(outSet))
                {
                    defsOut[b] = outSet;
                    moving = true;
                }
            }
        }
        if (moving) return false;

        var parked = new Dictionary<Node, Target>();
        foreach (var list in events.Values)
            foreach (var e in list)
                if (e.IsDef && e.Kind == Kind.Park)
                    parked[e.Node] = e.Target;
        if (parked.Count == 0) return false;

        var resolved = new Dictionary<Node, Target>();
        // The complete early privacy proof permits ending an old object's lifetime. A call that
        // touched these bytes before a park is not an observer of the later parked address when
        // that call has independently been proved not to retain the pointer. Keep the actual
        // reaching parks at every possible observer instead of treating any old call as a reason
        // to retain every store in the function.
        var observedParks = new HashSet<Node>();
        void Observe(IEnumerable<Node?> reaching)
        {
            foreach (Node? definition in reaching)
                if (definition != null && parked.ContainsKey(definition)) observedParks.Add(definition);
        }
        bool ReplacesWholeCell(Node write) => write.Op == Op.Store && write.In.Length == 2 &&
            stack(write.In[0]) is int at && at <= slot && (long)at + write.In[1].Type.Bytes() >= end;
        bool ambiguous = false;
        bool unprovedRead = false;
        foreach (var (b, list) in events)
        {
            HashSet<Node?> reaching = In(b);
            foreach (var e in list)
            {
                if (observers.Contains(e.Node))
                    foreach (Node? definition in reaching)
                        if (definition != null && parked.ContainsKey(definition)) observedParks.Add(definition);
                if (e.IsDef)
                {
                    // A call may read the incoming bytes before replacing them. A partial store
                    // also leaves bytes from the former park alive, even though this conservative
                    // cell-level reaching-def model names the partial write as the next definition.
                    if (exceptional != null && e.Kind == Kind.Other && !ReplacesWholeCell(e.Node))
                        Observe(reaching);
                    reaching = [e.Node];
                    continue;
                }
                if (exceptional != null && reaching.Count == 0)
                {
                    ambiguous = true; // No demonstrated native entry is not permission to erase its storage.
                    unprovedRead = true;
                    continue;
                }
                if (!reaching.Any(d => d != null && parked.ContainsKey(d))) continue;
                // A read that can see a parked address must read exactly that address, from every way in.
                Target? target = null;
                bool ok = e.Node.Type == VT.I64 && stack(e.Node.In[0]) == slot;
                foreach (Node? d in reaching)
                {
                    if (!ok) break;
                    if (d == null || !parked.TryGetValue(d, out Target t)) { ok = false; break; }
                    if (target != null && target != t) ok = false;
                    target = t;
                }
                if (!ok || target == null)
                {
                    // Ambiguous: this read stays a read (and the slot keeps its writes); the others are still known.
                    Trace($"slot {slot}: read at 0x{e.Node.Addr:X} sees {string.Join(", ", reaching.Select(d => d == null ? "entry" : d.Op + "@0x" + d.Addr.ToString("X")))}");
                    if (NoPartialParks) return false;
                    ambiguous = true;
                    if (exceptional != null) Observe(reaching);
                    continue;
                }
                resolved[e.Node] = target.Value;
            }
        }
        Node[] removable = exceptional != null
            ? parked.Keys.Where(store => !unprovedRead && !observedParks.Contains(store)).ToArray()
            : !reachable && !ambiguous ? parked.Keys.ToArray() : [];
        if (resolved.Count == 0 && removable.Length == 0) return false;

        // The reads become the address itself.
        var replace = new Dictionary<Node, Node>();
        foreach (var (load, target) in resolved)
        {
            Block? home = fn.Blocks.FirstOrDefault(b => b.Nodes.Contains(load));
            if (home == null) return false;
            if (target.EntryReference is { } entry) replace[load] = entry;
            else
            {
                Node offset = fn.NewNode(Op.Const, VT.I64, null);
                offset.Imm = target.Offset;
                Node address = fn.NewNode(Op.Add, VT.I64, home, sp0, offset);
                address.Addr = load.Addr;
                home.Nodes.Insert(home.Nodes.IndexOf(load), address);
                replace[load] = address;
            }
            load.Dead = true;
        }
        if (replace.Count != 0)
            foreach (Block b in fn.Blocks)
            {
                foreach (Node n in b.Phis)
                    for (int i = 0; i < n.In.Length; i++)
                        if (replace.TryGetValue(n.In[i], out Node? r)) n.In[i] = r;
                foreach (Node n in b.Nodes)
                    for (int i = 0; i < n.In.Length; i++)
                        if (replace.TryGetValue(n.In[i], out Node? r)) n.In[i] = r;
            }
        // Only the early whole-function alias/non-retention proof can separate an old call's
        // accesses from a later park. The late pass retains its original global reachability gate.
        foreach (Node store in removable) store.Dead = true;
        return replace.Count != 0 || removable.Length != 0;
    }




}
