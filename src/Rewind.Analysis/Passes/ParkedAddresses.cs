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
    public static bool Run(Function fn, Func<Node, int, int>? escapeExtent = null, Func<Node, int, bool>? writesOnly = null)
    {
        bool changed = Canonicalize(fn);
        // A resolved reload can itself be the value parked in another slot.
        // Slot discovery precedes resolution, so nested saves require another
        // pass. Every successful pass removes a load or a parking store;
        // no pass creates either, making this fixed point finite.
        while (RunOnce(fn, escapeExtent, writesOnly)) changed = true;
        return changed;
    }

    private static bool RunOnce(Function fn, Func<Node, int, int>? escapeExtent, Func<Node, int, bool>? writesOnly)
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

        var slots = new HashSet<int>();
        foreach (Block b in fn.Blocks)
            foreach (Node n in b.Nodes)
                if (!n.Dead && n.Op == Op.Store && n.In[1].Type == VT.I64 && Stack(n.In[0]) is int at && Stack(n.In[1]) is not null)
                    slots.Add(at);
        if (slots.Count == 0) return false;

        var handlerOf = new Dictionary<Block, int>();
        foreach (var (gate, region) in fn.TryGates()) handlerOf[gate.Succs[0]] = region;
        var cfg = new Cfg(fn);
        bool changed = false;
        foreach (int slot in slots.OrderBy(s => s)) changed |= Resolve(fn, sp0, slot, Stack, escapeExtent, writesOnly, handlerOf, cfg);
        if (changed)
            foreach (Block b in fn.Blocks) b.Nodes.RemoveAll(n => n.Dead);
        return changed;
    }

    private static bool Resolve(Function fn, Node sp0, int slot, Func<Node, int?> stack, Func<Node, int, int>? escapeExtent, Func<Node, int, bool>? writesOnly,
        Dictionary<Block, int> handlerOf, Cfg cfg)
    {
        int end = slot + 8;
        bool Overlaps(int start, int size) => start < end && slot < start + size;

        // Writes and reads of the slot, in block order.
        var events = new Dictionary<Block, List<(Node Node, bool IsDef, Kind Kind, int Target)>>();
        var observers = new HashSet<Node>();
        bool opaque = false; // Unknown callees may retain the slot address; keep all parks.
        foreach (Block b in fn.Blocks)
        {
            List<(Node, bool, Kind, int)>? list = null;
            foreach (Node n in b.Nodes)
            {
                if (n.Dead) continue;
                if (n.Op == Op.Store && stack(n.In[0]) is int at && Overlaps(at, n.In[1].Type.Bytes()))
                {
                    bool park = at == slot && n.In[1].Type == VT.I64 && stack(n.In[1]) is not null;
                    (list ??= []).Add((n, true, park ? Kind.Park : at <= slot && at + n.In[1].Type.Bytes() >= end ? Kind.Other : Kind.Partial, park ? stack(n.In[1])!.Value : 0));
                }
                else if (n.Op == Op.Load && stack(n.In[0]) is int from && Overlaps(from, n.Type.Bytes()))
                    (list ??= []).Add((n, false, Kind.Other, 0));
                else if (n.Op is Op.Call or Op.TailCall)
                {
                    bool touches = false, reads = false, overwrites = false;
                    for (int i = 0; i < n.In.Length; i++)
                    {
                        if (stack(n.In[i]) is not int arg || arg >= end) continue;
                        int extent = escapeExtent?.Invoke(n, i) ?? -1;
                        if (extent == StackPromotion.NotTaken) continue;
                        if (extent > 0 && (long)arg + extent <= slot) continue;
                        touches = true;
                        bool writeOnly = writesOnly?.Invoke(n, i) == true && extent > 0;
                        reads |= !writeOnly;
                        overwrites |= writeOnly && arg <= slot && (long)arg + extent >= end;
                        opaque |= extent <= 0;
                    }
                    if (touches)
                    {
                        // Inspect every aliasing argument before deciding a call
                        // cannot read the old pointer. An exact output covering
                        // the full slot starts a new lifetime after those reads.
                        (list ??= []).Add((n, true, overwrites ? Kind.Other : Kind.Partial, 0));
                        if (reads) observers.Add(n);
                    }
                }
            }
            if (list != null) events[b] = list;
        }

        // Which writes can be the last one before each point (each write replaces the slot's content).
        var defsOut = new Dictionary<Block, HashSet<Node?>>();
        HashSet<Node?> In(Block b)
        {
            if (ReferenceEquals(b, fn.Entry)) return [null]; // null: whatever the slot held on entry
            var set = new HashSet<Node?>();
            foreach (Block p in b.Preds)
                if (defsOut.TryGetValue(p, out HashSet<Node?>? o)) set.UnionWith(o);
            // A handler is entered from anywhere in its region: every write there may be the last one before it.
            if (handlerOf.TryGetValue(b, out int region))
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
                HashSet<Node?> outSet = In(b);
                if (events.TryGetValue(b, out var list))
                    foreach (var e in list)
                        if (e.IsDef)
                        {
                            // A partial or possible write does not replace all bytes of the parked pointer.
                            if (e.Kind == Kind.Partial) outSet.Add(e.Node);
                            else outSet = [e.Node];
                        }
                if (!defsOut.TryGetValue(b, out HashSet<Node?>? old) || !old.SetEquals(outSet))
                {
                    defsOut[b] = outSet;
                    moving = true;
                }
            }
        }
        if (moving) return false;

        var parked = new Dictionary<Node, int>();
        foreach (var list in events.Values)
            foreach (var e in list)
                if (e.IsDef && e.Kind == Kind.Park)
                    parked[e.Node] = e.Target;
        if (parked.Count == 0) return false;

        var resolved = new Dictionary<Node, int>();
        var observedParks = new HashSet<Node>();
        if (opaque) observedParks.UnionWith(parked.Keys);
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
                    if (e.Kind == Kind.Partial) reaching.Add(e.Node);
                    else reaching = [e.Node];
                    continue;
                }
                if (!reaching.Any(d => d != null && parked.ContainsKey(d))) continue;
                // A read that can see a parked address must read exactly that address, from every way in.
                int? target = null;
                bool ok = e.Node.Type == VT.I64 && stack(e.Node.In[0]) == slot;
                foreach (Node? d in reaching)
                {
                    if (!ok) break;
                    if (d == null || !parked.TryGetValue(d, out int t)) { ok = false; break; }
                    if (target != null && target != t) ok = false;
                    target = t;
                }
                if (!ok || target == null)
                {
                    // Ambiguous: this read stays a read (and the slot keeps its writes); the others are still known.
                    Trace($"slot {slot}: read at 0x{e.Node.Addr:X} sees {string.Join(", ", reaching.Select(d => d == null ? "entry" : d.Op + "@0x" + d.Addr.ToString("X")))}");
                    if (NoPartialParks) return false;
                    foreach (Node? definition in reaching)
                        if (definition != null && parked.ContainsKey(definition)) observedParks.Add(definition);
                    continue;
                }
                resolved[e.Node] = target.Value;
            }
        }
        Node[] removableParks = parked.Keys.Where(store => !observedParks.Contains(store)).ToArray();
        if (resolved.Count == 0 && removableParks.Length == 0) return false;

        // The reads become the address itself.
        var replace = new Dictionary<Node, Node>();
        foreach (var (load, target) in resolved)
        {
            Block? home = fn.Blocks.FirstOrDefault(b => b.Nodes.Contains(load));
            if (home == null) return false;
            Node offset = fn.NewNode(Op.Const, VT.I64, null);
            offset.Imm = target;
            Node address = fn.NewNode(Op.Add, VT.I64, home, sp0, offset);
            address.Addr = load.Addr;
            home.Nodes.Insert(home.Nodes.IndexOf(load), address);
            replace[load] = address;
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
        // With nothing left that could read them, the parking writes do nothing.
        foreach (Node store in removableParks) store.Dead = true;
        return replace.Count != 0 || removableParks.Length != 0;
    }
}
