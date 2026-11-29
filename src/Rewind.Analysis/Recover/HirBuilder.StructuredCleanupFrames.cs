using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record StructuredCleanupFrame(Node Pending, Node Owner, Node Path, Node Resource,
        Node Retain, TypeSig OwnerType);
    private readonly Dictionary<Node, StructuredCleanupFrame> _structuredCleanupFrames = [];

    // The independently checked cleanup body reads one exception word and four pointers to live
    // caller cells. Its 40-byte context is a compiler carrier, not a managed object's layout. Only
    // the four pointer-packing writes disappear; the exception cell and every payload read remain.
    private void PlanStructuredCleanupFrames()
    {
        if (_ptr != 8 || InvokerFlow() is not { } flow) return;
        Node[] nodes = _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)).Where(node => !node.Dead).ToArray();
        var groups = new Dictionary<int, List<(Node Call, Node Context, int Flag)>>();
        foreach (Node call in nodes)
        {
            if (call.Op != Op.Call || call.Block == null ||
                call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
                info.Slots.Count != call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count ||
                IntAt(call, 0) is not { } context || !InvokerFrame(context, out int at) ||
                at >= 0 || (at & 7) != 0 || (long)at + 40 > 0 ||
                NativeStructuredCleanup.At(_p, info.Target) is not { } shape) continue;
            if (!groups.TryGetValue(at, out var group)) groups[at] = group = [];
            group.Add((call, context, shape.OwnerFlagOffset));
        }
        foreach (var (at, group) in groups)
        {
            var calls = group.Select(item => item.Call).ToHashSet();
            if (group.Select(item => item.Flag).Distinct().Count() != 1) continue;
            var packed = new Node?[4];
            Node? pendingInitial = null;
            var pendingReads = new HashSet<Node>();
            bool valid = true;
            foreach (Node node in nodes)
            {
                if (node.Op is not (Op.Load or Op.Store) || node.In.Length == 0 ||
                    !InvokerFrame(node.In[0], out int offset)) continue;
                int bytes = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                if ((long)offset >= (long)at + 40 || (long)offset + bytes <= at) continue;
                if (bytes != 8 || offset < at || (offset - at) % 8 != 0 || !PlainMemoryPartOperation(node, 8))
                { valid = false; break; }
                if (offset == at)
                {
                    if (node.Op == Op.Load) pendingReads.Add(node);
                    else if (node.In[1].IsConstValue(0))
                    {
                        if (pendingInitial != null) { valid = false; break; }
                        pendingInitial = node;
                    }
                    continue; // actual pending-exception storage; never suppressed
                }
                int index = (offset - at) / 8 - 1;
                if (index is < 0 or >= 4 || node.Op != Op.Store || packed[index] != null ||
                    !InvokerWordStore(node) || !InvokerFrame(node.In[1], out int cell) ||
                    cell < (long)at + 40 || (long)cell + (index == 3 ? 1 : 8) > 0)
                { valid = false; break; }
                packed[index] = node;
            }
            if (!valid || pendingInitial == null || packed.Any(store => store == null)) continue;
            Node[] stores = packed.Select(store => store!).ToArray();
            Node[] cells = stores.Select(store => store.In[1]).ToArray();
            int[] offsets = cells.Select(cell => { InvokerFrame(cell, out int offset); return offset; }).ToArray();
            for (int i = 0; i < offsets.Length; i++)
                for (int j = 0; j < i; j++)
                    if ((long)offsets[i] < (long)offsets[j] + (j == 3 ? 1 : 8) &&
                        (long)offsets[j] < (long)offsets[i] + (i == 3 ? 1 : 8)) valid = false;
            if (!valid || StructuredCleanupOwner(nodes, offsets[0], group[0].Flag, out Node? ownerStore) is not { } owner ||
                !PrivateStructuredCleanupContext(nodes, at, offsets[0], stores, calls) ||
                !StructuredCleanupInitialized(stores.Append(ownerStore!).Append(pendingInitial).ToArray(), calls, pendingReads, flow)) continue;
            // Every call observing this table has the same complete proof. No partially accepted
            // group may erase a word still read by an untranslated native call.
            var frames = group.Select(item => (item.Call, Frame: new StructuredCleanupFrame(
                item.Context, cells[0], cells[1], cells[2], cells[3], owner))).ToArray();
            if (frames.Any(item => !PrepareStructuredCleanup(item.Call, item.Frame))) continue;
            foreach (var item in frames)
            {
                _structuredCleanupFrames[item.Call] = item.Frame;
                RememberStructuredCleanupLocations(item.Call, item.Frame);
            }
            foreach (Node store in stores) _spillStores.Add(store);
        }
    }

    private TypeSig? StructuredCleanupOwner(Node[] nodes, int slot, int flagOffset, out Node? initial)
    {
        initial = null;
        foreach (Node node in nodes)
        {
            if (node.Op != Op.Store || node.In.Length != 2 || !InvokerFrame(node.In[0], out int at)) continue;
            int bytes = node.In[1].Type.Bytes();
            if ((long)at >= (long)slot + 8 || (long)at + bytes <= slot) continue;
            if (initial != null || at != slot || bytes != 8 || !PlainMemoryPartOperation(node, 8) ||
                node.In[1].Op != Op.Param || !_fn.Params.Values.Contains(node.In[1]) ||
                !_sem.TryGetValue(node.In[1], out Sem? value) || value is not SVal { Expr: HArg { Index: -1 }, Type: { } type } ||
                type.IsValueType || type.Definition is not { IsInterface: false } || Open(type) ||
                _p.Layouts.FieldAt(type, flagOffset) is not { Size: 1 } field || field.Offset != flagOffset ||
                field.Field.IsStatic || !(IsBoolType(field.Type) || ReferenceEquals(field.Type, _byte))) return null;
            initial = node;
        }
        return initial != null && _sem[initial.In[1]] is SVal { Type: { } owner } ? owner : null;
    }

    private bool PrivateStructuredCleanupContext(Node[] nodes, int start, int ownerSlot, Node[] packing, HashSet<Node> consumers)
    {
        long end = (long)start + 40;
        var protocols = new Dictionary<Node, InvokerProtocol>();
        var frameCache = new Dictionary<Node, bool>();
        var derivedCache = new Dictionary<Node, bool>();
        bool Frame(Node value) => InvokerCarriesFrame(value, frameCache, []);
        bool Derived(Node value, HashSet<Node> active)
        {
            if (derivedCache.TryGetValue(value, out bool known)) return known;
            if (active.Count >= 128 || !active.Add(value)) return true;
            bool found = InvokerFrame(value, out int at) && at >= start && at < end;
            if (!found && value.Op is not (Op.Param or Op.Const or Op.SlotValue or Op.Load or Op.Proj or Op.Idiom))
                found = value.In.Any(input => Derived(input, active));
            active.Remove(value); derivedCache[value] = found; return found;
        }
        foreach (Node node in nodes)
        {
            if (node.Op is Op.Call or Op.TailCall)
            {
                if (node.Aux is not CallInfo info || info.Slots.Count != node.In.Length ||
                    info.Slots.Distinct().Count() != info.Slots.Count) return false;
                for (int input = 0; input < node.In.Length; input++)
                {
                    Node value = node.In[input];
                    // The complete template consumes only r0. Other raw captures are not actual
                    // inputs, even when a stale register still happens to name this same context.
                    if (consumers.Contains(node) && info.Slots[input] != new ArgSlot(ArgSlotKind.IntReg, 0)) continue;
                    if (!Frame(value) && !Derived(value, [])) continue;
                    if (consumers.Contains(node) && info.Slots[input] == new ArgSlot(ArgSlotKind.IntReg, 0) &&
                        InvokerFrame(value, out int table) && table == start) continue;
                    // A lower frame base or an adjusted/parked alias could reach the carrier. There
                    // is no extent-only exemption for an unknown call or a second physical role.
                    if (!InvokerFrame(value, out int at) || at < end || Derived(value, [])) return false;
                    // The owner class is witnessed by its original this store. An unrelated byref
                    // call must not be able to replace that word before a cleanup reloads it.
                    if (at < (long)ownerSlot + 8)
                    {
                        int reach = InvokerInputReach(node, input, protocols);
                        if (reach < 0 || (long)at + reach > ownerSlot) return false;
                    }
                }
                continue;
            }
            if (node.Op is Op.Load or Op.Store && node.In.Length > 0 && Frame(node.In[0]) &&
                !InvokerFrame(node.In[0], out _)) return false;
            if (node.Op == Op.Store && node.In.Length == 2 && Frame(node.In[1]) && !packing.Contains(node)) return false;
            if (node.Op == Op.Return && node.In.Any(Frame)) return false;
            for (int input = 0; input < node.In.Length; input++)
            {
                if (!Derived(node.In[input], [])) continue;
                if (node.Op is Op.Load or Op.Store && input == 0 && InvokerFrame(node.In[0], out _)) continue;
                if (node.Op is Op.Add or Op.Sub && node.In.Length == 2 && input == 0 && node.In[1].IsConst) continue;
                if (node.Op == Op.Add && node.In.Length == 2 && input == 1 && node.In[0].IsConst) continue;
                if (node.Op == Op.Phi && InvokerFrame(node, out int at) &&
                    node.In.All(value => InvokerFrame(value, out int from) && from == at)) continue;
                return false;
            }
        }
        return true;
    }

    private bool StructuredCleanupInitialized(Node[] stores, HashSet<Node> calls, HashSet<Node> pendingReads, InvokerExceptionFlow flow)
    {
        // Exact original native call facts are required for the replacement's exception point.
        foreach (Node call in calls)
        {
            if (call.Block == null) return false;
            if (_fn.TryRegions.Count == 0) continue;
            if (!flow.Calls.TryGetValue(call, out int region)) return false;
            Block? nearest = flow.Handlers.TryGetValue(call.Block, out Block[]? handlers) ? handlers[0] : null;
            if (region < 0 ? nearest != null : !ReferenceEquals(nearest, flow.Regions[region])) return false;
        }
        var written = stores.Select((store, index) => (store, bit: 1 << index)).ToDictionary(item => item.store, item => item.bit);
        int complete = (1 << stores.Length) - 1;
        var work = new Queue<(Block Block, int Mask)>();
        var seen = new HashSet<(Block Block, int Mask)>();
        var reached = new HashSet<Node>();
        work.Enqueue((_fn.Entry, 0));
        int budget = 500000;
        while (work.TryDequeue(out var point))
        {
            if (!seen.Add(point)) continue;
            int mask = point.Mask;
            void ObserveHandlers()
            {
                if (flow.Handlers.TryGetValue(point.Block, out Block[]? handlers))
                    foreach (Block handler in handlers) work.Enqueue((handler, mask));
            }
            foreach (Node node in point.Block.Nodes)
            {
                if (node.Dead) continue;
                if (--budget < 0) return false;
                // Missing original helpers can retain throwing managed projections. Unknown calls
                // and typed-catch rejection conservatively reach every enclosing handler.
                if (flow.UnlocatedProjections || InvokerProjectionMayThrow(node) || node.Op is Op.Call or Op.TailCall)
                    ObserveHandlers();
                if (written.TryGetValue(node, out int bit)) mask |= bit;
                if (pendingReads.Contains(node) && (mask & written[stores[^1]]) == 0) return false;
                if (!calls.Contains(node)) continue;
                if (mask != complete) return false;
                reached.Add(node);
            }
            if (flow.UnlocatedProjections) ObserveHandlers();
            if (flow.TryBodies.TryGetValue(point.Block, out Block? body)) work.Enqueue((body, mask));
            else foreach (Block successor in point.Block.Succs) work.Enqueue((successor, mask));
        }
        return reached.SetEquals(calls);
    }
}
