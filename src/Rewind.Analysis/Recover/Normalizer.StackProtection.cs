using Rewind.Analysis.Arm64;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    /// <summary>
    /// A compiler stack protector can run immediately before an implicit managed throw. Both successors
    /// terminate, so RemoveGuards deliberately does not treat that shape as an ordinary implicit check.
    /// Recognize only the native protector here; its successful successor, and every earlier effect, stay.
    /// This is instrumentation recognition, not forwarding an arbitrary load across a call.
    /// </summary>
    internal bool CompleteStackProtectionChecks(Function fn, NormalizeResult normalization,
        Func<Node, int, int> escapeExtent, Func<Node, int, long?> dynamicUpperExclusive,
        Func<Node, long, Node[]?> privatePointerStore, Func<Node, long?> provenFrameOffset,
        Func<Node, int, Node[]?>? pointerCallAliases = null)
    {
        // Typed invoker/storage plans become available only after HIR has resolved the real calls.
        // Keep the first normalization's cast and initialization facts: this retry changes only a
        // proved native protector branch, not any managed guard or earlier memory effect.
        _fn = fn;
        _result = normalization;
        _b = new IrBuilder(fn);
        _replace.Clear();
        return RemoveStackProtectionChecks(escapeExtent, dynamicUpperExclusive, privatePointerStore, provenFrameOffset, pointerCallAliases);
    }

    private bool RemoveStackProtectionChecks(Func<Node, int, int>? escapeExtent,
        Func<Node, int, long?>? dynamicUpperExclusive = null,
        Func<Node, long, Node[]?>? privatePointerStore = null, Func<Node, long?>? provenFrameOffset = null,
        Func<Node, int, Node[]?>? pointerCallAliases = null)
    {
        if (!ReferenceEquals(_fn.Regs, RegisterModel.Arm64) || !ReferenceEquals(program.Abi.Regs, _fn.Regs) ||
            !_fn.Params.TryGetValue(A64Lifter.VarTpidr, out Node? threadPointer) ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stackPointer))
            return false;

        var cfg = new Cfg(_fn);
        var stores = new List<(Node Store, long Start, int Size)>();
        foreach (Block block in _fn.Blocks)
            foreach (Node node in block.Nodes)
                if (!node.Dead && node.Op == Op.Store && node.In.Length == 2 &&
                    FrameOffset(node.In[0], out long at))
                    stores.Add((node, at, node.In[1].Type.Bytes()));

        var proved = new HashSet<(Node, ProtectorValue)>();
        var active = new HashSet<(Node, ProtectorValue)>();
        bool Before(Node store, Node load) =>
            store.Block != null && load.Block != null &&
            (ReferenceEquals(store.Block, load.Block)
                ? store.Block.Nodes.IndexOf(store) < store.Block.Nodes.IndexOf(load)
                : cfg.Dominates(store.Block, load.Block));

        var consumedSlots = new Dictionary<Node, HashSet<ArgSlot>?>();
        bool Untaken(Node call, int input)
        {
            if (call.Aux is not CallInfo { Indirect: false, Intrinsic: null } info ||
                info.Slots.Count != call.In.Length || (uint)input >= (uint)info.Slots.Count ||
                info.Slots[input].Kind is not (ArgSlotKind.IntReg or ArgSlotKind.FloatReg or ArgSlotKind.Stack))
                return false;
            if (!consumedSlots.TryGetValue(call, out HashSet<ArgSlot>? taken))
            {
                var target = program.Resolve(info.Target);
                if (target.IsManaged && target.Helper == null && !target.Forwarded)
                {
                    var candidates = target.Methods.Select(method => program.Abi.For(method, [], []))
                        .Concat(target.Insts.Select(inst => program.Abi.For(inst))).ToList();
                    if (candidates.Count != 0 && candidates.All(abi => abi.Known))
                    {
                        taken = [];
                        foreach (var abi in candidates)
                            // All physical words count, including aggregate tails and stack positions.
                            taken.UnionWith(ProgramAnalysis.SlotsFrom(abi, _fn.Regs).Slots!);
                    }
                }
                consumedSlots[call] = taken;
            }
            return taken != null && !taken.Contains(info.Slots[input]);
        }

        var ranges = new Dictionary<(Node, int), int>();
        int Reach(Node call, int input)
        {
            if (ranges.TryGetValue((call, input), out int known)) return known;
            int bytes = Untaken(call, input) ? StackPromotion.NotTaken
                : BlockCopies.Access(call, input, program.Helpers, out int count, out _, out _) ? count
                : escapeExtent?.Invoke(call, input) ?? -1;
            ranges[(call, input)] = bytes;
            return bytes;
        }

        bool FrameOffset(Node raw, out long offset)
        {
            offset = 0;
            Node value = Resolve(raw);
            for (int depth = 0; depth < 16; depth++)
            {
                if (ReferenceEquals(value, stackPointer)) return offset is > -0x4000000 and < 0x4000000;
                if (value.Op is not (Op.Add or Op.Sub) || value.In.Length != 2 || !value.In[1].IsConst) return false;
                long part = IrBuilder.SImm(value.In[1]);
                if (part is < -0x4000000 or > 0x4000000) return false;
                offset += value.Op == Op.Add ? part : -part;
                value = Resolve(value.In[0]);
            }
            return false;
        }

        // Follow the whole derived address, including arithmetic that leaves the candidate slot
        // and comes back, merges, casts, and a call's potentially aliased return. A late complete
        // private parking proof can expose loads of that address: include every one in the same
        // closure, so their eventual accesses/escapes are still checked against this saved guard.
        var uses = DeadCode.Uses(_fn);
        bool LiveAlias(Node value) => !value.Dead && value.Type == VT.I64 && value.In.Length == 1 &&
            (value.Op == Op.Load || value.Op == Op.Proj && value.In[0].Op == Op.Call) &&
            value.Block != null && _fn.Blocks.Contains(value.Block) && value.Block.Nodes.Contains(value);
        HashSet<Node> FrameValues(long at, out HashSet<Node> privateStores)
        {
            privateStores = [];
            var values = new HashSet<Node> { stackPointer };
            var work = new Queue<Node>();
            work.Enqueue(stackPointer);
            while (work.Count != 0)
            {
                Node value = work.Dequeue();
                if (!uses.TryGetValue(value, out List<Node>? users)) continue;
                foreach (Node user in users)
                {
                    if (user.Dead) continue;
                    if (user.Op == Op.Store && user.In.Length == 2 && ReferenceEquals(Resolve(user.In[1]), value) &&
                        privatePointerStore?.Invoke(user, at) is { } aliases &&
                        aliases.All(load => LiveAlias(load)))
                    {
                        privateStores.Add(user);
                        foreach (Node alias in aliases)
                            if (values.Add(alias)) work.Enqueue(alias);
                    }
                    if (user.Op is Op.Load or Op.Store || user.IsTerminator) continue;
                    if (user.Op == Op.Call)
                    {
                        bool takes = false;
                        for (int i = 0; i < user.In.Length; i++)
                        {
                            if (!ReferenceEquals(user.In[i], value) || Reach(user, i) == StackPromotion.NotTaken) continue;
                            // A complete pointer-container contract distinguishes a loaded payload
                            // pointer from its header address, and a scalar length from both. Its
                            // exact returned aliases are already checked as independent addresses.
                            if (pointerCallAliases?.Invoke(user, i) is { } returnedAliases && returnedAliases.All(LiveAlias))
                            {
                                foreach (Node alias in returnedAliases) if (values.Add(alias)) work.Enqueue(alias);
                            }
                            else takes = true;
                        }
                        if (!takes) continue;
                    }
                    if (values.Add(user)) work.Enqueue(user);
                }
            }
            return values;
        }

        // No frame-derived address may escape through an unknown span. Known calls use the same bounds
        // as the existing frame analysis; block moves use their exact byte count. Checking complete ranges
        // also catches an access starting before the saved guard, not just one whose first byte is inside it.
        var privateSlots = new Dictionary<long, bool>();
        bool PrivateSlot(long at)
        {
            if (privateSlots.TryGetValue(at, out bool known)) return known;
            HashSet<Node> frameValues = FrameValues(at, out HashSet<Node> privateStores);
            bool Overlap(long from, int bytes) => from < at + 8 && at < from + bytes;
            foreach (Block block in _fn.Blocks)
                foreach (Node user in block.Nodes)
                {
                    if (user.Dead) continue;
                    for (int i = 0; i < user.In.Length; i++)
                    {
                        Node value = Resolve(user.In[i]);
                        if (!frameValues.Contains(value)) continue;
                        bool exact = FrameOffset(value, out long address);
                        bool direct = exact;
                        if (!exact && provenFrameOffset?.Invoke(value) is long parked)
                        {
                            exact = true;
                            address = parked;
                        }
                        if (i == 0 && user.Op is Op.Load or Op.Store)
                        {
                            // Only this exact access may use the bound. Merely deriving an address
                            // below the fixed frame says nothing about a later write through it.
                            if (!exact && dynamicUpperExclusive?.Invoke(user, i) is long upper && upper <= at) continue;
                            int bytes = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
                            // Only direct fixed stores occur in FromSlot's complete write audit.
                            // An alias may prove disjointness, never hide another write to the guard.
                            if (!exact || bytes <= 0 || Overlap(address, bytes) && (!direct || address != at || bytes != 8))
                                return privateSlots[at] = false;
                            continue;
                        }
                        if (user.Op is Op.Call or Op.TailCall)
                        {
                            int bytes = Reach(user, i);
                            if (bytes == StackPromotion.NotTaken) continue;
                            if (!exact && dynamicUpperExclusive?.Invoke(user, i) is long upper && upper <= at) continue;
                            if (!exact || bytes <= 0 || Overlap(address, bytes)) return privateSlots[at] = false;
                            continue;
                        }
                        if (user.Op == Op.Store && i == 1 && privateStores.Contains(user)) continue;
                        if (user.Op == Op.Store || user.Op == Op.Return) return privateSlots[at] = false;
                        // Pure derivations do not themselves access memory; every derived use is checked.
                    }
                }
            return privateSlots[at] = true;
        }

        bool FromSlot(Node load, ProtectorValue kind, int depth)
        {
            if (load.In.Length != 1 || !FrameOffset(load.In[0], out long at) ||
                at >= 0 || at + 8 > 0 || !PrivateSlot(at)) return false;
            bool initialized = false;
            foreach (var (store, start, size) in stores)
            {
                if (start >= at + 8 || at >= start + size) continue;
                if (start != at || size != 8 || store.Aux is HandlerSave) return false;
                Node value = Resolve(store.In[1]);
                bool source = kind == ProtectorValue.SavedGuard
                    ? Is(value, ProtectorValue.Guard, depth + 1) || Is(value, ProtectorValue.SavedGuard, depth + 1)
                    : Is(value, kind, depth + 1);
                if (!source) return false;
                initialized |= Before(store, load);
            }
            return initialized;
        }

        bool Is(Node raw, ProtectorValue kind, int depth = 0)
        {
            Node value = Resolve(raw);
            if (value.Type != VT.I64 || depth > 48) return false;
            var key = (value, kind);
            if (proved.Contains(key)) return true;
            if (!active.Add(key)) return false;
            bool found = false;
            try
            {
                if (kind == ProtectorValue.ThreadPointer && ReferenceEquals(value, threadPointer))
                    found = true;
                else if (kind == ProtectorValue.Guard && value is { Op: Op.Const, Aux: NativeStackGuard guard } &&
                         guard.Offset == 0x28 && ReferenceEquals(guard.ThreadPointer, threadPointer))
                    found = true;
                else if (value.Op == Op.Phi && value.Block is { } block && value.In.Length == block.Preds.Count &&
                         value.In.Length is > 0 and <= 64)
                {
                    bool seeded = false;
                    found = true;
                    foreach (Node input in value.In)
                    {
                        if (ReferenceEquals(Resolve(input), value)) continue;
                        if (!Is(input, kind, depth + 1)) { found = false; break; }
                        seeded = true;
                    }
                    found &= seeded;
                }
                else if (value.Op == Op.Load)
                {
                    if (kind == ProtectorValue.Guard && value.In.Length == 1 &&
                        Resolve(value.In[0]) is { Op: Op.Add, In.Length: 2 } address &&
                        Resolve(address.In[1]).IsConstValue(0x28))
                        found = Is(address.In[0], ProtectorValue.ThreadPointer, depth + 1);
                    else if (kind is ProtectorValue.ThreadPointer or ProtectorValue.SavedGuard)
                        found = FromSlot(value, kind, depth + 1);
                }
            }
            finally { active.Remove(key); }
            if (found) proved.Add(key);
            return found;
        }

        bool changed = false;
        foreach (Block block in _fn.Blocks)
        {
            if (block.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || block.Succs.Count != 2)
                continue;
            Node condition = Resolve(branch.In[0]);
            if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2 ||
                condition.In.Any(input => input.Type != VT.I64)) continue;
            int failureSide = condition.Op == Op.CmpNe ? 0 : 1;
            Block failure = block.Succs[failureSide], success = block.Succs[1 - failureSide];
            if (ReferenceEquals(failure, success) || ClassifyThrowBlock(failure, out _, out _) != ThrowKind.StackCheck ||
                failure.Nodes.Any(node => !node.Dead && node.IsEffect && node.Op is not (Op.Call or Op.Unreachable)))
                continue;
            if (!(Is(condition.In[0], ProtectorValue.Guard) && Is(condition.In[1], ProtectorValue.SavedGuard) ||
                  Is(condition.In[1], ProtectorValue.Guard) && Is(condition.In[0], ProtectorValue.SavedGuard)))
                continue;
            RemoveEdge(block, failure);
            MakeJump(block, success);
            _result.GuardsRemoved++;
            changed = true;
        }
        return changed;
    }

    private enum ProtectorValue { ThreadPointer, Guard, SavedGuard }
}
