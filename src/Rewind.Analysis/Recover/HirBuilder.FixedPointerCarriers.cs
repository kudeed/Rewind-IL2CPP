using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed class FixedPointerCarrier(Node root, IndexedFrameBuffer buffer, int slot, TypeSig type,
        NativeBoundedIterators.Contract contract)
    {
        internal readonly Node Root = root;
        internal readonly IndexedFrameBuffer Buffer = buffer;
        internal readonly int Slot = slot;
        internal readonly TypeSig Type = type;
        internal readonly NativeBoundedIterators.Contract Contract = contract;
        internal readonly HashSet<Node> Stores = [], Aliases = [], Calls = [];
        internal FixedCarrierSnapshot? Snapshot;
    }
    private sealed class FixedCarrierSnapshot
    {
        private sealed record NodeState(Op Op, VT Type, long Imm, ulong Addr, object? Aux, Block? Block, Node[] Inputs,
            ulong Target, bool Indirect, bool NoReturn, string? Intrinsic, ArgSlot[]? Slots);
        private readonly Block[] _blocks;
        private readonly Dictionary<Block, (Block[] Preds, Block[] Succs, Node[] Phis, Node[] Nodes, Node? Terminator)> _edges;
        private readonly Node? _stackPointer;
        private readonly Dictionary<Node, NodeState> _nodes;
        internal FixedCarrierSnapshot(Function function)
        {
            _blocks = function.Blocks.ToArray();
            _edges = _blocks.ToDictionary(b => b, b => (b.Preds.ToArray(), b.Succs.ToArray(),
                b.Phis.ToArray(), b.Nodes.ToArray(), b.Terminator));
            function.Params.TryGetValue(function.Regs.StackPointer, out var stackPointer);
            _stackPointer = stackPointer;
            _nodes = AllNodes(function).ToDictionary(n => n, n =>
            {
                CallInfo? call = n.Aux as CallInfo;
                return new NodeState(n.Op, n.Type, n.Imm, n.Addr, n.Aux, n.Block, n.In.ToArray(),
                    call?.Target ?? 0, call?.Indirect ?? false, call?.NoReturn ?? false, call?.Intrinsic,
                    call?.Slots.ToArray());
            });
        }
        private static Node[] AllNodes(Function function) => function.Blocks.SelectMany(b =>
            b.Phis.Concat(b.Nodes).Concat(b.Terminator is { } terminator ? new[] { terminator } : []))
            .Where(n => !n.Dead).Distinct().ToArray();
        internal bool Matches(Function function)
        {
            function.Params.TryGetValue(function.Regs.StackPointer, out var stackPointer);
            if (!ReferenceEquals(stackPointer, _stackPointer) || !function.Blocks.SequenceEqual(_blocks)) return false;
            foreach (var (block, edges) in _edges)
                if (!block.Preds.SequenceEqual(edges.Preds) || !block.Succs.SequenceEqual(edges.Succs) ||
                    !block.Phis.SequenceEqual(edges.Phis) || !block.Nodes.SequenceEqual(edges.Nodes) ||
                    !ReferenceEquals(block.Terminator, edges.Terminator)) return false;
            Node[] now = AllNodes(function);
            if (now.Length != _nodes.Count) return false;
            foreach (Node node in now)
            {
                if (!_nodes.TryGetValue(node, out NodeState? old) || node.Op != old.Op || node.Type != old.Type ||
                    node.Imm != old.Imm || node.Addr != old.Addr || !ReferenceEquals(node.Aux, old.Aux) ||
                    !ReferenceEquals(node.Block, old.Block) || !node.In.SequenceEqual(old.Inputs)) return false;
                if (old.Slots != null && (node.Aux is not CallInfo call || call.Target != old.Target ||
                    call.Indirect != old.Indirect || call.NoReturn != old.NoReturn || call.Intrinsic != old.Intrinsic ||
                    !call.Slots.SequenceEqual(old.Slots))) return false;
            }
            return true;
        }
    }
    private Func<Node, int, bool>? _fixedCarrierNotRetained;

    // A pure lookup of an already proved native summary; this hook never requests another lift.
    internal void PrepareFixedCarrierCaptureProof(Func<Node, int, bool> knownNotRetained)
    {
        if (_fixedCarrierNotRetained != null && !_fixedCarrierNotRetained.Equals(knownNotRetained))
            throw new InvalidOperationException("The fixed-carrier capture proof is already bound.");
        _fixedCarrierNotRetained = knownNotRetained;
    }

    private bool _fixedCarriersPlanned;
    private readonly List<FixedPointerCarrier> _fixedCarriers = [];

    private void PlanFixedPointerCarriers()
    {
        if (_fixedCarriersPlanned || _fixedCarrierNotRetained == null) return;
        _fixedCarriersPlanned = true;
        if (_ptr != 8 || _fixedStackAllocations.Count == 0 || _fn.TryRegions.Count != 0 ||
            _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 }) return;
        Node[] nodes = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        if (nodes.Any(n => n.Op is Op.Call or Op.TailCall &&
            (n.Aux is not CallInfo info || info.Slots.Count != n.In.Length ||
             info.Slots.Distinct().Count() != info.Slots.Count))) return;
        foreach (Node call in nodes)
        {
            if (!FixedCarrierCall(call, out int slot, out TypeSig type, out var contract) ||
                _fixedCarriers.Any(p => p.Slot == slot) ||
                !PointerCellDefinition(call, slot + contract.PointerOffset, 8, out Node pointer, out int pointerPart) ||
                pointerPart != 0 ||
                !PointerCellDefinition(call, slot + contract.LengthOffset, 4, out Node length, out int lengthPart) ||
                !FixedCarrierConstantWord(length.In[1], lengthPart, out uint count) || count == 0 ||
                count > int.MaxValue) continue;
            foreach (var (root, buffer) in _fixedStackAllocations)
            {
                if (buffer.Size <= 0 || buffer.Size % contract.ElementBytes != 0 ||
                    count != (uint)(buffer.Size / contract.ElementBytes) ||
                    (long)buffer.Start + buffer.Size > slot ||
                    !InvokerFrame(pointer.In[1], out int bufferAt) || bufferAt != buffer.Start ||
                    !ReferenceDefinitionDominates(root, pointer) || !ReferenceDefinitionDominates(pointer, call))
                    continue;
                var plan = new FixedPointerCarrier(root, buffer, slot, type, contract);
                plan.Stores.Add(pointer);
                bool valid = true;
                foreach (Node node in nodes)
                {
                    if (node.Op is not (Op.Load or Op.Store) || node.In.Length == 0 ||
                        !InvokerFrame(node.In[0], out int at)) continue;
                    int bytes = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if ((long)at >= (long)slot + 16 || (long)slot >= (long)at + bytes) continue;
                    if (bytes <= 0 || at < slot || (long)at + bytes > (long)slot + 16 ||
                        !PlainMemoryPartOperation(node, bytes)) { valid = false; break; }
                    if (node.Op == Op.Store)
                    {
                        if (ReferenceEquals(node, pointer)) continue;
                        // The original full zero initializer is before the actual pointer publication.
                        // A later clear is not silently treated as the same live carrier.
                        if (node.In[1].IsConstValue(0) && ReferenceDefinitionDominates(node, pointer)) continue;
                        if (at == slot + 8 && bytes is 4 or 8 &&
                            FixedCarrierConstantWord(node.In[1], 0, out uint n) && n == count &&
                            ReferenceDefinitionDominates(node, call)) continue;
                        if (at == slot + 12 && bytes == 4 && node.In[1].IsConst) continue;
                        valid = false; break;
                    }
                    if (at == slot && bytes == 8 &&
                        PointerCellDefinition(node, at, bytes, out Node definition, out int part) && part == 0 &&
                        ReferenceEquals(definition, pointer))
                    { plan.Aliases.Add(node); continue; }
                    if (at >= slot + 8) continue; // count/allocator are scalar values, not pointer aliases
                    valid = false; break;
                }
                if (!valid) continue;
                foreach (Node other in nodes)
                    if (FixedCarrierCall(other, out int otherSlot, out TypeSig otherType, out _) &&
                        otherSlot == slot && otherType.Key == type.Key &&
                        ReferenceDefinitionDominates(pointer, other) &&
                        PointerCellDefinition(other, slot, 8, out Node p, out int part) &&
                        part == 0 && ReferenceEquals(p, pointer) &&
                        PointerCellDefinition(other, slot + 8, 4, out Node l, out int lp) &&
                        FixedCarrierConstantWord(l.In[1], lp, out uint n) && n == count)
                        plan.Calls.Add(other);
                if (!plan.Calls.Contains(call) || !PrivateFixedCarrier(plan, nodes)) continue;
                // No pointer packing is erased. This is a real NativeArray/unsafe-span field store,
                // unlike private argument-vector packaging; all original stores and calls remain.
                plan.Snapshot = new FixedCarrierSnapshot(_fn);
                _fixedCarriers.Add(plan);
            }
        }
    }

    private static bool FixedCarrierConstantWord(Node value, int byteOffset, out uint result)
    {
        result = 0;
        if (!value.IsConst || byteOffset < 0 || byteOffset + 4 > value.Type.Bytes() || byteOffset > 4) return false;
        result = (uint)((ulong)value.Imm >> (byteOffset * 8));
        return true;
    }

    private bool FixedCarrierCall(Node call, out int slot, out TypeSig type,
        out NativeBoundedIterators.Contract contract)
    {
        slot = 0; type = null!; contract = null!;
        if (call.Op != Op.Call || call.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info ||
            !ChosenCalls.TryGetValue(call, out var chosen) || chosen.Shift != 0 || chosen.Method.IsStatic ||
            chosen.Method.Parameters.Length != 0 || !chosen.Abi.Known || chosen.Abi.UsesFullySharedRuntime ||
            chosen.Abi.Return != ReturnKind.Integer ||
            chosen.Method.ReturnType is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean } ||
            chosen.Abi.This is not { Position: 0, Type: { } receiver } ||
            !IsStructType(receiver) || Open(receiver) || !Nameable(receiver) ||
            IntAt(call, 0) is not { } address || !InvokerFrame(address, out slot) || slot >= 0 ||
            !_frameTypes.TryGetValue(slot, out TypeSig? established) || established.Key != receiver.Key ||
            FrameConflicts.Contains(slot) ||
            _p.Layouts.Of(receiver) is not { Known: true, Size: 192 } layout ||
            layout.Fields.FirstOrDefault(field => field.Offset == 0) is not { Size: 16 } header ||
            !PointerContainerType(header.Type) ||
            NativeBoundedIterators.At(_p, info.Target, receiver) is not { } bounded) return false;
        // The original layout, not the 192-byte native contract alone, establishes the typed carrier.
        // The first 16 bytes are independently proved pointer/length/allocator with an eight-byte,
        // complete numeric payload. No reference or another address can be smuggled in an element.
        type = receiver; contract = bounded;
        return true;
    }

    private bool FixedCarrierAddress(FixedPointerCarrier plan, Node node, out long offset, HashSet<Node> active)
    {
        offset = 0;
        if (InvokerFrame(node, out int fixedAt))
        { offset = (long)fixedAt - plan.Buffer.Start; return true; }
        if (plan.Aliases.Contains(node)) return true;
        if (active.Count >= 32 || !active.Add(node)) return false;
        try
        {
            if (node.Type != VT.I64 || node.In.Length != 2 || node.Op is not (Op.Add or Op.Sub)) return false;
            if (node.In[1].IsConst && FixedCarrierAddress(plan, node.In[0], out long start, active))
            {
                try { offset = node.Op == Op.Add ? checked(start + node.In[1].Imm) : checked(start - node.In[1].Imm); }
                catch (OverflowException) { return false; }
                return true;
            }
            if (node.Op == Op.Add && node.In[0].IsConst && FixedCarrierAddress(plan, node.In[1], out start, active))
            {
                try { offset = checked(start + node.In[0].Imm); }
                catch (OverflowException) { return false; }
                return true;
            }
            return false;
        }
        finally { active.Remove(node); }
    }

    private bool FixedCarrierAccess(FixedPointerCarrier plan, Node user, int input, out long upper)
    {
        upper = 0;
        if ((uint)input >= (uint)user.In.Length) return false;
        if (plan.Calls.Contains(user) && user.Aux is CallInfo callInfo &&
            callInfo.Slots[input] == new ArgSlot(ArgSlotKind.IntReg, 0) &&
            InvokerFrame(user.In[input], out int at) && at == plan.Slot)
        { upper = (long)plan.Slot + plan.Contract.ReceiverBytes; return true; }
        if (input != 0 || user.Op is not (Op.Load or Op.Store) ||
            !FixedCarrierAddress(plan, user.In[input], out long offset, [])) return false;
        int width = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
        if (width <= 0 || offset < 0 || offset > plan.Buffer.Size - width ||
            !PlainMemoryPartOperation(user, width)) return false;
        upper = (long)plan.Buffer.Start + plan.Buffer.Size;
        return true;
    }

    private bool PrivateFixedCarrier(FixedPointerCarrier plan, Node[] nodes)
    {
        if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp)) return false;
        var uses = DeadCode.Uses(_fn);
        var values = new HashSet<Node> { sp };
        var pending = new Queue<Node>(); pending.Enqueue(sp);
        foreach (Node alias in plan.Aliases) if (values.Add(alias)) pending.Enqueue(alias);
        var protocols = new Dictionary<Node, InvokerProtocol>();
        while (pending.TryDequeue(out Node? value))
        {
            if (!uses.TryGetValue(value, out var readers)) continue;
            foreach (Node user in readers)
            {
                if (user.Dead || user.Op is Op.Load or Op.Store || user.IsTerminator || plan.Calls.Contains(user)) continue;
                if (user.Op == Op.Call && user.In.Select((v, i) => (v, i)).Where(x => ReferenceEquals(x.v, value))
                    .All(x => PointerContainerReach(user, x.i, protocols) == 0)) continue;
                if (values.Add(user)) pending.Enqueue(user);
            }
        }
        bool HeaderOverlap(long at, int bytes) => at < (long)plan.Slot + plan.Contract.ReceiverBytes &&
            plan.Slot < at + bytes;
        bool BufferOverlap(long at, int bytes) => at < (long)plan.Buffer.Start + plan.Buffer.Size &&
            plan.Buffer.Start < at + bytes;
        foreach (Node user in nodes)
        {
            for (int input = 0; input < user.In.Length; input++)
            {
                Node value = user.In[input];
                if (!values.Contains(value)) continue;
                bool exact = InvokerFrame(value, out int at);
                if (input == 0 && user.Op is Op.Load or Op.Store)
                {
                    int bytes = user.Op == Op.Load ? user.Type.Bytes() : user.In[1].Type.Bytes();
                    if (!exact && !FixedCarrierAccess(plan, user, input, out _)) return false;
                    if (exact && (bytes <= 0 || HeaderOverlap(at, bytes) &&
                        (at < plan.Slot || (long)at + bytes > (long)plan.Slot + plan.Contract.ReceiverBytes) ||
                        BufferOverlap(at, bytes) && (at < plan.Buffer.Start ||
                            (long)at + bytes > (long)plan.Buffer.Start + plan.Buffer.Size))) return false;
                    continue;
                }
                if (user.Op == Op.Store && input == 1 && plan.Stores.Contains(user)) continue;
                if (user.Op is Op.Store or Op.Return) return false;
                if (user.Op is not (Op.Call or Op.TailCall)) continue;
                if (FixedCarrierAccess(plan, user, input, out _)) continue;
                if (user.Op == Op.Call && BlockCopies.Of(user, _p.Helpers) is { IsCopy: false } clear &&
                    input == clear.DestinationInput && clear.Bytes == plan.Buffer.Size &&
                    clear.Operand.IsConstValue(0) && exact && at == plan.Buffer.Start) continue;
                // The carrier itself is initialized before its pointer is published. Account for
                // that exact complete clear; a later clear or any partial/overrunning access is
                // still an overlapping observer, not an initializer of this carrier lifetime.
                if (user.Op == Op.Call && BlockCopies.Of(user, _p.Helpers) is { IsCopy: false } receiverClear &&
                    input == receiverClear.DestinationInput && receiverClear.Bytes == plan.Contract.ReceiverBytes &&
                    receiverClear.Operand.IsConstValue(0) && exact && at == plan.Slot &&
                    plan.Stores.All(store => ReferenceDefinitionDominates(user, store))) continue;
                int reach = PointerContainerReach(user, input, protocols);
                if (reach == 0) continue;
                if (!exact || reach <= 0 || HeaderOverlap(at, reach) || BufferOverlap(at, reach)) return false;
                // A lower frame base may outlive its current, disjoint view. Positive access width
                // does not prove that this actual pointer was not retained for a later observation.
                if (at < (long)plan.Slot + plan.Contract.ReceiverBytes &&
                    _fixedCarrierNotRetained?.Invoke(user, input) != true) return false;
            }
        }
        return true;
    }

    internal bool TryFixedCarrierStore(Node store, long protectedStart, out Node[] aliases)
    {
        aliases = []; PlanFixedPointerCarriers();
        FixedPointerCarrier? plan = _fixedCarriers.FirstOrDefault(p => p.Snapshot?.Matches(_fn) == true && p.Stores.Contains(store) &&
            (long)p.Buffer.Start + p.Buffer.Size <= protectedStart &&
            ((long)p.Slot + p.Contract.ReceiverBytes <= protectedStart || p.Slot >= protectedStart + 8));
        if (plan == null) return false;
        aliases = plan.Aliases.ToArray();
        return true;
    }

    internal bool TryFixedCarrierCall(Node call, int input, out Node[] aliases)
    {
        aliases = []; PlanFixedPointerCarriers();
        return _fixedCarriers.Any(plan => plan.Snapshot?.Matches(_fn) == true && plan.Calls.Contains(call) &&
            (FixedCarrierAccess(plan, call, input, out _) ||
                PointerContainerReach(call, input, new Dictionary<Node, InvokerProtocol>()) == 0));
    }

    internal bool TryDisjointFixedCarrierParkStore(Node store, int parkingSlot) =>
        parkingSlot <= -8 && TryFixedCarrierStore(store, parkingSlot, out _);

    internal bool IsFunctionForPrivateFeedback(Function function) => ReferenceEquals(_fn, function);

    internal bool HasFixedAllocationForPrivateFeedback => _fixedStackAllocations.Count != 0;

    internal bool TryFixedCarrierBufferExtent(int offset, out int bytes)
    {
        bytes = 0; PlanFixedPointerCarriers();
        FixedPointerCarrier? plan = _fixedCarriers.FirstOrDefault(candidate =>
            candidate.Buffer.Start == offset && candidate.Snapshot?.Matches(_fn) == true);
        if (plan == null) return false;
        // A separately reserved byte buffer is not a nominal _frameTypes local. Only its complete
        // bounded/non-exporting carrier proof makes this a limit on every indirect observation.
        bytes = plan.Buffer.Size;
        return bytes > 0;
    }

    private bool TryFixedCarrierAccess(Node user, int input, out long upper)
    {
        upper = 0; PlanFixedPointerCarriers();
        foreach (FixedPointerCarrier plan in _fixedCarriers)
            if (plan.Snapshot?.Matches(_fn) == true && FixedCarrierAccess(plan, user, input, out upper)) return true;
        return false;
    }
}
