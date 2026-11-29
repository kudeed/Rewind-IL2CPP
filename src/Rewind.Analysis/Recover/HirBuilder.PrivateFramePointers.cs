using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record PrivateInvokerPointer(Node Address, Node Value, InvokerStorage Storage,
        Node Call, CallInfo Info, Node[] Inputs, ArgSlot[] Slots);
    private readonly Dictionary<Node, List<PrivateInvokerPointer>> _privateInvokerPointers = [];

    // Record only final accepted plans: the vector's complete normal/exceptional read lifetime and
    // all its managed consumers have already been proved, including shared-store fixed points.
    private void RememberPrivateInvokerPointers(InvokerPlan plan)
    {
        if (plan.Call.Aux is not CallInfo info) return;
        foreach (InvokerArgument argument in plan.Arguments)
        {
            if (argument.Storage == null || !_methodInfoInvokerStores.ContainsKey(argument.Store)) continue;
            Node store = argument.Store;
            if (!_privateInvokerPointers.TryGetValue(store, out var proofs)) _privateInvokerPointers[store] = proofs = [];
            proofs.Add(new(store.In[0], store.In[1], argument.Storage, plan.Call, info,
                plan.Call.In.ToArray(), info.Slots.ToArray()));
        }
    }

    private bool PrivateInvokerPointerStore(Node store, long protectedStart)
    {
        if (!_privateInvokerPointers.TryGetValue(store, out var proofs) || proofs.Count == 0 ||
            !_methodInfoInvokerStores.ContainsKey(store) || !InvokerFrame(store.In[0], out int slot) ||
            (long)slot < protectedStart + 8 && protectedStart < (long)slot + 8) return false;
        foreach (PrivateInvokerPointer proof in proofs)
        {
            if (!ReferenceEquals(store.In[0], proof.Address) || !ReferenceEquals(store.In[1], proof.Value) ||
                proof.Call.Dead || proof.Call.Block == null || !proof.Call.Block.Nodes.Contains(proof.Call) ||
                !_methodInfoInvokers.ContainsKey(proof.Call) || !ReferenceEquals(proof.Call.Aux, proof.Info) ||
                !proof.Call.In.SequenceEqual(proof.Inputs) || !proof.Info.Slots.SequenceEqual(proof.Slots)) return false;
            Node address = _sharedAnyPacking.TryGetValue((proof.Call, store), out SharedAnyPacking? packing) &&
                ReferenceEquals(packing.Word, proof.Value) ? packing.Address : UnparkedMemoryAddress(proof.Value);
            TypeSig type = proof.Storage.Type;
            if (InvokerFrame(address, out int at))
            {
                // A vector's eight-byte slot says nothing about the bytes behind its pointer. This
                // bound comes independently from the exact accepted managed parameter's storage.
                if (type.ContainsGenericParameter || FullySharedAbi.RuntimeSized(_m, type) ||
                    !RuntimeIndependentStorage(type) || _p.Layouts.SizeOf(type) is not { Known: true, Size: > 0 } size ||
                    (long)at < protectedStart + 8 && protectedStart < (long)at + size.Size) return false;
            }
            else if (_invokerRegionCeiling is not int ceiling || ceiling > protectedStart ||
                !InvokerRegionAddress(address, out Node? allocation, out long displacement) ||
                !_invokerRegions.TryGetValue(allocation!, out InvokerRegion? region) ||
                !ReferenceEquals(region.Type, type) || displacement != (region.Box ? 2 * _ptr : 0)) return false;
        }
        return true;
    }

    // The result address of an exact invoker protocol is private when the managed signature itself has
    // one fixed register result: the native callee returns those bits, then the invoker writes them.
    // Do not infer this from substituting a generic TResult with a small logical type: the registered
    // full-sharing body can still use an explicit return-buffer argument in that case.
    internal bool TryInvokerRegisterResult(Node call, int input, out int bytes)
    {
        bytes = 0;
        // This memory effect precedes private-vector lowering: a previous overlapping frame type
        // may be the very reason a whole managed plan cannot yet be accepted. The stored native
        // call/slot/input identity and exact protocol prove the output independently of that plan.
        if (!TryInvokerVectorExtent(call, input, out int written) ||
            (MethodInfoInvoker(call) ?? RuntimeConstrainedInvoker(call)) is not { } protocol ||
            call.Aux is not CallInfo info || info.Slots[input] != new ArgSlot(ArgSlotKind.IntReg, protocol.ResultPosition)) return false;
        SMethod target = protocol.Method;
        TypeSig result = target.Method.ReturnType;
        if (result.IsVoid || result.ContainsGenericParameter || FullySharedAbi.RuntimeSized(_m, result) ||
            !RuntimeIndependentStorage(result, unmanaged: true) ||
            _p.Layouts.SizeOf(result) is not { Known: true, Size: > 0 } layout || layout.Size != written) return false;
        MethodAbi abi = _p.Abi.For(target.Method, target.Inst?.ClassArguments ?? [], target.Inst?.MethodArguments ?? []);
        // Parameter layouts may still be open. The return alone has an independent closed layout,
        // and its own ABI classification must agree exactly; no generic-parameter size is borrowed.
        if (abi.ReturnType.Key != result.Key || abi.ReturnSize != written || abi.ReturnBuffer != null ||
            abi.Return is not (ReturnKind.Integer or ReturnKind.Float or ReturnKind.Double or
                ReturnKind.StructInRegister or ReturnKind.StructInRegisterPair or ReturnKind.FloatAggregate)) return false;
        bytes = written;
        return true;
    }

    // Called only while inspecting the same built function. This does not make arbitrary pointer
    // storage private, and it never computes a new native-callee summary. Unknown retention stays
    // unknown. The caller must propagate every returned alias Load through its own access checks.
    internal bool TryPrivateFramePointerStore(Node store, long canaryStart,
        Func<Node, int, bool> knownNotRetained, out Node[] aliasLoads)
    {
        aliasLoads = [];
        if (_ptr != 8 || store.Dead || store.Op != Op.Store || store.In.Length != 2 || store.In[1].Type != VT.I64 ||
            store.Block == null || !_fn.Blocks.Contains(store.Block) || !store.Block.Nodes.Contains(store)) return false;
        if (PrivateInvokerPointerStore(store, canaryStart)) return true;
        if (_fn.TryRegions.Count != 0 || _p.ExceptionInfo(_fn.Address) is { TryBlocks.Count: > 0 } ||
            !_spillStores.Contains(store) || !InvokerFrame(store.In[0], out int slot) ||
            slot >= 0 || (long)slot < canaryStart + 8 && canaryStart < (long)slot + 8) return false;

        Node[] nodes = _fn.Blocks.SelectMany(block => block.Phis.Concat(block.Nodes)).Where(node => !node.Dead).ToArray();
        var cells = new Dictionary<int, Node[]?>();
        bool ParkingCell(int at, out Node[] loads)
        {
            loads = [];
            if (at >= 0) return false;
            if (cells.TryGetValue(at, out Node[]? prior))
            { if (prior == null) return false; loads = prior; return true; }
            cells[at] = null;
            var reads = new List<Node>();
            bool written = false;
            foreach (Node node in nodes)
            {
                if (node.Op is not (Op.Load or Op.Store) || node.In.Length == 0 ||
                    !InvokerFrame(node.In[0], out int from)) continue;
                int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                if ((long)from >= (long)at + 8 || (long)at >= (long)from + width) continue;
                if (from != at || width != 8 || !PlainMemoryPartOperation(node, 8)) return false;
                if (node.Op == Op.Store)
                {
                    if (!_spillStores.Contains(node)) return false;
                    written = true;
                }
                else
                {
                    // PlanSlot proved the exact same reaching address on every incoming path.
                    // An earlier uninitialized read, a partial read or an unresolved merge fails.
                    if (!_refLoads.ContainsKey(node) && !_spillLoads.ContainsKey(node)) return false;
                    reads.Add(node);
                }
            }
            if (!written) return false;
            cells[at] = loads = reads.ToArray();
            return true;
        }
        if (!ParkingCell(slot, out _)) return false;
        var protocols = new Dictionary<Node, InvokerProtocol>();
        foreach (Node call in nodes.Where(node => node.Op is Op.Call or Op.TailCall))
            if ((MethodInfoInvoker(call) ?? RuntimeConstrainedInvoker(call)) is { } protocol) protocols[call] = protocol;
        var frameValues = new Dictionary<Node, bool>();
        bool Frame(Node value) => InvokerCarriesFrame(value, frameValues, []);
        // Prove the complete parking group. A pointer can pass through several cells; checking only
        // the requested cell would miss a clobber of another cell whose loaded alias leads back here.
        foreach (Node node in nodes)
            if (node.Op == Op.Store && node.In.Length == 2 && Frame(node.In[1]) && _spillStores.Contains(node))
                if (!InvokerFrame(node.In[0], out int at) || !ParkingCell(at, out _)) return false;
        int[] parked = cells.Where(pair => pair.Value != null).Select(pair => pair.Key).ToArray();
        long lowest = parked.Min(), highest = (long)parked.Max() + 8;
        bool Overlaps(int at, int bytes) => parked.Any(cell => (long)at < (long)cell + 8 && (long)cell < (long)at + bytes);
        bool PrivateVector(Node call, int input) => _methodInfoInvokers.ContainsKey(call) &&
            protocols.TryGetValue(call, out InvokerProtocol? protocol) && call.Aux is CallInfo info &&
            info.Slots[input] == new ArgSlot(ArgSlotKind.IntReg, protocol.ArgumentPosition) &&
            TryInvokerVectorExtent(call, input, out int bytes) && bytes > 0;
        foreach (Node node in nodes)
        {
            if (node.Op is Op.Call or Op.TailCall)
            {
                if (node.Aux is not CallInfo info || info.Slots.Count != node.In.Length) return false;
                for (int input = 0; input < node.In.Length; input++)
                {
                    if (!Frame(node.In[input])) continue;
                    int reach = InvokerInputReach(node, input, protocols);
                    bool blockPointer = false;
                    if (BlockCopies.Of(node, _p.Helpers, tail: true) is { } copy && copy.Size.IsConst &&
                        copy.Size.UImm <= int.MaxValue &&
                        (input == copy.DestinationInput || copy.IsCopy && input == copy.OperandInput))
                    { reach = (int)copy.Size.UImm; blockPointer = true; }
                    if (reach == 0) continue;
                    if (InvokerFrame(node.In[input], out int at))
                    {
                        if (reach < 0 || Overlaps(at, reach)) return false;
                        // Even a disjoint old object can have its base retained and adjusted later
                        // into this parking cell. A forward extent is not a non-retention proof.
                        if (at < highest && !blockPointer && !PrivateVector(node, input) &&
                            !TryInvokerRegisterResult(node, input, out _) && !knownNotRetained(node, input)) return false;
                    }
                    else if (!TryDynamicFrameAccess(node, input, out long ceiling) || ceiling > lowest) return false;
                }
                continue;
            }
            if (node.Op is Op.Load or Op.Store && node.In.Length > 0 && Frame(node.In[0]))
            {
                if (InvokerFrame(node.In[0], out int at))
                {
                    int width = node.Op == Op.Load ? node.Type.Bytes() : node.In[1].Type.Bytes();
                    if (width <= 0 || Overlaps(at, width) &&
                        (width != 8 || !cells.TryGetValue(at, out Node[]? cellReads) || cellReads == null ||
                         node.Op == Op.Load && !cellReads.Contains(node) || node.Op == Op.Store && !_spillStores.Contains(node))) return false;
                }
                else if (!TryDynamicFrameAccess(node, 0, out long ceiling) || ceiling > lowest) return false;
            }
            if (node.Op == Op.Store && node.In.Length == 2 && Frame(node.In[1]))
            {
                // Resolve every private parking export, not just stores whose destination happens
                // to be this cell. Otherwise a lower base can hide in another slot and re-enter it.
                if (_spillStores.Contains(node) && InvokerFrame(node.In[0], out int other) &&
                    cells.TryGetValue(other, out Node[]? readers) && readers != null) continue;
                if (parked.All(cell => PrivateInvokerPointerStore(node, cell))) continue;
                return false;
            }
            if (node.Op == Op.Return && node.In.Any(Frame)) return false;
        }
        aliasLoads = cells.Values.Where(reads => reads != null).SelectMany(reads => reads!).Distinct().ToArray();
        return true;
    }

    // Only an existing exact fixed-frame meaning is exposed; this query does not plan a new spill
    // or evaluate a pointer. It lets a caller check accesses through the aliases returned above.
    internal bool TryProvenFrameOffset(Node address, out int offset) => InvokerFrame(address, out offset);
}
