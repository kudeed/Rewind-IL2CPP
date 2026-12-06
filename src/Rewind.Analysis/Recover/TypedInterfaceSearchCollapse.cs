using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Passes;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// Transfer one complete compiler-generated interface lookup into the already-proved managed
/// interface invocation. The miss helper is not declared pure: its dynamic lookup, variance,
/// null/failure and implementation-initialization obligations belong to that same callvirt.
/// There may be no unproved user effect/read, escaping native result or EH boundary between
/// the lookup and its invocation. An earlier exact non-null edge can justify keeping a native
/// read in Start before lookup. A helper by itself is never removed by this rule.
/// </summary>
internal sealed partial class TypedInterfaceSearchCollapse
{
    private readonly Function _function;
    private readonly Node _call;
    private readonly RetainedInterfaceSearchProof.Match _search;
    private readonly MethodAbi _abi;
    private readonly ClosedInterfaceDispatchContract _binding;
    private readonly Func<bool> _stillSelected;
    private TypedInterfaceIntegerSnapshot.Epoch _epoch;
    private readonly AbiParam[] _parameters;
    private readonly ReturnKind _return;
    private readonly TypeSig _returnType;
    private readonly int _returnSize, _returnCount;
    private readonly TypedInterfaceFrameArgument[] _frameArguments;
    private readonly Func<bool>? _prefixControlFlowComplete;
    private readonly bool _prefixControlFlowCaptured;
    private readonly TypedInterfaceNormalReturnWitness[] _normalReturns;
    private readonly TypedInterfaceManagedFieldRead[] _managedFieldReads;

    private TypedInterfaceSearchCollapse(Function function, Node call, RetainedInterfaceSearchProof.Match search,
        MethodAbi abi, ClosedInterfaceDispatchContract binding, Func<bool> stillSelected,
        TypedInterfaceIntegerSnapshot.Epoch epoch, IEnumerable<TypedInterfaceFrameArgument> frameArguments,
        Func<bool>? prefixControlFlowComplete, IEnumerable<TypedInterfaceNormalReturnWitness> normalReturns,
        IEnumerable<TypedInterfaceManagedFieldRead> managedFieldReads)
    {
        _frameArguments = frameArguments.ToArray();
        _normalReturns = normalReturns.ToArray();
        _managedFieldReads = managedFieldReads.ToArray();
        _prefixControlFlowComplete = prefixControlFlowComplete;
        _prefixControlFlowCaptured = prefixControlFlowComplete?.Invoke() == true;
        _function = function; _call = call; _search = search; _abi = abi; _binding = binding;
        _stillSelected = stillSelected; _epoch = epoch;
        _parameters = [.. abi.Params]; _return = abi.Return; _returnType = abi.ReturnType;
        _returnSize = abi.ReturnSize; _returnCount = abi.ReturnCount;
    }

    internal static TypedInterfaceSearchCollapse? CaptureSuccessfulInvocation(Function function, Node call,
        RetainedInterfaceSearchProof.Match search, MethodAbi abi, ClosedInterfaceDispatchContract binding,
        Func<bool> stillSelected, TypedInterfaceIntegerSnapshot.Epoch epoch,
        IEnumerable<TypedInterfaceFrameArgument>? frameArguments = null,
        Func<bool>? prefixControlFlowComplete = null,
        IEnumerable<TypedInterfaceNormalReturnWitness>? normalReturns = null,
        IEnumerable<TypedInterfaceManagedFieldRead>? managedFieldReads = null)
    {
        TypedInterfaceSearchCollapse? Refused(string gate)
        {
            InterfaceSearchCollapseDiagnostic.Record(function, call, "capture", gate, search, abi);
            return null;
        }
        if (!ReferenceEquals(function.Regs, RegisterModel.Arm64)) return Refused("register-model");
        if (!stillSelected()) return Refused("selected-call");
        if (!binding.Unchanged()) return Refused("binding");
        if (!abi.Known) return Refused("abi-unknown");
        if (abi.UsesFullySharedRuntime) return Refused("abi-fully-shared");
        if (abi.UsesFullySharedReturnBuffer) return Refused("abi-shared-return-buffer");
        if (abi.ReturnBuffer != null) return Refused("abi-return-buffer");
        if (call is not { Dead: false, Op: Op.Call or Op.TailCall, Block: not null })
            return Refused("call-shape");
        if (binding.Method.Slot != search.Slot) return Refused("slot-binding");
        if (!InterfaceRegisterParameters.Proves(binding.Method, abi, binding))
            return Refused("parameter-abi");
        var captured = new TypedInterfaceSearchCollapse(function, call, search, abi, binding,
            stillSelected, epoch, frameArguments ?? [], prefixControlFlowComplete, normalReturns ?? [], managedFieldReads ?? []);
        InterfaceSearchCollapseDiagnostic.Record(function, call, "capture", "accepted", search, abi);
        return captured;
    }

    internal static bool CompleteBuildEpoch(Function function, TypedInterfaceIntegerSnapshot.Epoch captured,
        IReadOnlyList<TypedInterfaceSearchCollapse> proofs)
    {
        // Accept only this builder's original shared proof epoch. The replacement is
        // captured here after the complete live graph was checked, never supplied by
        // a caller. A consumed epoch cannot authorize another completion.
        if (proofs.Count == 0 || proofs.Any(p => !ReferenceEquals(p._function, function) ||
                !ReferenceEquals(p._epoch, captured)) || !captured.UnchangedExceptNextId(function) ||
            TypedInterfaceIntegerSnapshot.Epoch.Capture(function) is not { } completed)
            return false;
        foreach (TypedInterfaceSearchCollapse proof in proofs)
            proof._epoch = completed;
        return true;
    }

    private sealed record Plan(TypedInterfaceSearchCollapse Proof, Block Join, HashSet<Block> Region,
        HashSet<Node> RemoveFromStart, HashSet<Node> RemoveFromJoin,
        Dictionary<Node, Node> PhiReplacements, Node[] Inputs, ArgSlot[] Slots,
        ExceptionScalarState.InterfaceSearchTransfer ExceptionTransfer,
        ExceptionScalarState.CallInfoProjection CallProjection,
        TypedInterfaceIntegerSnapshot.Epoch? ExceptionPrepareEpoch);

    internal static int Fold(Function function, IEnumerable<TypedInterfaceSearchCollapse> captures,
        KlassLayout layout, Func<ulong, HelperKind> kind, Action<ulong>? note = null)
    {
        TypedInterfaceSearchCollapse[] proofs = captures.ToArray();
        // The builder captured one epoch for its whole IR. Check all before the first mutation.
        var epochs = proofs.Select(p => p._epoch).Distinct().Where(e => e.Unchanged(function)).ToHashSet();
        var occupied = new HashSet<Block>();
        int changed = 0;
        foreach (TypedInterfaceSearchCollapse proof in proofs)
        {
            if (!epochs.Contains(proof._epoch))
            {
                InterfaceSearchCollapseDiagnostic.Record(function, proof._call, "fold", "epoch",
                    proof._search, proof._abi, epoch: proof._epoch);
                continue;
            }
            if (proof.MakePlan(function, layout, kind) is not { } plan) continue;
            if (plan.Region.Append(proof._search.Start).Append(plan.Join).Any(occupied.Contains))
            {
                InterfaceSearchCollapseDiagnostic.Record(function, proof._call, "fold", "occupied-region",
                    proof._search, proof._abi);
                continue;
            }
            if (!Apply(function, plan))
            {
                InterfaceSearchCollapseDiagnostic.Record(function, proof._call, "fold", "exception-transfer-commit",
                    proof._search, proof._abi);
                continue;
            }
            occupied.UnionWith(plan.Region); occupied.Add(proof._search.Start); occupied.Add(plan.Join);
            note?.Invoke(proof._call.Addr);
            changed++;
        }
        return changed;
    }

    private Plan? MakePlan(Function function, KlassLayout layout, Func<ulong, HelperKind> kind)
    {
        Plan? Refused(string gate, Node? witness = null)
        {
            InterfaceSearchCollapseDiagnostic.Record(function, _call, "plan", gate, _search, _abi, witness);
            return null;
        }
        if (!ReferenceEquals(function, _function)) return Refused("function-identity");
        if (!_stillSelected()) return Refused("selected-call");
        if (!_binding.Unchanged()) return Refused("binding");
        if (!_abi.Params.SequenceEqual(_parameters) || _abi.Return != _return ||
            !ReferenceEquals(_abi.ReturnType, _returnType) || _abi.ReturnSize != _returnSize ||
            _abi.ReturnCount != _returnCount) return Refused("abi-changed");
        if (RetainedInterfaceSearchProof.Find(_call, layout, kind, function) is not { } current || current != _search)
            return Refused("retained-search");
        if (_call.Block is not { } join || _call.Aux is not CallInfo info)
            return Refused("call-shape");
        if (info.Slots.Count != _call.In.Length || info.Slots.Distinct().Count() != info.Slots.Count)
            return Refused("call-input-slots");
        var s = _search;
        var region = new HashSet<Block> { s.Header, s.Latch, s.Fast, s.Lookup.Block! };
        if (!ReferenceEquals(s.Preheader, s.Start)) region.Add(s.Preheader);
        if (region.Contains(s.Start) || region.Contains(join)) return Refused("region-overlaps-ends");
        if (region.Any(b => !function.Blocks.Contains(b) || b.Scope != join.Scope ||
                b.Preds.Any(p => !region.Contains(p) && !ReferenceEquals(p, s.Start)) ||
                b.Succs.Any(p => !region.Contains(p) && !ReferenceEquals(p, join))))
            return Refused("region-cfg-or-scope");
        if (!PreservesExceptionEntries(function, region, join.Scope)) return Refused("exception-entries");
        var cfg = new Cfg(function);
        int first = s.Start.Nodes.IndexOf(s.Klass), stop = join.Nodes.IndexOf(_call);
        if (first < 0 || stop < 0) return Refused("node-positions");
        if (!cfg.Dominates(s.Start, join)) return Refused("start-dominance");

        bool AvailableBeforeSearch(Node n)
        {
            if (n.Dead) return false;
            if (n.Op is Op.Const or Op.Param or Op.Undef) return true;
            if (n.Block is not { } block || region.Contains(block) || ReferenceEquals(block, join)) return false;
            if (ReferenceEquals(block, s.Start))
                return block.Phis.Contains(n) || block.Nodes.IndexOf(n) is var at && at >= 0 && at < first;
            return function.Blocks.Contains(block) && cfg.Dominates(block, s.Start);
        }

        var retainedStart = new HashSet<Node>();
        var retainedFrameLoads = new HashSet<Node>();
        var retainedPrefixReads = new HashSet<Node>();
        bool guardedReceiver = _prefixControlFlowCaptured && _prefixControlFlowComplete?.Invoke() == true &&
            (ReceiverGuardedBeforeSearch(function, s, join, region, cfg) ||
                _normalReturns.Any(w => w.Proves(function, s, join, region, cfg)));
        bool KeepPrefixRead(Node load) => RetainGuardedPrefixRead(function, s, load, guardedReceiver,
            AvailableBeforeSearch, retainedStart, retainedPrefixReads) ||
            RetainOwnedPrefixRead(function, s, load, join, region, cfg,
                AvailableBeforeSearch, retainedStart, retainedPrefixReads);
        var frameArguments = _frameArguments.Where(p => p.Unchanged()).ToDictionary(p => p.Load);
        bool AvailableArgument(Node node, HashSet<Node> active)
        {
            if (AvailableBeforeSearch(node)) return true;
            if (node.Dead || active.Count >= 32 || !active.Add(node)) return false;
            try
            {
                int at = node.Block?.Nodes.IndexOf(node) ?? -1;
                bool inStart = ReferenceEquals(node.Block, s.Start) && at >= first &&
                    at < s.Start.Nodes.Count - 1;
                bool inJoin = ReferenceEquals(node.Block, join) && at >= 0 && at < stop;
                if (ReferenceEquals(node.Block, join) && node.Op == Op.Phi &&
                    join.Phis.Contains(node) && node.In.Length == join.Preds.Count && node.In.Length == 2 &&
                    ReferenceEquals(node.In[0], node.In[1]) && AvailableBeforeSearch(node.In[0]))
                    return true;
                if (!inStart && !inJoin) return false;
                if (InterfaceRegisterParameters.TotalFloatingNode(node) &&
                    node.In.All(input => (!ReferenceEquals(input.Block, node.Block) ||
                        input.Op == Op.Const || node.Block!.Phis.Contains(input) ||
                        node.Block.Nodes.IndexOf(input) < at) && AvailableArgument(input, active)))
                {
                    if (inStart) retainedStart.Add(node);
                    return true;
                }
                // Native sign/zero extension and truncation cannot throw. Keep these exact
                // nodes at their original positions, along with the original value they read.
                if (node is { Op: Op.ZExt or Op.SExt or Op.Trunc, Aux: null, In.Length: 1 } &&
                    node.Type.IsInt() && node.In[0].Type.IsInt() &&
                    (node.Op == Op.Trunc ? node.Type.Bytes() < node.In[0].Type.Bytes()
                        : node.Type.Bytes() > node.In[0].Type.Bytes()) &&
                    (!ReferenceEquals(node.In[0].Block, node.Block) || node.In[0].Op == Op.Const ||
                        node.Block!.Nodes.IndexOf(node.In[0]) < at) && AvailableArgument(node.In[0], active))
                {
                    if (inStart) retainedStart.Add(node);
                    return true;
                }
                if (!inStart) return false;
                if (KeepPrefixRead(node)) return true;
                if (RetainProtectedFieldArgument(node, s, join, region, cfg, AvailableBeforeSearch,
                        retainedStart, retainedPrefixReads)) return true;
                if (!frameArguments.TryGetValue(node, out TypedInterfaceFrameArgument? frame)) return false;
                foreach (Node address in frame.AddressNodes)
                {
                    if (AvailableBeforeSearch(address)) continue;
                    int position = s.Start.Nodes.IndexOf(address);
                    if (!ReferenceEquals(address.Block, s.Start) || position < first || position >= at) return false;
                }
                retainedStart.UnionWith(frame.AddressNodes.Where(n => ReferenceEquals(n.Block, s.Start)));
                retainedStart.Add(node); retainedFrameLoads.Add(node);
                return true;
            }
            finally { active.Remove(node); }
        }

        // Actual arguments keep their original evaluation. A bound scalar read from a typed
        // private frame may sit after the class read: its original load and integer conversions
        // stay in place, and cannot introduce an exception before managed dispatch. The hidden descriptor and
        // code pointer are the search's only outputs consumed by the invocation. Unknown-call capture
        // inputs have already passed the builder's no-deferred-producer proof; keeping only
        // exact ABI slots must never discard an argument or reevaluate its original producer.
        var required = _parameters.SelectMany(InterfaceRegisterParameters.Slots).ToHashSet();
        var inputs = new List<Node>(); var slots = new List<ArgSlot>();
        for (int i = 0; i < _call.In.Length; i++)
            if (info.Slots[i].Kind == ArgSlotKind.Target || required.Contains(info.Slots[i]))
            { inputs.Add(_call.In[i]); slots.Add(info.Slots[i]); }
        if (slots.Count != required.Count + 1 || required.Any(slot => !slots.Contains(slot)) ||
            slots[0].Kind != ArgSlotKind.Target) return Refused("required-slots");
        AbiParam[] descriptors = _parameters.Where(p => p.Role == ParamRole.MethodInfo).ToArray();
        if (descriptors.Length != 1) return Refused("descriptor-count");
        Node? descriptor = RetainedInterfaceSearchProof.Argument(_call, descriptors[0].Position);
        if (descriptor == null) return Refused("descriptor-missing");
        if (!RetainedInterfaceSearchProof.MethodInfo(descriptor, s.Entry))
            return Refused("descriptor-shape", descriptor);
        if (!ReferenceEquals(descriptor.Block, join)) return Refused("descriptor-block", descriptor);
        foreach (AbiParam p in _parameters)
        {
            if (p.Role == ParamRole.MethodInfo) continue;
            foreach (ArgSlot slot in InterfaceRegisterParameters.Slots(p))
            {
                if (InterfaceRegisterParameters.Input(_call, slot) is not { } value)
                    return Refused("argument-missing");
                if (!AvailableArgument(value, [])) return Refused("argument-unavailable", value);
            }
        }

        var usesByValue = DeadCode.Uses(function);
        var retainedInputs = inputs.ToHashSet();
        var discardedStack = DiscardedStackCaptures(function, _call, retainedInputs, usesByValue);

        // Only the independently matched class/count/table/key/offset loads are compiler
        // metadata reads. Proved private-frame or guarded Start reads remain in place. Every other
        // extra native load may fault or be user data even when its result is unused.
        // Exact lifter-created, unused stack captures are separately proved synthetic.
        var reads = new HashSet<Node> { s.Klass, s.CountLoad, s.Table, s.Key, s.Offset,
            s.FunctionPointer, descriptor };
        reads.UnionWith(retainedFrameLoads);
        reads.UnionWith(retainedPrefixReads);
        reads.UnionWith(discardedStack);
        // A removed lookup cannot be re-matched by Find later. Keep its exact
        // target and the current helper role as part of the persistent transfer
        // contract; that role remains effectful and is never a no-throw claim.
        ulong lookupTarget = ((CallInfo)s.Lookup.Aux!).Target;
        bool TransferContractCurrent() => ExceptionContractCurrent() &&
            s.Lookup.Aux is CallInfo lookupInfo && lookupInfo.Target == lookupTarget &&
            kind(lookupTarget) == HelperKind.InterfaceInvokeDataEntry;
        var exceptionTransfer = ExceptionScalarState.InterfaceSearchTransfer.Prepare(function, s.Lookup, _call,
            TransferContractCurrent);
        if (exceptionTransfer == null) return Refused("exception-capture-transfer");
        IEnumerable<Node> inspected = region.SelectMany(b => b.Nodes).Concat(s.Start.Nodes.Skip(first))
            .Concat(join.Nodes.Take(stop));
        foreach (Node n in inspected.Where(n => !n.Dead))
        {
            if (n.Op == Op.Load && !reads.Contains(n) && !KeepPrefixRead(n)) return Refused("extra-read", n);
            if (n.Op == Op.Store && !exceptionTransfer.AllowsStore(n) ||
                n.Op is Op.TailCall or Op.Return or Op.Switch or Op.Unreachable ||
                n.Op == Op.Call && !ReferenceEquals(n, s.Lookup)) return Refused("extra-effect", n);
        }

        // The bound ABI, not Call versus TailCall, decides which physical captures are
        // unobserved. Every unequal join Phi must have only direct discarded uses or
        // one exact I32-to-I64 zero extension consumed solely by discarded slots.
        // A dead or unlisted Phi claiming this join cannot bypass the live-Phi proof
        // and leave a dangling wrapper. Inspect live uses, including the call itself.
        foreach (Node phi in usesByValue.Keys.Where(p => p.Op == Op.Phi && ReferenceEquals(p.Block, join)))
            if (phi.Dead || !join.Phis.Contains(phi)) return Refused("join-phi", phi);
        // Region CFG/scope and exception-entry identities were verified above;
        // the captured epoch also freezes their original nodes, edges and metadata.
        // Protected capture Phis additionally require complete original/current
        // control flow and the same Start/Join scope. No value is substituted.
        bool protectedCaptureScope = join.Scope >= 0 && s.Start.Scope == join.Scope &&
            _prefixControlFlowCaptured && _prefixControlFlowComplete?.Invoke() == true;
        var replacements = new Dictionary<Node, Node>();
        var discardedPhis = new HashSet<Node>();
        var removedJoin = new HashSet<Node>(discardedStack);
        foreach (Node phi in join.Phis.Where(p => !p.Dead))
        {
            if (ReferenceEquals(phi, s.Entry)) continue;
            if (DiscardedCapturePhi(function, join, _call, retainedInputs, usesByValue, phi, removedJoin, protectedCaptureScope))
            { discardedPhis.Add(phi); continue; }
            // Every other join value still has to agree by exact Node identity.
            if (phi.In.Length != 2 || !ReferenceEquals(phi.In[0], phi.In[1]) ||
                ReferenceEquals(phi, phi.In[0]) || !AvailableBeforeSearch(phi.In[0])) return Refused("join-phi", phi);
            replacements.Add(phi, phi.In[0]);
        }
        var removedStart = s.Start.Nodes.Skip(first).Where(n => !n.Dead &&
            !ReferenceEquals(n, s.Start.Terminator) && !ReferenceEquals(n, s.Interface) && !retainedStart.Contains(n) &&
            n.Op is not (Op.Const or Op.Param or Op.SlotValue or Op.Undef)).ToHashSet();
        var removed = region.SelectMany(b => b.Phis.Concat(b.Nodes)).ToHashSet();
        removed.UnionWith(removedStart);
        removed.UnionWith(discardedPhis);
        removed.UnionWith(removedJoin);
        // The interface metadata identity must remain available independently of the search.
        if (removed.Contains(s.Interface) || removed.Contains(s.Receiver) ||
            s.Interface.Block is { } owner && region.Contains(owner)) return Refused("metadata-availability", s.Interface);

        Node descriptorAddress = descriptor.In[0];
        var entryUsers = new HashSet<Node> { s.FunctionPointer, descriptorAddress };
        var descriptorAddressUsers = new HashSet<Node> { descriptor };
        foreach (Block b in function.Blocks)
        {
            if (region.Contains(b)) continue;
            foreach (Node n in b.Phis.Concat(b.Nodes).Where(n => !n.Dead))
            {
                if (removedStart.Contains(n) || ReferenceEquals(n, s.Start.Terminator) ||
                    ReferenceEquals(n, s.Entry) || replacements.ContainsKey(n) || discardedPhis.Contains(n) ||
                    removedJoin.Contains(n)) continue;
                Node[] uses = ReferenceEquals(n, _call) ? inputs.ToArray() : n.In;
                foreach (Node value in uses)
                {
                    if (removed.Contains(value)) return Refused("removed-value-use", value);
                    if (ReferenceEquals(value, s.Entry) && !entryUsers.Contains(n)) return Refused("entry-escape", value);
                    if (ReferenceEquals(value, descriptorAddress) && !descriptorAddressUsers.Contains(n))
                        return Refused("descriptor-address-escape", value);
                    if ((ReferenceEquals(value, s.FunctionPointer) || ReferenceEquals(value, descriptor)) &&
                        !ReferenceEquals(n, _call)) return Refused("dispatch-metadata-escape", value);
                }
            }
        }
        // A replaced join phi may not hide a native result through a passthrough chain.
        if (replacements.Values.Any(removed.Contains)) return Refused("replaced-phi-native-source");
        Node[] keptInputs = inputs.ToArray();
        if ((discardedPhis.Count != 0 || discardedStack.Count != 0 || retainedPrefixReads.Count != 0) &&
            !PreservesCaptureProducers(function, s, _call, region, removedStart, removedJoin,
                discardedPhis, discardedStack, retainedPrefixReads, replacements, keptInputs, out Node? lostProducer))
            return Refused("capture-producer", lostProducer);
        Node[] finalInputs = keptInputs.Select(input => replacements.GetValueOrDefault(input, input)).ToArray();
        var callProjection = ExceptionScalarState.CallInfoProjection.Prepare(function, _call,
            finalInputs, slots, replacements);
        if (callProjection == null) return Refused("exception-call-projection");
        var exceptionPrepareEpoch = exceptionTransfer.HasCaptures ? TypedInterfaceIntegerSnapshot.Epoch.Capture(function) : null;
        if (exceptionTransfer.HasCaptures && exceptionPrepareEpoch == null) return Refused("exception-prepare-epoch");
        InterfaceSearchCollapseDiagnostic.Record(function, _call, "plan", "accepted", _search, _abi);
        return new(this, join, region, removedStart, removedJoin, replacements, finalInputs, slots.ToArray(),
            exceptionTransfer, callProjection, exceptionPrepareEpoch);
    }

    private static bool PreservesExceptionEntries(Function function, HashSet<Block> removed, int scope)
    {
        // IR exception regions store only Index/Outer/Funclet. Their actual entry and handler
        // are the TryEntry gate's successors; HIR rebuilds its block references from those
        // surviving edges. Never erase a gate or either entry, even in an inconsistent CFG
        // whose predecessor lists did not expose that exceptional entry to the shape proof.
        var gates = function.TryGates().ToArray();
        if (gates.Any(g => removed.Contains(g.Gate) || g.Gate.Succs.Any(removed.Contains))) return false;
        var seen = new HashSet<int>();
        while (scope >= 0)
        {
            int index = scope >> 1;
            if (index >= function.TryRegions.Count || !seen.Add(index)) return false;
            TryRegionInfo region = function.TryRegions[index];
            var owners = gates.Where(g => g.Region == index).ToArray();
            if (region.Index != index || region.Funclet == 0 || owners.Length != 1 ||
                owners[0].Gate.Scope != region.Outer ||
                owners[0].Gate.Succs[0].Scope != 2 * index + 1 ||
                owners[0].Gate.Succs[1].Scope != 2 * index) return false;
            scope = region.Outer;
        }
        return scope == -1;
    }

    private static bool Apply(Function function, Plan plan)
    {
        var p = plan.Proof; var s = p._search; Block join = plan.Join;
        if (plan.ExceptionPrepareEpoch is { } prepared && !prepared.Unchanged(function)) return false;
        var rollback = new ExceptionSearchRollback(function);
        bool committed = false, projected = false;
        try
        {
        var finalInfo = new CallInfo { Target = 0, Indirect = true, NoReturn = false, Slots = plan.Slots.ToList() };
        if (!plan.CallProjection.TryApply(finalInfo)) return false;
        projected = true;
        Node slot = function.NewNode(Op.Const, VT.I64, join); slot.Imm = s.Slot; slot.Addr = p._call.Addr;
        Node entry = function.NewNode(Op.Idiom, VT.I64, join, s.Receiver, s.Interface, slot);
        entry.Imm = (long)IdiomKind.InterfaceEntry; entry.Addr = p._call.Addr;
        var replacements = new Dictionary<Node, Node>(plan.PhiReplacements) { [s.Entry] = entry };
        foreach (Block b in function.Blocks)
            if (!plan.Region.Contains(b))
                foreach (Node n in b.Phis.Concat(b.Nodes))
                    for (int i = 0; i < n.In.Length; i++)
                        if (replacements.TryGetValue(n.In[i], out Node? replacement)) n.In[i] = replacement;
        foreach (Node phi in join.Phis) phi.Dead = true;
        join.Phis.Clear();
        // Do not leave a live wrapper referring to a removed Phi until a later DCE.
        foreach (Node node in plan.RemoveFromJoin) node.Dead = true;
        join.Nodes.RemoveAll(plan.RemoveFromJoin.Contains);
        join.Nodes.Insert(0, slot); join.Nodes.Insert(1, entry);
        foreach (Node n in plan.RemoveFromStart) n.Dead = true;
        s.Start.Nodes.RemoveAll(plan.RemoveFromStart.Contains);
        Node terminator = s.Start.Terminator!;
        terminator.Op = Op.Jump; terminator.In = []; terminator.Aux = null; terminator.Imm = 0;
        s.Start.Succs.Clear(); s.Start.Succs.Add(join);
        join.Preds.Clear(); join.Preds.Add(s.Start);
        function.Blocks.RemoveAll(plan.Region.Contains);
        if (plan.ExceptionTransfer.HasCaptures)
        {
            var replacement = new ExceptionSearchReplacement(function, plan, slot, entry, finalInfo);
            if (!plan.ExceptionTransfer.Commit(replacement.Current)) return false;
        }
        committed = true;
        return true;
        }
        finally
        {
            if (!committed)
            {
                rollback.Restore();
                if (projected) plan.CallProjection.Rollback();
            }
        }
    }
}
