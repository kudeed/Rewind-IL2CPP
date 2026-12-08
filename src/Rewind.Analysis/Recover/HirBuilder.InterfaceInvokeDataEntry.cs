using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private readonly HashSet<Node> _directInterfaceEntryTargets = [];
    private readonly HashSet<Node> _directInterfaceEntryDescriptors = [];

    private sealed record DirectInterfaceEntryPair(Node Result, Node TargetLoad, Node MethodInfoLoad,
        Node Dispatch, TypeSig Interface, int Slot, ClosedInterfaceDispatchContract Binding);

    private bool TryEmitDirectInterfaceEntryLookup(Node call, HelperInfo helper, bool tail)
    {
        // A tail transfer has no in-method result pair; keep its existing retention path.
        if (tail) return false;
        Node? a0 = IntAt(call, 0), a1 = IntAt(call, 1), a2 = IntAt(call, 2);
        if (!TryDescribeDirectInterfaceEntryPair(call, helper, a0, a1, a2, out DirectInterfaceEntryPair? pair) || pair == null)
            return false;

        HExpr retained = new HOpaque("InterfaceInvokeDataEntry", [Value(a0!), Value(a2!)]) { Type = _long };
        FinishCall(call, retained, ReturnKind.Integer, _long, tail);
        // FinishCall materializes this opaque producer before its semantic result is
        // typed. Keep the actual pair reads rooted in that one native result; an
        // HEval of SVTable would become a pure HMethodPointer and be discarded.
        // The proved interval contains only these reads and exact pure address nodes.
        HExpr nativeResult = Value(pair.Result);
        foreach (Node read in new[] { pair.TargetLoad, pair.MethodInfoLoad }.OrderBy(n => n.Block!.Nodes.IndexOf(n)))
        {
            HExpr address = ReferenceEquals(read, pair.TargetLoad) ? nativeResult :
                new HBinary(HBinaryOp.Add, nativeResult, new HConst(8L, _long)) { Type = _long };
            Emit(new HEval(new HOpaque("load8", address) { Type = _long }), read.Addr);
        }
        _sem[pair.Result] = new SInterfaceEntry(a0!, pair.Interface, pair.Slot);
        _directInterfaceEntryTargets.Add(pair.TargetLoad);
        _directInterfaceEntryDescriptors.Add(pair.MethodInfoLoad);
        _h.RetainedEffectfulNativeCalls.Add(new NativeCallObservation(call.Addr,
            ((CallInfo)call.Aux!).Target, tail, helper.NoReturn));
        Problem($"known effectful InterfaceInvokeDataEntry at 0x{((CallInfo)call.Aux!).Target:X} retained; direct result pair typed, native lookup effect remains");
        _h.Notes.Add($"direct interface invoke-data pair at 0x{call.Addr:X}: {pair.Interface.DisplayName} slot {pair.Slot}; helper effect retained");
        return true;
    }

    /// <summary>
    /// Proves the exact direct helper-result pair shape. This only gives the two loads
    /// SInterfaceEntry meaning; the native helper remains an opaque effect and blocks
    /// whole-method acceptance until its caller-level effects are separately accounted for.
    /// </summary>
    private bool TryEmitDirectInterfaceEntryDispatch(Node call, bool tail, Node targetNode, SVTable entry)
    {
        if (!_directInterfaceEntryTargets.Contains(targetNode) || entry.Interface is not { } iface ||
            DispatchOperandType(entry.Object) is not { } receiverType ||
            !ClosedInterfaceDispatchContract.IsClosedInterface(_m, iface)) return false;
        ClosedInterfaceDispatchContract? binding = ClosedInterfaceDispatchContract.Select(_m, iface, receiverType, entry.Slot);
        if (binding == null || !binding.Unchanged()) return false;
        MethodDef method = binding.Method;
        MethodAbi abi = _p.Abi.For(method, binding.ClassArguments, []);
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            abi.This is not { Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 } ||
            abi.Params.Count(p => p.Role == ParamRole.MethodInfo) != 1 || !binding.MatchesAbi(method, abi)) return false;
        AbiParam methodInfo = abi.Params.Single(p => p.Role == ParamRole.MethodInfo);
        if (IntAt(call, abi.This.Position) != entry.Object || IntAt(call, methodInfo.Position) is not { } descriptor ||
            Peek(descriptor) is not SVTable { MethodInfo: true, Interface: { } descriptorInterface } descriptorEntry ||
            !_directInterfaceEntryDescriptors.Contains(descriptor) || !ReferenceEquals(descriptorInterface, iface) ||
            !ReferenceEquals(descriptorEntry.Object, entry.Object) || descriptorEntry.Slot != entry.Slot) return false;

        // The lookup emitter already retained both native pair reads in their proved order.
        int problemsBefore = _h.Problems.Count;
        BuildCall(call, method, binding.ClassArguments, [], isVirtual: true, tail, null,
            skipFirst: false, receiverOverride: entry.Object);
        _h.Notes.Add($"direct interface invoke-data call at 0x{call.Addr:X}: {iface.DisplayName} slot {entry.Slot}; original lookup effect retained" +
            (_h.Problems.Count == problemsBefore ? "" : "; invocation has separate argument/return gaps"));
        return true;
    }

    private bool TryDescribeDirectInterfaceEntryPair(Node helperCall, HelperInfo helper,
        Node? receiver, Node? interfaceNode, Node? slotNode, out DirectInterfaceEntryPair? proof)
    {
        proof = null;
        if (helper.Kind != HelperKind.InterfaceInvokeDataEntry || helper.IntArgs != 3 ||
            !helper.ReturnsValue || helper.NoReturn || helperCall.Op != Op.Call ||
            helperCall.Aux is not CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } helperInfo ||
            helperInfo.Slots.Count != 3 || helperInfo.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            helperInfo.Slots[1] != new ArgSlot(ArgSlotKind.IntReg, 1) ||
            helperInfo.Slots[2] != new ArgSlot(ArgSlotKind.IntReg, 2) ||
            receiver == null || interfaceNode == null || slotNode is not { IsConst: true } ||
            slotNode.UImm >= ushort.MaxValue || EvalKlass(interfaceNode) is not { } iface ||
            !ClosedInterfaceDispatchContract.IsClosedInterface(_m, iface)) return false;

        TypeSig? receiverType = DispatchOperandType(receiver);
        if (receiverType == null) return false;
        int slot = (int)slotNode.UImm;
        ClosedInterfaceDispatchContract? binding = ClosedInterfaceDispatchContract.Select(_m, iface, receiverType, slot);
        if (binding == null || !binding.Unchanged() || binding.Method.IsStatic ||
            binding.Method.GenericParameters.Length != 0 || !binding.Method.HasSlot || binding.Method.Slot != slot)
            return false;
        MethodAbi abi = _p.Abi.For(binding.Method, binding.ClassArguments, []);
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || abi.This is not { Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 } ||
            abi.Params.Count(p => p.Role == ParamRole.MethodInfo) != 1 ||
            abi.Return is not (ReturnKind.Void or ReturnKind.Integer or ReturnKind.StructInRegisterPair or
                ReturnKind.Float or ReturnKind.Double)) return false;
        if (!binding.MatchesAbi(binding.Method, abi)) return false;

        Dictionary<int, Node> projections = Projections(helperCall);
        if (!projections.TryGetValue(CallResult.IntReturn, out Node? result) || !IsUsed(result) ||
            result is not { Op: Op.Proj, Type: VT.I64, Aux: null, In.Length: 1 } ||
            !ReferenceEquals(result.In[0], helperCall) ||
            projections.Any(p => p.Key != CallResult.IntReturn && IsUsed(p.Value))) return false;

        static bool AddressAt(Node load, Node result, long offset, out Node? address)
        {
            address = null;
            if (load is not { Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 }) return false;
            Node source = load.In[0];
            if (offset == 0 && ReferenceEquals(source, result)) return true;
            if (source is not { Op: Op.Add, Type: VT.I64, Aux: null, In.Length: 2 }) return false;
            for (int i = 0; i < 2; i++)
                if (ReferenceEquals(source.In[i], result) && source.In[1 - i] is { IsConst: true, Aux: null, In.Length: 0 } c &&
                    c.Type is (VT.I32 or VT.I64) && c.Imm == offset)
                { address = source; return true; }
            return false;
        }
        var all = _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)).Where(n => !n.Dead).ToArray();
        Node[] targetLoads = all.Where(n => AddressAt(n, result, 0, out _)).ToArray();
        Node[] infoLoads = all.Where(n => AddressAt(n, result, 8, out _)).ToArray();
        if (targetLoads.Length != 1 || infoLoads.Length != 1) return false;
        Node targetLoad = targetLoads[0], infoLoad = infoLoads[0];
        AddressAt(targetLoad, result, 0, out Node? targetAddress);
        AddressAt(infoLoad, result, 8, out Node? infoAddress);
        Node[] resultUsers = all.Where(n => n.In.Any(input => ReferenceEquals(input, result))).ToArray();
        Node[] expectedResultUsers = targetAddress == null ? [targetLoad, infoAddress!] : [targetAddress, infoAddress!];
        if (resultUsers.Length != expectedResultUsers.Length || expectedResultUsers.Any(n => !resultUsers.Contains(n))) return false;
        if (targetAddress != null)
        {
            Node[] addressUsers = Users(targetAddress);
            if (addressUsers.Length != 1 || !ReferenceEquals(addressUsers[0], targetLoad)) return false;
        }
        Node[] infoAddressUsers = Users(infoAddress!);
        if (infoAddressUsers.Length != 1 || !ReferenceEquals(infoAddressUsers[0], infoLoad)) return false;

        Node[] dispatches = all.Where(n => n is { Op: Op.Call, Aux: CallInfo { Indirect: true, Intrinsic: null, NoReturn: false } } &&
            n.In.Length != 0 && ReferenceEquals(n.In[0], targetLoad)).ToArray();
        if (dispatches.Length != 1) return false;
        Node dispatch = dispatches[0];
        CallInfo callInfo = (CallInfo)dispatch.Aux!;
        AbiParam methodInfo = abi.Params.Single(p => p.Role == ParamRole.MethodInfo);
        Node[] targetUsers = Users(targetLoad), infoUsers = Users(infoLoad);
        if (IntAt(dispatch, abi.This!.Position) != receiver || IntAt(dispatch, methodInfo.Position) != infoLoad ||
            callInfo.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 ||
            callInfo.Slots[0] != new ArgSlot(ArgSlotKind.Target, 0) ||
            targetUsers.Length != 1 || !ReferenceEquals(targetUsers[0], dispatch) ||
            infoUsers.Length != 1 || !ReferenceEquals(infoUsers[0], dispatch))
            return false;

        Block? block = helperCall.Block;
        if (block == null || !ReferenceEquals(result.Block, block) || !ReferenceEquals(targetLoad.Block, block) ||
            !ReferenceEquals(infoLoad.Block, block) || !ReferenceEquals(dispatch.Block, block)) return false;
        int helperAt = block.Nodes.IndexOf(helperCall), resultAt = block.Nodes.IndexOf(result),
            targetAt = block.Nodes.IndexOf(targetLoad), infoAt = block.Nodes.IndexOf(infoLoad), dispatchAt = block.Nodes.IndexOf(dispatch);
        if (helperAt < 0 || resultAt <= helperAt || targetAt <= resultAt || infoAt <= resultAt ||
            dispatchAt <= Math.Max(targetAt, infoAt)) return false;
        bool AddressBeforeLoad(Node? address, int loadAt) => address == null ||
            ReferenceEquals(address.Block, block) && block.Nodes.IndexOf(address) > resultAt &&
            block.Nodes.IndexOf(address) < loadAt;
        if (!AddressBeforeLoad(targetAddress, targetAt) || !AddressBeforeLoad(infoAddress, infoAt)) return false;
        // Hoisting the retained pair reads to the lookup must not cross another
        // memory access, call, atomic/unknown operation or a potentially throwing
        // computation. Only the exact pair and its nonthrowing address leaves fit.
        for (int i = helperAt + 1; i < dispatchAt; i++)
        {
            Node member = block.Nodes[i];
            if (member.Dead) continue;
            if (member.Aux != null) return false;
            if (ReferenceEquals(member, result) || ReferenceEquals(member, targetLoad) || ReferenceEquals(member, infoLoad)) continue;
            if (member is { Op: Op.Const, Type: VT.I32 or VT.I64, In.Length: 0 }) continue;
            if (ReferenceEquals(member, targetAddress) || ReferenceEquals(member, infoAddress)) continue;
            return false;
        }
        proof = new DirectInterfaceEntryPair(result, targetLoad, infoLoad, dispatch, iface, slot, binding);
        return true;

        Node[] Users(Node value) => all.Where(n => !ReferenceEquals(n, value) && n.In.Any(input => ReferenceEquals(input, value))).ToArray();
    }
}
