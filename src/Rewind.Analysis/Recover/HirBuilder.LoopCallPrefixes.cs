using Rewind.Analysis.Abi;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // An entry virtual call can seed a reference value which the same call site transforms on
    // subsequent iterations. Prove both complete code/descriptor protocols and a closed return
    // type induction before asking for an edge split. This supplies no call replacement or cast:
    // after splitting, ordinary call resolution and phi refinement must recover each real call.
    private bool RequestLoopCallPrefixSplit(Node call, Node target)
    {
        if (NoMergedDispatch || _ptr != 8 || _fn.TryRegions.Count != 0 || call.Op != Op.Call ||
            call.Block is not { } block || block.Scope != -1 || block.Preds.Count != 2 ||
            block.Nodes.Count > 64 || !_cfg.IsReachable(block) ||
            target is not { Op: Op.Phi, Type: VT.I64, Aux: null, In.Length: 2 } ||
            !ReferenceEquals(target.Block, block) || !block.Phis.Contains(target) ||
            call.Aux is not CallInfo { Indirect: true, Target: 0, Intrinsic: null, NoReturn: false } info ||
            info.Slots.Count != call.In.Length || info.Slots.Count == 0 ||
            info.Slots[0].Kind != ArgSlotKind.Target || !ReferenceEquals(call.In[0], target) ||
            info.Slots.Count(s => s.Kind == ArgSlotKind.Target) != 1 ||
            info.Slots.Distinct().Count() != info.Slots.Count ||
            !VirtualSplitBlock(block, allowCycle: true, allowLoopHeader: true)) return false;
        int[] back = Enumerable.Range(0, 2).Where(i => _cfg.Dominates(block, block.Preds[i])).ToArray();
        if (back is not [var backEdge]) return false;
        int entryEdge = 1 - backEdge;
        Dictionary<int, Node> projections = Projections(call);
        if (!projections.TryGetValue(CallResult.IntReturn, out Node? returned) ||
            returned is not { Op: Op.Proj, Type: VT.I64, In.Length: 1 } ||
            !ReferenceEquals(returned.In[0], call) || !IsUsed(returned) ||
            projections.Any(p => p.Key != CallResult.IntReturn && IsUsed(p.Value))) return false;

        Node? Way(Node? value, int edge)
        {
            var seen = new HashSet<Node>();
            while (value is { Op: Op.Phi } && ReferenceEquals(value.Block, block))
            {
                if (value.Dead || value.Aux != null || value.In.Length != 2 ||
                    !block.Phis.Contains(value) || !seen.Add(value) || seen.Count > 8) return null;
                value = value.In[edge];
            }
            return value;
        }
        Node? initialCode = Way(target, entryEdge), initialReceiver = Way(IntAt(call, 0), entryEdge);
        if (initialCode == null || initialReceiver == null ||
            Peek(initialCode) is not SVTable { MethodInfo: false, Interface: null } seed ||
            !ReferenceEquals(seed.Object, initialReceiver)) return false;
        TypeSig? receiverType = Peek(initialReceiver) switch { SVal v => v.Type, SNewObject n => n.Type, _ => null };
        receiverType = VirtualReceiverType(initialReceiver, receiverType, initialCode);
        if (receiverType is not { ContainsGenericParameter: false, Definition: { IsValueType: false, IsInterface: false } } ||
            FindVirtual(receiverType, seed.Slot) is not { } first || !Contract(first, out MethodAbi initialAbi) ||
            first.ReturnType is not { ContainsGenericParameter: false, Definition: { IsValueType: false, IsInterface: false } } resultType ||
            !Nameable(resultType) || initialAbi.Params.Where(p => p.Role == ParamRole.MethodInfo).ToArray() is not [var descriptor] ||
            Way(IntAt(call, descriptor.Position), entryEdge) is not { } initialDescriptor ||
            Peek(initialDescriptor) is not SVTable { MethodInfo: true, Interface: null } named ||
            !ReferenceEquals(named.Object, seed.Object) || named.Slot != seed.Slot) return false;

        // The backedge must use this site's actual preceding return, with code and MethodInfo
        // loaded from exactly the same ordinary class pointer. The selected virtual declaration
        // returns that same closed reference type, so every normal iteration preserves the seed.
        if (!ReferenceEquals(Way(IntAt(call, 0), backEdge), returned) ||
            Way(target, backEdge) is not { } nextCode ||
            Way(IntAt(call, descriptor.Position), backEdge) is not { } nextDescriptor ||
            !LoopVirtualPointer(nextCode, returned, out Node? klass, out long offset) ||
            !LoopVirtualPointer(nextDescriptor, returned, out Node? descriptorClass, out long metadataOffset) ||
            !ReferenceEquals(klass, descriptorClass) || metadataOffset != offset + 8 ||
            offset < _p.Klass.VTable || (offset - _p.Klass.VTable) % 16 != 0 ||
            (offset - _p.Klass.VTable) / 16 > ushort.MaxValue ||
            FindVirtual(resultType, checked((int)((offset - _p.Klass.VTable) / 16))) is not { } next ||
            !Contract(next, out MethodAbi nextAbi) || next.ReturnType.Key != resultType.Key ||
            initialAbi.Params.Count != nextAbi.Params.Count ||
            initialAbi.Params.Zip(nextAbi.Params).Any(p => p.First.Role != p.Second.Role ||
                p.First.ArgumentIndex != p.Second.ArgumentIndex || p.First.Position != p.Second.Position ||
                p.First.Pass != p.Second.Pass || p.First.Count != p.Second.Count ||
                p.First.Size != p.Second.Size || p.First.IsDouble != p.Second.IsDouble)) return false;
        HashSet<ArgSlot> required = ProgramAnalysis.SlotsFrom(initialAbi, _fn.Regs).Slots!.ToHashSet();
        if (required.Any(slot => info.Slots.Count(actual => actual == slot) != 1)) return false;

        int extra = (block.Preds.Count - 1) * block.Nodes.Count(n => !n.Dead);
        if (_virtualCallSplitNodes + extra > 256 || !MergedCallPrefixes.Add(call)) return false;
        _virtualCallSplitNodes += extra;
        return true;

        bool Contract(MethodDef method, out MethodAbi abi)
        {
            abi = null!;
            if (method.IsStatic || !method.IsVirtual || method.GenericParameters.Length != 0 ||
                method.DeclaringType.GenericParameters.Length != 0 || method.Parameters.Length != 0 ||
                method.ReturnType.ContainsGenericParameter || !IsReference(method.ReturnType)) return false;
            abi = _p.Abi.For(method, [], []);
            return abi.Known && !abi.UsesFullySharedRuntime && abi.Return == ReturnKind.Integer &&
                abi.ReturnBuffer == null && abi.This is { Position: 0 } &&
                abi.Params.Count == 2 &&
                abi.Params.Count(p => p.Role == ParamRole.MethodInfo) == 1 &&
                abi.Params.All(p => p.Pass == PassKind.Integer && p.Count == 1 && p.Size == _ptr && p.Position is 0 or 1);
        }
    }

    private bool LoopVirtualPointer(Node value, Node returned, out Node? klass, out long offset)
    {
        klass = null;
        offset = 0;
        if (value is not { Op: Op.Load, Type: VT.I64, Aux: null, In: [var address] } ||
            !OrdinaryMetadataPointerLoad(value) || address.Op != Op.Add || address.In.Length != 2) return false;
        Node candidate;
        if (address.In[1].IsConst) { candidate = address.In[0]; offset = IrBuilder.SImm(address.In[1]); }
        else if (address.In[0].IsConst) { candidate = address.In[1]; offset = IrBuilder.SImm(address.In[0]); }
        else return false;
        if (candidate is not { Op: Op.Load, Type: VT.I64, Aux: null, In: [var receiver] } ||
            !ReferenceEquals(receiver, returned) || !OrdinaryMetadataPointerLoad(candidate)) return false;
        klass = candidate;
        return true;
    }
}
