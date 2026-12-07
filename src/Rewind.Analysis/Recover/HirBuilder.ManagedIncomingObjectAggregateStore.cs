using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using ObjectStoreProof = Rewind.Analysis.Recover.ManagedObjectAggregateStoreBarrierProof;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // Call-time proof of an already retained two-register argument store. The
    // existing object-aggregate rule proves call results; entry parameters have
    // no call-result projection and must retain their own AAPCS64 identity.
    private bool CanElideManagedIncomingObjectAggregateStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (_ptr != 8 || _header != 16 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !_building || _peeking != 0 ||
            !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            !ReferenceEquals(_node, call) || !ReferenceEquals(_block, call.Block) ||
            call is not { Op: Op.Call or Op.TailCall, Type: VT.None, Dead: false,
                Addr: > 0, Block: { } block, In.Length: 1,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            address == null || !ReferenceEquals(call.In[0], address) ||
            info.Slots.Count != 1 || info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            call.Op == Op.TailCall && !managedVoid ||
            !_hblock.TryGetValue(block, out HBlock? current) || !ReferenceEquals(current, _cur) ||
            current.Scope != block.Scope || !_h.Blocks.Contains(current) ||
            _cur.Statements.LastOrDefault() is not HAssign last ||
            _method.IsStatic || _method.GenericParameters.Length != 0 ||
            _method.DeclaringType.GenericParameters.Length != 0 ||
            _method.Address == 0 || _method.Address != _fn.Address ||
            !_m.Methods.Contains(_method) || !_m.Types.Contains(_method.DeclaringType) ||
            !_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
            !WholeAggregateCallArgumentProof.SameAbi(_abi,
                new Aapcs64Abi(_m, _p.Layouts).For(_method, [], []))) return false;

        HField? target = null;
        for (HExpr? candidate = last.Target; candidate is HField field; candidate = field.Object)
            if (field.Object is HArg { Index: -1, Type: { IsValueType: false } ownerType } &&
                field.Type is { } type &&
                ObjectStoreProof.IncomingPairLayout(type, _p.Layouts, _m.Sigs, out int extent, out _) && extent == 16 &&
                ObjectStoreProof.ObjectField(field, ownerType, _p.Layouts, _m.Sigs, out _, out _))
            { target = field; break; }
        HExpr sourceRoot = ObjectStoreProof.UnwrapIdentity(last.Value);
        for (int depth = 0; depth < 12 && sourceRoot is HField { Object: { } parent }; depth++)
            sourceRoot = parent;
        if (target?.Type is not { } aggregate || target.Object is not HArg owner ||
            sourceRoot is not HArg { Index: >= 0 } source || source.Type != aggregate ||
            source.Index >= _method.Parameters.Length || _method.Parameters[source.Index].Type != aggregate ||
            !ObjectStoreProof.IncomingPairLayout(aggregate, _p.Layouts, _m.Sigs, out int size, out var leaves) || size != 16 ||
            !ObjectStoreProof.ObjectField(target, owner.Type!, _p.Layouts, _m.Sigs, out int fieldOffset, out _) ||
            !ObjectAggregateAddressRoot(address, out Node nativeOwner) ||
            !ObjectAggregateOwnerBinding(owner, nativeOwner, owner.Type!) ||
            nativeOwner is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } ||
            !_sem.TryGetValue(nativeOwner, out Sem? ownerSem) || ownerSem is not SVal ownerValue ||
            !ObjectStoreProof.SameStable(ownerValue.Expr, owner)) return false;

        AbiParam[] parameters = _abi.Params.Where(p =>
            p.Role == ParamRole.Argument && p.ArgumentIndex == source.Index).ToArray();
        if (parameters is not [{ Pass: PassKind.IntegerPair, Count: 2, Size: 16 } parameter] ||
            parameter.Type != aggregate || _fn.Regs.IsStackPosition(parameter.Position)) return false;
        int firstRegister = _fn.Regs.IntRegisterOf(parameter.Position);
        if (firstRegister < 1 || firstRegister + 1 >= _fn.Regs.IntArgs.Length) return false;
        var inputs = new Node[2];
        for (int word = 0; word < 2; word++)
        {
            int register = _fn.Regs.IntArgs[firstRegister + word];
            if (!_fn.Params.TryGetValue(register, out Node? input) ||
                input is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } ||
                input.Imm != register || !_sem.TryGetValue(input, out Sem? meaning) ||
                meaning is not SParts { Size: 8 } parts) return false;
            var wordLeaves = leaves.Where(l => word * 8 <= l.Offset && l.Offset + l.Size <= word * 8 + 8).ToArray();
            if (parts.Parts.Count != wordLeaves.Length) return false;
            var seen = new HashSet<int>();
            foreach (Part part in parts.Parts)
            {
                if (!ObjectStoreProof.FieldPath(ObjectStoreProof.UnwrapIdentity(part.Value), source,
                        _p.Layouts, _m.Sigs, out FieldDef[] path)) return false;
                int index = Array.FindIndex(wordLeaves, leaf => leaf.Path.SequenceEqual(path));
                if (index < 0 || !seen.Add(index) || part.Offset != wordLeaves[index].Offset - word * 8 ||
                    part.Size != wordLeaves[index].Size || part.Value.Type != wordLeaves[index].Type) return false;
            }
            inputs[word] = input;
        }

        int markPosition = block.Nodes.IndexOf(call);
        if (markPosition < 0) return false;
        var stores = new List<Node>();
        for (int i = markPosition - 1, budget = 0; i >= 0 && budget++ < 64 && stores.Count < 2; i--)
        {
            Node node = block.Nodes[i];
            if (node.Dead || !node.IsEffect) continue;
            if (node is not { Op: Op.Store, Type: VT.None, Aux: null, In.Length: 2, Addr: > 0 } ||
                !ReferenceEquals(node.Block, block)) return false;
            stores.Add(node);
        }
        if (stores.Count != 2) return false;
        stores.Reverse();
        var laneOffsets = new int[2];
        for (int i = 0; i < 2; i++)
        {
            Node store = stores[i];
            if (!ObjectStoreProof.Address(store.In[0], nativeOwner, null, out long at) ||
                at - fieldOffset is not (0 or 8)) return false;
            int offset = (int)(at - fieldOffset);
            if (!ReferenceEquals(store.In[1], inputs[offset / 8])) return false;
            laneOffsets[i] = offset;
        }
        if (laneOffsets.Distinct().Count() != 2 ||
            !ObjectStoreProof.Address(address, nativeOwner, null, out long marked) ||
            !leaves.Any(leaf => leaf.Reference && marked == fieldOffset + leaf.Offset)) return false;
        foreach (Node node in _fn.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            if (node.Op == Op.Proj && node.In.Length == 1 && ReferenceEquals(node.In[0], call) && IsUsed(node))
                return false;

        // The source is the entry value, not a later mutation or an escaped
        // byref view of that managed parameter. Reject either rather than move
        // a snapshot or create a new argument value.
        bool unsafeSource = false;
        bool IsSource(HExpr expression)
        {
            HExpr root = ObjectStoreProof.UnwrapIdentity(expression);
            for (int depth = 0; depth < 12 && root is HField { Object: { } parent }; depth++) root = parent;
            return ObjectStoreProof.SameStable(root, source);
        }
        foreach (HStmt statement in _h.Blocks.SelectMany(b => b.Statements))
        {
            if (statement is HAssign write && IsSource(write.Target)) unsafeSource = true;
            FinallyFolding.Visit(statement, e =>
            {
                if (e is HAddressOf location && IsSource(location.Target)) unsafeSource = true;
            });
        }
        if (unsafeSource) return false;

        if (ObjectStoreProof.SameLocation(last.Target, target) && ObjectStoreProof.SameStable(last.Value, source))
        {
            if (last.Target.Type != aggregate || last.Value.Type != aggregate ||
                last.Address != stores[^1].Addr) return false;
        }
        else
        {
            if (_cur.Statements.Count < leaves.Length) return false;
            HAssign[] writes = _cur.Statements.TakeLast(leaves.Length).OfType<HAssign>().ToArray();
            if (writes.Length != leaves.Length) return false;
            var written = new HashSet<int>();
            int previousLane = -1;
            foreach (HAssign write in writes)
            {
                if (!ObjectStoreProof.FieldPath(write.Target, target, _p.Layouts, _m.Sigs, out FieldDef[] to) ||
                    !ObjectStoreProof.FieldPath(ObjectStoreProof.UnwrapIdentity(write.Value), source,
                        _p.Layouts, _m.Sigs, out FieldDef[] from) || !to.SequenceEqual(from)) return false;
                int index = Array.FindIndex(leaves, leaf => leaf.Path.SequenceEqual(to));
                if (index < 0 || !written.Add(index)) return false;
                var leaf = leaves[index];
                int lane = Array.FindIndex(laneOffsets, offset => offset <= leaf.Offset && leaf.Offset + leaf.Size <= offset + 8);
                if (lane < previousLane || lane < 0 || write.Address != stores[lane].Addr ||
                    write.Target.Type != leaf.Type || write.Value.Type != leaf.Type) return false;
                previousLane = lane;
            }
            if (written.Count != leaves.Length) return false;

            // Every retained leaf now matches the same original argument and
            // both native stores. Keep the managed operation as a whole value
            // copy; exposing private/initonly leaves would change its contract.
            // Only this proven suffix changes, after any original base call.
            int first = _cur.Statements.Count - writes.Length;
            _cur.Statements[first] = new HAssign(target, source) { Address = stores[^1].Addr };
            _cur.Statements.RemoveRange(first + 1, writes.Length - 1);
        }
        _h.Notes.Add($"object aggregate store barrier (original incoming integer pair, {aggregate.DisplayName}): 0x{call.Addr:X}");
        return true;
    }
}
