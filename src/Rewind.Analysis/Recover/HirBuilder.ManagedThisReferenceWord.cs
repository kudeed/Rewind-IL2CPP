using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Analysis.Runtime;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    // An original value-type this that contains exactly one reference has the
    // same eight bytes as that reference. ResolveParts normally keeps a whole
    // struct read as "this". A native reference held across a call must instead
    // retain the field value read at that original load, not re-read mutable this.
    private bool TryManagedThisReferenceWord(Node address, int size, out HField field)
    {
        field = null!;
        if (size != 8 || _ptr != 8 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !ReferenceEquals(_fn.Regs, RegisterModel.Arm64) ||
            _method.IsStatic || _method.GenericParameters.Length != 0 ||
            _method.DeclaringType.Sig is not TypeDefSig owner ||
            owner.Definition is not { IsValueType: true, IsEnum: false, IsInterface: false,
                IsByRefLike: false, GenericParameters.Length: 0, BaseType.Definition: { } parent } ||
            parent.ReflectionName != "System.ValueType" ||
            parent.Assembly.Name is not ("mscorlib" or "System.Private.CoreLib") ||
            !_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
            _abi.This is not { Pass: PassKind.Integer, Position: 0, Count: 1, Size: 8 } abiThis ||
            !ReferenceEquals(abiThis.Type, owner) ||
            !_fn.Params.TryGetValue(0, out Node? receiver) ||
            receiver is not { Op: Op.Param, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, Imm: 0 } ||
            !_sem.TryGetValue(receiver, out Sem? meaning) ||
            meaning is not SRef { Location: HArg { Index: -1 } self } original ||
            !ReferenceEquals(original.Type, owner) || !ReferenceEquals(self.Type, owner))
            return false;

        long offset = 0;
        Node root = address;
        for (int depth = 0; !ReferenceEquals(root, receiver); depth++)
        {
            if (depth >= 12 || root is not { Dead: false, Type: VT.I64, Aux: null, In.Length: 2 } ||
                root.Op is not (Op.Add or Op.Sub) ||
                root.In[1] is not { Op: Op.Const, Dead: false, Type: VT.I64, Aux: null, In.Length: 0 } delta)
                return false;
            try { offset = checked(offset + (root.Op == Op.Add ? delta.Imm : checked(-delta.Imm))); }
            catch (OverflowException) { return false; }
            root = root.In[0];
        }
        if (offset != 0 || !ParametricReferenceFieldLayout.CompleteLayout(owner, _p.Layouts, _m.Sigs) ||
            _p.Layouts.Of(owner) is not { Known: true, Size: 8, DataSize: 8, Fields: [var slot] } layout ||
            slot.Offset != 0 || slot.Size != 8 || !ParametricReferenceFieldLayout.Reference(slot.Type) ||
            slot.Type.ContainsGenericParameter || !ReferenceEquals(slot.Field.Type, slot.Type) ||
            slot.Field.IsStatic || slot.Field.IsLiteral || slot.Field.Offset != 16 ||
            !ReferenceEquals(slot.Field.DeclaringType, owner.Definition) ||
            owner.Definition.Fields.Count(f => !f.IsStatic) != 1 ||
            slot.Field.Index < 0 || slot.Field.Index >= _m.Fields.Length ||
            !ReferenceEquals(_m.Fields[slot.Field.Index], slot.Field))
            return false;
        // Do not project from a stale cached layout or ABI.
        var fresh = new LayoutCalculator(_m) { ReuseBaseTailPadding = _p.Layouts.ReuseBaseTailPadding };
        TypeLayout measured = fresh.Of(owner);
        if (!measured.Known || measured.Size != layout.Size || measured.Align != layout.Align ||
            measured.DataSize != layout.DataSize || measured.Fields is not [var current] ||
            !ReferenceEquals(current.Field, slot.Field) || !ReferenceEquals(current.Type, slot.Type) ||
            current.Offset != slot.Offset || current.Size != slot.Size ||
            !WholeAggregateCallArgumentProof.SameAbi(_abi, new Aapcs64Abi(_m, fresh).For(_method, [], [])))
            return false;
        field = new HField { Object = self, Field = slot.Field, DeclaringType = owner, Type = slot.Type };
        return true;
    }

    private bool TryMaterializeManagedThisReferenceWord(Node load)
    {
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, load) ||
            load is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1,
                Addr: > 0, Block: { } block } ||
            !ReferenceEquals(_block, block) || !_hblock.TryGetValue(block, out HBlock? hir) ||
            !ReferenceEquals(_cur, hir) || !_materialize.Contains(load) ||
            _lookedAt.ContainsKey(load) || _refLoads.ContainsKey(load) || _spillLoads.ContainsKey(load) ||
            !TryManagedThisReferenceWord(load.In[0], 8, out HField field) ||
            !ManagedReferenceWordAddressUses(load))
            return false;
        // A signature peek may have cached the whole value-type this. It did not
        // emit a copy. Any other cached value keeps its original interpretation.
        if (_sem.TryGetValue(load, out Sem? cached) &&
            (cached is not SVal { Expr: HArg { Index: -1 } seen } ||
                !ReferenceEquals(seen.Type, field.DeclaringType)))
            return false;

        HVar snapshot = Temp(field.Type, VT.I64);
        var assign = new HAssign(new HLocal(snapshot) { Type = snapshot.Type }, field);
        Emit(assign, load.Addr);
        _fieldTemps[snapshot] = field;
        RecordPointerSnapshotEmission(load, snapshot, assign, looked: false);
        _sem[load] = new SVal(new HLocal(snapshot) { Type = snapshot.Type });
        RecordManagedJoinPhiMaterialization(load, snapshot, assign);
        Release(load);
        return true;
    }

    // The register is used only as an object address, not as a whole aggregate,
    // copied bytes, a phi, an integer, or an unproved call argument.
    private bool ManagedReferenceWordAddressUses(Node root)
    {
        var seen = new HashSet<Node>();
        bool Visit(Node node, int depth)
        {
            if (depth >= 16 || seen.Count >= 128 || !seen.Add(node) ||
                !_uses.TryGetValue(node, out List<Node>? users) || users.Count == 0)
                return false;
            foreach (Node user in users)
            {
                if (user.Dead || user.Block is not { } block || !_fn.Blocks.Contains(block) ||
                    !block.Nodes.Contains(user)) return false;
                if (user is { Op: Op.Load, In.Length: 1 } && ReferenceEquals(user.In[0], node)) continue;
                if (user is { Op: Op.Store, In.Length: 2 } && ReferenceEquals(user.In[0], node) &&
                    !ReferenceEquals(user.In[1], node)) continue;
                if (user.Op is Op.Add or Op.Sub && user is { Type: VT.I64, Aux: null, In.Length: 2 } &&
                    ReferenceEquals(user.In[0], node) &&
                    user.In[1] is { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0 } &&
                    Visit(user, depth + 1)) continue;
                if (user.Op is Op.Call or Op.TailCall && user.In.Length == 1 &&
                    ReferenceEquals(user.In[0], node) &&
                    user.Aux is CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } call &&
                    call.Slots.Count == 1 && call.Slots[0] == new ArgSlot(ArgSlotKind.IntReg, 0) &&
                    _p.Helpers.At(call.Target) is { Kind: HelperKind.WriteBarrier, ManagedStoreBarrierOnly: true })
                    continue;
                return false;
            }
            return true;
        }
        return Visit(root, 0);
    }

    private PLocation ManagedThisReferenceWordStore(Node store, PLocation original)
    {
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, store) ||
            store is not { Op: Op.Store, Type: VT.None, Dead: false, Aux: null, In.Length: 2 } ||
            store.In[1] is not { Type: VT.I64, Dead: false } source ||
            original.Location is not HArg { Index: -1 } self ||
            !TryManagedThisReferenceWord(store.In[0], 8, out HField field) ||
            !ReferenceEquals(original.Type, field.DeclaringType) || !ReferenceEquals(self, field.Object))
            return original;
        bool zero = source is { Op: Op.Const, Aux: null, In.Length: 0, UImm: 0 };
        bool reference = _sem.TryGetValue(source, out Sem? semantic) &&
            semantic is SVal value && ReferenceEquals(value.Type, field.Type) &&
            value.Expr is HLocal or HArg or HConst { Value: null };
        return zero || reference ? new PLocation(field, field.Type!) : original;
    }
}
