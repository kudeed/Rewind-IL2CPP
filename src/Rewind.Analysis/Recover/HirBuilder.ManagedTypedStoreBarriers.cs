using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool CanElideManagedByRefAggregateCopyBarrier(Node call, Node? address, bool managedVoid)
    {
        if (!TypedStoreBarrierContext(call) || address == null) return false;
        if (_cur.Statements[^1] is not HAssign { Target: HDeref { Pointer: HArg pointer } } assignment ||
            pointer.Index < 0) return CanElideManagedByRefAggregateFieldCopyBarrier(call, address, managedVoid);
        HAssign? snapshot = null;
        HField? source = assignment.Value as HField;
        if (assignment.Value is HLocal local && _cur.Statements.Count >= 2 &&
            _cur.Statements[^2] is HAssign { Target: HLocal held, Value: HField field } capture &&
            ReferenceEquals(local.Variable, held.Variable) && _h.Locals.Contains(local.Variable) &&
            _snapshots.Any(s => ReferenceEquals(s.Variable, local.Variable) && ReferenceEquals(s.Block, _cur) &&
                HirCleanup.Same(s.Owner, field)))
        { source = field; snapshot = capture; }
        if (source == null || source.Object != null) return false;
        AbiParam[] parameters = _abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == pointer.Index).ToArray();
        if (parameters.Length != 1 || _fn.Regs.IsStackPosition(parameters[0].Position)) return false;
        int index = _fn.Regs.IntRegisterOf(parameters[0].Position);
        if (index < 0 || index >= _fn.Regs.IntArgs.Length ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[index], out Node? destination)) return false;
        var stores = LastTypedStores(call, 2);
        if (stores == null) return false;
        bool Bound() => ReferenceEquals(_cur.Statements.LastOrDefault(), assignment) &&
            (snapshot == null || assignment.Value is HLocal value && _h.Locals.Contains(value.Variable) &&
                _snapshots.Any(s => ReferenceEquals(s.Variable, value.Variable) && ReferenceEquals(s.Block, _cur) &&
                    HirCleanup.Same(s.Owner, source)));
        var proof = ManagedByRefAggregateCopyBarrierProof.Record(_fn, _cur, assignment, source, snapshot,
            destination, stores, _method, _abi, _p.Layouts, _m.Sigs, CaptureMetadataStaticPath, Bound);
        if (proof == null || !ManagedByRefAggregateCopyBarrierProof.CanElide(proof, call, address,
                _cur, managedVoid, IsUsed, CaptureMetadataStaticPath)) return false;
        _h.Notes.Add($"managed byref aggregate copy barrier (complete original static copy): 0x{call.Addr:X}");
        return true;
    }

    private bool CanElideManagedByRefAggregateFieldCopyBarrier(Node call, Node address, bool managedVoid)
    {
        if (_managedClosedAggregateCopyLanes.Count < 2) return false;
        var lanes = _managedClosedAggregateCopyLanes.TakeLast(2).ToArray();
        if (lanes.Any(l => l.Writes.Length == 0) ||
            !ManagedByRefAggregateCopyBarrierProof.ReadSource(lanes[0], lanes[0].Writes[0], _cur,
                out HExpr valueRoot, out _)) return false;
        HExpr targetRoot = lanes[0].Writes[0].Target;
        while (targetRoot is HField { Object: { } targetParent }) targetRoot = targetParent;
        while (valueRoot is HField { Object: { } sourceParent }) valueRoot = sourceParent;
        if (targetRoot is not HDeref { Pointer: HArg pointer } target ||
            valueRoot is not HField { Object: null } source || pointer.Index < 0) return false;
        AbiParam[] parameters = _abi.Params.Where(p => p.Role == ParamRole.Argument && p.ArgumentIndex == pointer.Index).ToArray();
        if (parameters.Length != 1 || _fn.Regs.IsStackPosition(parameters[0].Position)) return false;
        int index = _fn.Regs.IntRegisterOf(parameters[0].Position);
        if (index < 0 || index >= _fn.Regs.IntArgs.Length ||
            !_fn.Params.TryGetValue(_fn.Regs.IntArgs[index], out Node? destination)) return false;
        bool Bound() => _managedClosedAggregateCopyLanes.TakeLast(2).SequenceEqual(lanes) &&
            lanes.All(l => l.Writes.All(w => w.Value is not HLocal || w.Snapshot != null ||
                _sem.TryGetValue(l.Load, out Sem? meaning) && meaning is SVal bound &&
                ManagedArrayAggregateStoreBarrierProof.SameStable(bound.Expr, w.Value)));
        var proof = ManagedByRefAggregateCopyBarrierProof.RecordFields(_fn, _cur, target, source,
            destination, lanes, _method, _abi, _p.Layouts, _m.Sigs, CaptureMetadataStaticPath, Bound);
        if (proof == null || !ManagedByRefAggregateCopyBarrierProof.CanElide(proof, call, address,
                _cur, managedVoid, IsUsed, CaptureMetadataStaticPath)) return false;
        _h.Notes.Add($"managed byref aggregate copy barrier (complete retained field copies): 0x{call.Addr:X}");
        return true;
    }

    // Observations only: at most 32 distinct site/stage pairs per builder. This
    // does not read new nodes, alter proof inputs, or authorize a failed store.
    private readonly HashSet<(ulong Address, string Stage)> _wideArrayBarrierRefusals = [];

    private void RecordWideArrayBarrierRefusal(Node call, string stage)
    {
        if (_wideArrayBarrierRefusals.Count >= 32 || !_wideArrayBarrierRefusals.Add((call.Addr, stage))) return;
        _h.Notes.Add($"managed wide array barrier refused [{stage}]: 0x{call.Addr:X}");
    }

    private bool CanElideManagedWideArrayStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (!TypedStoreBarrierContext(call)) return false;
        bool Reject(string stage) { RecordWideArrayBarrierRefusal(call, stage); return false; }
        if (address == null) return Reject("missing-helper-address");
        if (_cur.Statements[^1] is not HAssign { Target: HElement target } assignment)
            return Reject("last-retained-statement-not-element-store");
        if (ManagedWideArrayStoreBarrierProof.StableType(target.Index) is not PrimitiveSig { Element: Il2CppTypeEnum.I8 })
            return Reject("index-not-declared-Int64");
        if (LastTypedStores(call, 1) is not { Length: 1 } stores)
            return Reject("missing-adjacent-original-store");
        if (!ManagedArrayAggregateStoreBarrierProof.Terms(stores[0].In[0], null, out long displacement, out var terms))
            return Reject("native-store-address-not-affine");
        if (displacement != 32 || terms.Length != 2)
            return Reject($"native-store-affine-shape offset={displacement} terms={terms.Length}");
        Node? array = null, index = null;
        Sem? arraySemantic = null, indexSemantic = null;
        foreach (var (node, scale) in terms)
        {
            if (!_sem.TryGetValue(node, out Sem? meaning) || meaning is not SVal value)
                return Reject($"native-address-term-not-bound-SVal scale={scale} op={node.Op}");
            if (scale == 1 && array == null && ManagedArrayAggregateStoreBarrierProof.SameStable(value.Expr, target.Array))
            { array = node; arraySemantic = meaning; }
            else if (scale == 8 && index == null && ManagedArrayAggregateStoreBarrierProof.SameStable(value.Expr, target.Index))
            { index = node; indexSemantic = meaning; }
            else return Reject($"native-address-term-identity scale={scale} op={node.Op}");
        }
        if (array == null || index == null) return Reject("array-index-binding-incomplete");
        if (!_sem.TryGetValue(stores[0].In[1], out Sem? storedSemantic)) return Reject("stored-native-value-unbound");
        if (!WideArrayStoredValue(stores[0].In[1], storedSemantic, assignment.Value))
            return Reject("stored-native-value-identity");
        if (ManagedWideArrayStoreBarrierProof.StableType(assignment.Value) != target.Type)
            return Reject("stored-declared-type-mismatch");
        bool Bound() =>
            _sem.TryGetValue(array, out Sem? currentArray) && ReferenceEquals(currentArray, arraySemantic) &&
            currentArray is SVal arrayValue && ManagedArrayAggregateStoreBarrierProof.SameStable(arrayValue.Expr, target.Array) &&
            _sem.TryGetValue(index, out Sem? currentIndex) && ReferenceEquals(currentIndex, indexSemantic) &&
            currentIndex is SVal indexValue && ManagedArrayAggregateStoreBarrierProof.SameStable(indexValue.Expr, target.Index) &&
            _sem.TryGetValue(stores[0].In[1], out Sem? currentValue) && ReferenceEquals(currentValue, storedSemantic) &&
            WideArrayStoredValue(stores[0].In[1], currentValue, assignment.Value);
        bool RetainedGuard(Block guard, Node condition, Node length)
        {
            if (!_hblock.TryGetValue(guard, out HBlock? body) ||
                body.Statements.LastOrDefault() is not HBranch { Condition: HCompare compare } branch ||
                !_hblock.TryGetValue(guard.Succs[0], out HBlock? yes) || !ReferenceEquals(branch.WhenTrue, yes) ||
                !_hblock.TryGetValue(guard.Succs[1], out HBlock? no) || !ReferenceEquals(branch.WhenFalse, no)) return false;
            bool indexFirst = condition.Op == Op.CmpLtU;
            if (compare.Op != (indexFirst ? HCompareOp.LtUn : HCompareOp.LeUn)) return false;
            HExpr indexUse = indexFirst ? compare.Left : compare.Right;
            HExpr lengthUse = indexFirst ? compare.Right : compare.Left;
            if (!ManagedArrayAggregateStoreBarrierProof.SameStable(indexUse, target.Index)) return false;
            // The native max_length read must still be represented by the same
            // managed array length. An annotated opaque integer is not a bound.
            if (lengthUse is HConv { Kind: HConvKind.U8 } conversion) lengthUse = conversion.Operand;
            if (lengthUse is HArrayLength arrayLength)
                return ManagedArrayAggregateStoreBarrierProof.SameStable(arrayLength.Array, target.Array);
            if (lengthUse is not HLocal local || local.Type != local.Variable.Type ||
                local.Variable.Type is not PrimitiveSig { Element: Il2CppTypeEnum.I4 } ||
                local.Variable.AddressTaken) return false;
            var definitions = _h.Blocks.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HLocal assigned && ReferenceEquals(assigned.Variable, local.Variable)).ToArray();
            return definitions.Length == 1 && definitions[0].Value is HArrayLength saved &&
                ManagedArrayAggregateStoreBarrierProof.SameStable(saved.Array, target.Array) &&
                _sem.TryGetValue(length, out Sem? savedMeaning) && savedMeaning is SVal savedValue &&
                ManagedArrayAggregateStoreBarrierProof.SameStable(savedValue.Expr, local);
        }
        if (!ManagedWideArrayStoreBarrierProof.CanElide(_fn, _cfg, stores[0], call, address, _cur,
                assignment, array, index, managedVoid, IsUsed, Bound, RetainedGuard,
                stage => RecordWideArrayBarrierRefusal(call, stage))) return false;
        _h.Notes.Add($"managed reference array barrier (original unsigned Int64 bounds guard): 0x{call.Addr:X}");
        return true;
    }

    // Branches for the native array covariance check can separate an allocation
    // from its store. Bind the original allocated variable without moving either
    // effect or requiring that unrelated type-check diagnostics disappear first.
    private bool WideArrayStoredValue(Node native, Sem meaning, HExpr value)
    {
        if (meaning is SVal known) return ManagedArrayAggregateStoreBarrierProof.SameStable(known.Expr, value);
        if (meaning is not SNewObject fresh || value is not HLocal local ||
            !ReferenceEquals(local.Variable, fresh.Variable) || local.Type != fresh.Type ||
            local.Variable.Type != fresh.Type || local.Variable.AddressTaken || !_h.Locals.Contains(local.Variable) ||
            fresh.Allocation is not HAssign { Target: HLocal allocated,
                Value: HTypeExpr { Op: HTypeOp.Allocate, Operand: null } expression } allocation ||
            !ReferenceEquals(allocated.Variable, local.Variable) || allocated.Type != fresh.Type ||
            expression.Type != fresh.Type || expression.Target != fresh.Type ||
            _h.Blocks.Count(b => b.Statements.Contains(allocation)) != 1 ||
            native is not { Op: Op.Proj, Type: VT.I64, Imm: CallResult.IntReturn, In.Length: 1 } ||
            native.In[0] is not { Op: Op.Call, Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } call } producer ||
            _p.Helpers.At(call.Target) is not { Kind: Rewind.Analysis.Runtime.HelperKind.ObjectNew, ReturnsValue: true } ||
            producer.Addr != allocation.Address || producer.Block is not { } origin || _block == null ||
            !_cfg.Dominates(origin, _block)) return false;
        return true;
    }

    private bool TypedStoreBarrierContext(Node call) =>
        _ptr == 8 && _header == 16 && _m.Image.Arch == CpuArch.Arm64 && _m.Image.Os == TargetOs.Android &&
        _building && _peeking == 0 && call.Block is { } block &&
        _hblock.TryGetValue(block, out HBlock? current) && ReferenceEquals(current, _cur) && _cur.Statements.Count != 0;

    private static Node[]? LastTypedStores(Node call, int count)
    {
        if (call.Block is not { } block || count is < 1 or > 2) return null;
        int at = block.Nodes.IndexOf(call);
        if (at <= 0) return null;
        var result = new List<Node>();
        for (int i = at - 1, budget = 0; i >= 0 && budget++ < 48 && result.Count < count; i--)
        {
            Node node = block.Nodes[i];
            if (node.Dead) continue;
            if (node is { Op: Op.Store, Aux: null, In.Length: 2 }) result.Add(node);
            else if (node.IsEffect) return null;
        }
        if (result.Count != count) return null;
        result.Reverse(); return result.ToArray();
    }
}
