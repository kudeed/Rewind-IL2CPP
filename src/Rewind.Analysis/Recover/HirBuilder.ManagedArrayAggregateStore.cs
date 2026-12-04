using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Binary;
using Rewind.Model;
using Rewind.Runtime;
using ArrayStoreProof = Rewind.Analysis.Recover.ManagedArrayAggregateStoreBarrierProof;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private bool CanElideManagedArrayAggregateStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        ObserveManagedArrayAggregateStore(call, address, "attempted", "entry", "all");
        bool accepted = TryElideManagedArrayAggregateStoreBarrier(call, address, managedVoid);
        ObserveManagedArrayAggregateStore(call, address, accepted ? "accepted" : "refused", "result", "all");
        return accepted;
    }

    private bool TryElideManagedArrayAggregateStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (_ptr != 8 || _header != 16 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !_building || _peeking != 0 ||
            address == null || call.Block is not { } block ||
            !_hblock.TryGetValue(block, out HBlock? current) || !ReferenceEquals(current, _cur) ||
            _cur.Statements.Count == 0 ||
            _cur.Statements[^1] is not HAssign { Target: HElement { Type: { } type } target,
                Value: HLocal source } assignment ||
            source.Type?.Key != type.Key || source.Variable.Type.Key != type.Key ||
            !_h.Locals.Contains(source.Variable) ||
            target.Array.Type is not SzArraySig array || array.ElementType.Key != type.Key ||
            _p.Layouts.SizeOf(type) is not { Known: true } extent || extent.Size is not (8 or 16))
            return CanElideManagedArrayAggregateFieldStoreBarrier(call, address, managedVoid) ||
                CanElideManagedArrayPairedReturnStoreBarrier(call, address, managedVoid);
        if (!TryBindManagedArrayStoreAddress(target, address, extent.Size,
                out Node arrayRoot, out Node? index, out Func<bool> arrayBound,
                gate => ObserveManagedArrayAggregateStore(call, address, "refused", gate, "whole"))) return false;


        int mark = block.Nodes.IndexOf(call);
        if (mark <= 0) return false;
        Node? last = null;
        for (int i = mark - 1, budget = 0; i >= 0 && budget++ < 32; i--)
        {
            Node n = block.Nodes[i];
            if (n.Dead) continue;
            if (n.Op == Op.Store) { last = n; break; }
            if (n.IsEffect || n.Op == Op.Load) return false;
        }
        if (last == null || last.Addr != assignment.Address) return false;

        // Consume the stores that already produced the last whole assignment.
        // FindPieceCopies starts above sixteen bytes; these eight/sixteen-byte
        // copies use SVal or CopyChunk/SnapshotOf, so no copy is synthesized here.
        var stores = new List<Node>();
        for (int i = block.Nodes.IndexOf(last), budget = 0;
             i >= 0 && budget++ < 64 && stores.Count < extent.Size / 8; i--)
        {
            Node n = block.Nodes[i];
            if (n.Dead) continue;
            if (n.Op == Op.Store) stores.Add(n);
            else if (n.IsEffect) return false;
        }
        if (stores.Count != extent.Size / 8) return false;
        stores.Reverse();
        var lanes = new List<ArrayStoreProof.Lane>();
        var semanticChecks = new List<Func<bool>>();
        foreach (Node store in stores)
        {
            if (store is not { Op: Op.Store, Aux: null, In.Length: 2 } ||
                store.In[1] is not { Type: VT.I64, Dead: false } raw ||
                !_sem.TryGetValue(raw, out Sem? semantic)) return false;
            if (extent.Size == 8 && semantic is SVal whole &&
                ArrayStoreProof.SameStable(whole.Expr, source))
            {
                lanes.Add(new(store, store.In[0], raw, 0, 8));
                semanticChecks.Add(() => _sem.TryGetValue(raw, out Sem? fresh) &&
                    ReferenceEquals(fresh, semantic) && fresh is SVal value &&
                    ArrayStoreProof.SameStable(value.Expr, source));
            }
            else if (semantic is SChunk chunk && ReferenceEquals(chunk.Snapshot, source.Variable) &&
                chunk.Type.Key == type.Key && chunk.Size == 8 && chunk.Offset >= 0 &&
                chunk.Offset <= extent.Size - 8 && chunk.Offset % 8 == 0)
            {
                int offset = chunk.Offset;
                lanes.Add(new(store, store.In[0], raw, offset, chunk.Size));
                semanticChecks.Add(() => _sem.TryGetValue(raw, out Sem? fresh) &&
                    ReferenceEquals(fresh, semantic) && fresh is SChunk part &&
                    ReferenceEquals(part.Snapshot, source.Variable) && part.Type.Key == type.Key &&
                    part.Offset == offset && part.Size == 8);
            }
            else return false;
        }

        Node? frame = null;
        int frameAt = 0;
        var members = new List<Node>(stores);
        Func<bool> frameBound = () => true;
        if (lanes.Any(lane => lane.Value.Op == Op.Load))
        {
            if (!_fn.Params.TryGetValue(_fn.Regs.StackPointer, out frame) ||
                lanes.Any(lane => lane.Value is not { Op: Op.Load, Aux: null, In.Length: 1 })) return false;
            if (!ArrayStoreProof.Address(lanes[0].Value.In[0], frame, null, out long firstFrom) ||
                firstFrom - lanes[0].Offset is < int.MinValue or > int.MaxValue) return false;
            frameAt = (int)(firstFrom - lanes[0].Offset);
            if (FrameObjectAt(frameAt) != frameAt) return false;
            members.AddRange(lanes.Select(lane => lane.Value));
            HLocal? frameOwner = null;
            HAssign? snapshotAssignment = null;
            int snapshotAfter = -1;
            if (ExactCopyFrameOwner(frameAt, source, out TypeSig direct) && direct.Key == type.Key)
                frameOwner = source;
            else
            {
                // SnapshotOf copied the complete frame owner at the first native
                // read. Bind both words to that exact existing snapshot, including
                // its original HIR statement and position.
                foreach (var snapshot in _snapshots)
                {
                    if (!ReferenceEquals(snapshot.Variable, source.Variable) ||
                        !ReferenceEquals(snapshot.Block, _cur) || snapshot.After <= 0 ||
                        snapshot.After > _cur.Statements.Count || snapshot.Owner is not HLocal owner ||
                        !ExactCopyFrameOwner(frameAt, owner, out TypeSig origin) || origin.Key != type.Key ||
                        _cur.Statements[snapshot.After - 1] is not HAssign retained ||
                        !ArrayStoreProof.SameStable(retained.Target, source) ||
                        !ArrayStoreProof.SameStable(retained.Value, owner)) continue;
                    frameOwner = owner; snapshotAssignment = retained; snapshotAfter = snapshot.After; break;
                }
            }
            if (frameOwner == null) return false;
            HLocal capturedOwner = frameOwner;
            Node capturedFrame = frame;
            int capturedAt = frameAt, capturedAfter = snapshotAfter;
            HAssign? capturedAssignment = snapshotAssignment;
            frameBound = () =>
                _fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(sp, capturedFrame) &&
                ExactCopyFrameOwner(capturedAt, capturedOwner, out TypeSig actual) && actual.Key == type.Key &&
                (capturedAssignment == null ||
                    capturedAfter > 0 && capturedAfter <= _cur.Statements.Count &&
                    ReferenceEquals(_cur.Statements[capturedAfter - 1], capturedAssignment) &&
                    ArrayStoreProof.SameStable(capturedAssignment.Target, source) &&
                    ArrayStoreProof.SameStable(capturedAssignment.Value, capturedOwner) &&
                    _snapshots.Any(s => ReferenceEquals(s.Variable, source.Variable) &&
                        ReferenceEquals(s.Block, _cur) && s.After == capturedAfter &&
                        ArrayStoreProof.SameStable(s.Owner, capturedOwner)));
        }
        bool Bound() => arrayBound() && _h.Locals.Contains(source.Variable) &&
            source.Variable.Type.Key == type.Key && frameBound() && semanticChecks.All(check => check());
        var proof = ArrayStoreProof.Record(_fn, _cur, assignment, arrayRoot, lanes, members,
            _p.Layouts, _m.Sigs, _header + 2 * _ptr, Bound, frame, frameAt, index);
        if (proof == null || !ArrayStoreProof.CanElide(proof, call, address, _cur, managedVoid, IsUsed)) return false;
        _h.Notes.Add($"array aggregate store barrier (whole value): 0x{call.Addr:X}");
        return true;
    }
    private bool TryBindManagedArrayStoreAddress(HElement target, Node address, int size,
        out Node array, out Node? nativeIndex, out Func<bool> bound, Action<string>? refused = null)
    {
        bool Refuse(string gate) { refused?.Invoke(gate); return false; }
        array = null!; nativeIndex = null; bound = null!;
        if (!ArrayStoreProof.Terms(address, null, out long displacement, out var terms)) return Refuse("address-decomposition");
        Node? arrayRoot = null, index = null, indexSemanticNode = null;
        Sem? arraySemantic = null, indexSemantic = null;
        foreach (var (node, scale) in terms)
        {
            if (scale == 1 && arrayRoot == null && _sem.TryGetValue(node, out Sem? candidate) &&
                candidate is SVal arrayValue && ArrayStoreProof.SameStable(arrayValue.Expr, target.Array))
            { arrayRoot = node; arraySemantic = candidate; continue; }
            if (index != null || scale != size ||
                node is not { Op: Op.SExt, Type: VT.I64, In.Length: 1 } ||
                node.In[0] is not { Type: VT.I32, Dead: false } narrowIndex) return Refuse("address-index-shape");
            index = narrowIndex;
            if (_sem.TryGetValue(index, out candidate) && candidate is SVal exact &&
                ArrayStoreProof.SameStable(exact.Expr, target.Index))
            { indexSemanticNode = index; indexSemantic = candidate; }
            else if (index is { Op: Op.Trunc, In.Length: 1 } &&
                _sem.TryGetValue(index.In[0], out candidate) && candidate is SVal narrow &&
                ArrayStoreProof.SameStable(narrow.Expr, target.Index) &&
                (narrow.Expr.Type ?? (narrow.Expr as HLocal)?.Variable.Type) is
                    PrimitiveSig { Element: Il2CppTypeEnum.I4 })
            { indexSemanticNode = index.In[0]; indexSemantic = candidate; }
            else return Refuse("address-index-semantic");
        }
        if (arrayRoot == null || arraySemantic == null ||
            index == null && (target.Index is not HConst { Value: int constant,
                Type: PrimitiveSig { Element: Il2CppTypeEnum.I4 } } ||
                constant < 0 || displacement != 32L + (long)constant * size) ||
            index != null && displacement != 32) return Refuse("address-root-or-displacement");
        array = arrayRoot; nativeIndex = index;
        bound = () =>
            _sem.TryGetValue(arrayRoot, out Sem? actual) && ReferenceEquals(actual, arraySemantic) &&
            actual is SVal value && ArrayStoreProof.SameStable(value.Expr, target.Array) &&
            (index == null || indexSemanticNode != null &&
                _sem.TryGetValue(indexSemanticNode, out Sem? actualIndex) &&
                ReferenceEquals(actualIndex, indexSemantic) && actualIndex is SVal iv &&
                ArrayStoreProof.SameStable(iv.Expr, target.Index));
        return true;
    }

    private bool CanElideManagedArrayAggregateFieldStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        if (_ptr != 8 || _header != 16 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !_building || _peeking != 0 || address == null ||
            call.Block is not { } block || !_hblock.TryGetValue(block, out HBlock? current) ||
            !ReferenceEquals(current, _cur) || _managedClosedAggregateCopyLanes.Count < 2 ||
            !_fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? stack)) return false;
        var captured = _managedClosedAggregateCopyLanes.TakeLast(2).ToArray();
        if (captured.Any(l => !ReferenceEquals(l.Store.Block, block) || l.Writes.Length == 0)) return false;
        HExpr targetRoot = captured[0].Writes[0].Target;
        while (targetRoot is HField { Object: { } parent }) targetRoot = parent;
        if (targetRoot is not HElement { Type: { } type } target ||
            target.Array.Type is not SzArraySig array || array.ElementType.Key != type.Key ||
            _p.Layouts.SizeOf(type) is not { Known: true, Size: 16 } ||
            !ManagedAggregateSnapshotCopyProof.TrySource(captured[0], captured[0].Writes[0], out HExpr sourceRoot))
            return false;
        while (sourceRoot is HField { Object: { } sourceParent }) sourceRoot = sourceParent;
        if (sourceRoot is not HLocal source || !_h.Locals.Contains(source.Variable) ||
            !ArrayStoreProof.Address(captured[0].From, stack, null, out long from) ||
            from is < int.MinValue or > int.MaxValue ||
            FrameObjectAt((int)from) is not int frameAt ||
            !ExactCopyFrameOwner(frameAt, source, out TypeSig sourceType) || sourceType.Key != type.Key ||
            !TryBindManagedArrayStoreAddress(target, address, 16, out Node root,
                out Node? index, out Func<bool> arrayBound)) return false;
        bool Bound() => arrayBound() && _h.Locals.Contains(source.Variable) &&
            ExactCopyFrameOwner(frameAt, source, out TypeSig actual) && actual.Key == type.Key &&
            _fn.Params.TryGetValue(_fn.Regs.StackPointer, out Node? sp) && ReferenceEquals(sp, stack) &&
            _managedClosedAggregateCopyLanes.TakeLast(2).SequenceEqual(captured);
        var proof = ArrayStoreProof.RecordFields(_fn, _cur, target, source, root, captured,
            _p.Layouts, _m.Sigs, Bound, stack, frameAt, index);
        if (proof == null || !ArrayStoreProof.CanElide(proof, call, address, _cur, managedVoid, IsUsed)) return false;
        _h.Notes.Add($"array aggregate store barrier (retained fields): 0x{call.Addr:X}");
        return true;
    }

    private bool CanElideManagedArrayPairedReturnStoreBarrier(Node call, Node? address, bool managedVoid)
    {
        ObserveManagedArrayAggregateStore(call, address, "attempted", "entry", "paired");
        bool Refuse(string gate) => RefuseManagedArrayAggregateStore(call, address, gate, "paired");
        if (_ptr != 8 || _header != 16 || _m.Image.Arch != CpuArch.Arm64 ||
            _m.Image.Os != TargetOs.Android || !_building || _peeking != 0 || address == null ||
            call.Block is not { } block || !_hblock.TryGetValue(block, out HBlock? current) ||
            !ReferenceEquals(current, _cur) || _cur.Statements.Count < 2)
            return Refuse("context");
        if (_cur.Statements[^2] is not HAssign { Target: HField { Object: HElement target } } lowWrite ||
            _cur.Statements[^1] is not HAssign { Target: HField } highWrite)
            return Refuse("field-suffix");
        if (!ManagedPairedReturnStoreBarrierProof.FindStores(call, out Node? lowStore, out Node? highStore) ||
            lowStore == null || highStore == null)
            return Refuse("native-stores");
        if (!_pairedAggregateResults.TryGetValue((lowStore.In[1], highStore.In[1]), out PairedAggregateResult? result) ||
            result.Assignment.Value is not HCall invocation || result.Call.Block is not { } producerBlock ||
            !_hblock.TryGetValue(producerBlock, out HBlock? emitted) || !ReferenceEquals(emitted, result.Block))
            return Refuse("paired-result");
        if (target.Type is not { } type || type.Key != result.Type.Key ||
            target.Array.Type is not SzArraySig array || array.ElementType.Key != type.Key ||
            !PairedAggregateLayout(type, out FieldSlot reference, out FieldSlot payload) ||
            PairedFieldRead(lowWrite.Value, false)?.Object is not HLocal source ||
            !ReferenceEquals(source.Variable, result.Value) || source.Variable.Type.Key != type.Key ||
            !_h.Locals.Contains(source.Variable) ||
            !PairFieldCopy(lowWrite.Value, reference, source, false) ||
            !PairFieldCopy(highWrite.Value, payload, source, true))
            return Refuse("typed-source-fields");
        if (!TryBindManagedArrayStoreAddress(target, address, 16, out Node arrayRoot,
                out Node? index, out Func<bool> arrayBound,
                gate => ObserveManagedArrayAggregateStore(call, address, "refused", gate, "paired")))
            return false;
        if (!ChosenCalls.TryGetValue(result.Call, out var chosen) ||
            !ReferenceEquals(chosen.Method, invocation.Method))
            return Refuse("selected-producer");

        Node low = lowStore.In[1], high = highStore.In[1];
        if (!_sem.TryGetValue(low, out Sem? lowSemantic) || lowSemantic is not SParts lowParts ||
            !_sem.TryGetValue(high, out Sem? highSemantic) || highSemantic is not SParts highParts ||
            !Parts(lowParts, reference, false) || !Parts(highParts, payload, true))
            return Refuse("paired-semantics");
        Part lowPart = lowParts.Parts[0], highPart = highParts.Parts[0];
        TypeSig[] classArguments = invocation.DeclaringType is GenericInstSig generic ? generic.Arguments : [];
        TypeSig[] methodArguments = invocation.MethodArguments;
        if (classArguments.Any(t => t.ContainsGenericParameter) ||
            methodArguments.Any(t => t.ContainsGenericParameter))
            return Refuse("open-producer-type");
        MethodAbi abi = _p.Abi.For(invocation.Method, classArguments, methodArguments);
        if (!WholeAggregateCallArgumentProof.SameAbi(chosen.Abi, abi) ||
            !WholeAggregateCallArgumentProof.SameAbi(abi,
                new Aapcs64Abi(_m, _p.Layouts).For(invocation.Method, classArguments, methodArguments)))
            return Refuse("producer-abi");

        bool Parts(SParts parts, FieldSlot slot, bool token) =>
            parts.Size == 8 && parts.Parts.Count == 1 &&
            parts.Parts[0].Offset == 0 && parts.Parts[0].Size == slot.Size &&
            PairFieldCopy(parts.Parts[0].Value, slot, source, token);
        bool Bound() =>
            arrayBound() && _h.Locals.Contains(source.Variable) &&
            _pairedAggregateResults.TryGetValue((low, high), out PairedAggregateResult? retained) &&
            ReferenceEquals(retained, result) && ReferenceEquals(result.Value, source.Variable) &&
            _hblock.TryGetValue(producerBlock, out HBlock? owner) && ReferenceEquals(owner, emitted) &&
            _hblock.TryGetValue(block, out HBlock? consumer) && ReferenceEquals(consumer, _cur) &&
            _sem.TryGetValue(low, out Sem? lo) && ReferenceEquals(lo, lowParts) &&
            _sem.TryGetValue(high, out Sem? hi) && ReferenceEquals(hi, highParts) &&
            Parts(lowParts, reference, false) && Parts(highParts, payload, true) &&
            lowParts.Parts[0] == lowPart && highParts.Parts[0] == highPart &&
            ChosenCalls.TryGetValue(result.Call, out var selected) &&
            ReferenceEquals(selected.Method, chosen.Method) && ReferenceEquals(selected.Abi, chosen.Abi) &&
            selected.Shift == chosen.Shift &&
            WholeAggregateCallArgumentProof.SameAbi(abi,
                new Aapcs64Abi(_m, _p.Layouts).For(invocation.Method, classArguments, methodArguments));
        var pair = new ArrayStoreProof.PairedSource(result.Call, low, high,
            result.Assignment, invocation, source, abi, emitted, _h, new Cfg(_fn));
        var proof = ArrayStoreProof.RecordPairedFields(_fn, _cur, target, source, arrayRoot,
            lowStore, highStore, lowWrite, highWrite, pair, _p.Layouts, _m.Sigs, Bound, index);
        if (proof == null) return Refuse("witness-record");
        if (!ArrayStoreProof.CanElide(proof, call, address, _cur, managedVoid, IsUsed))
            return Refuse("witness-current");
        _h.Notes.Add($"array aggregate store barrier (paired return fields): 0x{call.Addr:X}");
        ObserveManagedArrayAggregateStore(call, address, "accepted", "paired-proof", "paired");
        return true;
    }
}
