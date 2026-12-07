using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

/// <summary>
/// A declared interface binds an interface contract, not one guessed concrete vtable.
/// This proof neither deletes the native search nor proves its miss helper pure.
/// </summary>
internal static class DeclaredInterfaceDispatchProof
{
    internal static MethodDef? Select(Il2CppModel model, TypeDefSig searched,
        TypeDefSig declared, int slot) =>
        ClosedInterfaceDispatchContract.Select(model, searched, declared, slot)?.Method;

    // Inspect the complete immutable MIR, including successors/backedges not yet emitted.
    // A single incoming value or fresh load/projection may be captured. A receiver merge,
    // including a zero-offset identity alias feeding a later phi, is outside this contract.
    internal static bool ImmutableSource(Function function, Node receiver)
    {
        if (receiver.Dead || receiver.Type != VT.I64 || receiver.Op is not (Op.Param or Op.Load or Op.Proj))
            return false;
        int definitions = function.Params.Values.Count(n => ReferenceEquals(n, receiver)) +
            function.StackParams.Values.Count(n => ReferenceEquals(n, receiver));
        foreach (Block block in function.Blocks)
        {
            definitions += block.Nodes.Concat(block.Phis).Count(n => ReferenceEquals(n, receiver));
            foreach (Node phi in block.Phis)
                if (!phi.Dead && (ReferenceEquals(phi, receiver) || phi.In.Any(n => Identity(n, 0)))) return false;
        }
        return definitions == 1;

        bool Identity(Node node, int depth)
        {
            if (ReferenceEquals(node, receiver)) return true;
            if (depth >= 64 || node.Dead || node.Type != VT.I64 || node.In.Length != 2) return false;
            if (node.Op == Op.Add)
                return node.In[0].IsConstValue(0) && Identity(node.In[1], depth + 1) ||
                    node.In[1].IsConstValue(0) && Identity(node.In[0], depth + 1);
            return node.Op == Op.Sub && node.In[1].IsConstValue(0) && Identity(node.In[0], depth + 1);
        }
    }
}

public sealed partial class HirBuilder
{
    private readonly Dictionary<Node, ClosedInterfaceProducerReturn.Witness> _closedInterfaceProducerReturns = [];

    private bool TryBindDeclaredInterfaceInvocation(Node call, RetainedInterfaceSearchProof.Match search,
        TypeSig searched, out MethodDef method, out MethodAbi abi, out ClosedInterfaceDispatchContract? binding)
    {
        method = null!;
        abi = null!;
        binding = null;
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, call) ||
            !StableDeclaredInterfaceReceiverWithSources(search, out TypeSig declared, out HField? arrayField,
                out ExactFrameInterfaceReceiverWitness? frameSource,
                out ExactArrayElementInterfaceReceiverWitness? arrayElementSource)) return false;
        ClosedInterfaceDispatchContract? selected;
        if (arrayField is { } capturedArray)
        {
            // AccessorFolding runs after this builder. Read only its original getter
            // contract here; keep the already captured native field value unchanged.
            bool StillCaptured() => StableDeclaredInterfaceReceiver(search, out TypeSig current, out HField? capturedField) &&
                ReferenceEquals(capturedField, capturedArray) && ReferenceEquals(current, declared) && OriginalArrayGetterOwner(search.Receiver, capturedArray);
            ExactArrayGetterInterfaceWitness? getterSource = ExactArrayGetterInterfaceWitness.Create(_p, capturedArray, StillCaptured);
            selected = getterSource == null ? null : ClosedInterfaceDispatchContract.SelectForArrayGetter(_m, searched, getterSource, search.Slot);
        }
        else if (arrayElementSource != null)
            selected = ClosedInterfaceDispatchContract.SelectForArrayElementReceiver(_m, searched, arrayElementSource, search.Slot);
        else selected = frameSource == null ? ClosedInterfaceDispatchContract.Select(_m, searched, declared, search.Slot)
            : ClosedInterfaceDispatchContract.SelectForFrameReceiver(_m, searched, frameSource, search.Slot);
        if (selected == null || _closedInterfaceProducerReturns.TryGetValue(search.Receiver, out var producerReturn) &&
            !selected.BindProducerReturn(producerReturn)) return false;
        if (_tryEntryInterfaceReceiverSources.TryGetValue((search.Receiver, search.Start), out var tryEntrySource) &&
            !selected.BindTryEntryReceiver(tryEntrySource)) return false;
        if (_runtimeInterfaceCastSources.TryGetValue(search.Receiver, out var runtimeCast) &&
            !selected.BindRuntimeCastReceiver(runtimeCast)) return false;
        MethodAbi contract = _p.Abi.For(selected.Method, selected.ClassArguments, []);
        // The interface declaration supplies the call ABI. The original pointer/MethodInfo
        // pair and retained complete search supply the runtime implementation selection.
        // No concrete implementation, unboxing thunk, or default result is fabricated.
        if (!contract.Known || contract.UsesFullySharedRuntime || contract.UsesFullySharedReturnBuffer ||
            contract.ReturnBuffer != null || contract.This is not
                { Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 } ||
            contract.Return is not (ReturnKind.Void or ReturnKind.Integer or ReturnKind.StructInRegisterPair or ReturnKind.Float or ReturnKind.Double) ||
            contract.Return is (ReturnKind.Float or ReturnKind.Double) && !ScalarFloatingInterfaceReturn.SupportedAbi(contract))
            return false;
        method = selected.Method;
        abi = contract;
        binding = selected;
        return true;
    }

    private bool OriginalArrayGetterOwner(Node arrayLoad, HField field) =>
        OriginalInstanceFieldOwner(arrayLoad, field, 0, []);

    private bool OriginalInstanceFieldOwner(Node load, HField field, int depth, HashSet<Node> active)
    {
        if (depth >= 16 || !active.Add(load)) return false;
        try
        {
            if (field.Field.IsStatic) return OriginalStaticArrayOwner(load, field);
            TypeDef declaring = field.Field.DeclaringType;
            if (load is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Block: { } loadBlock } ||
                field.Object == null || field.Field.IsStatic || declaring.IsValueType || declaring.IsInterface ||
                declaring.IsGenericDefinition || declaring.Fields.Count(f => ReferenceEquals(f, field.Field)) != 1 ||
                ExactDispatchFieldType(field, 0) is not { } fieldType || !ReferenceEquals(fieldType, field.Type) ||
                !ManagedRetainedReferenceStoreBarrierProof.TryAddress(load.In[0], out Node nativeOwner, out long offset) ||
                offset != field.Field.Offset || offset < 16 || offset % 8 != 0 ||
                !_sem.TryGetValue(nativeOwner, out Sem? meaning) ||
                meaning is not SVal { Expr: HArg or HLocal } value || !ReferenceEquals(value.Expr, field.Object) ||
                DispatchOwnerSourceType(field.Object, 0, []) is not { } original ||
                !ReferenceEquals(original, declaring.Sig) || !ReferenceEquals(field.Object.Type, original)) return false;
            if (value.Expr is HArg argument)
                return IncomingInterfaceArgument(nativeOwner, argument, original) && UnwrittenInterfaceArgument(argument);

            // Every owner prefix is itself an original captured instance-field load.
            // Its HIR address/receiver must agree with that exact native load, down
            // to an original ABI argument or a separately proved original static reference slot.
            HLocal local = (HLocal)value.Expr;
            if (!_h.Locals.Contains(local.Variable) || !ReferenceEquals(local.Variable.Type, original) ||
                nativeOwner is not { Op: Op.Load, Block: { } ownerBlock } ||
                !_materialize.Contains(nativeOwner) || _lookedAt.ContainsKey(nativeOwner) ||
                !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, nativeOwner) ||
                !_cfg.IsReachable(ownerBlock) || !_cfg.IsReachable(loadBlock) || ownerBlock.Scope != loadBlock.Scope ||
                !_hblock.TryGetValue(ownerBlock, out HBlock? emitted)) return false;
            bool precedes = ReferenceEquals(ownerBlock, loadBlock)
                ? _position.TryGetValue(nativeOwner, out int before) && _position.TryGetValue(load, out int after) && before < after
                : _cfg.Dominates(ownerBlock, loadBlock);
            HAssign[] writes = _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HLocal target && ReferenceEquals(target.Variable, local.Variable)).ToArray();
            if (!precedes || writes.Length != 1 || !emitted.Statements.Contains(writes[0]) ||
                !ReferenceEquals(writes[0].Target.Type, original) || !ReferenceEquals(writes[0].Value.Type, original) ||
                writes[0].Address != nativeOwner.Addr || writes[0].Value is not HField prefix ||
                !_fieldTemps.TryGetValue(local.Variable, out HField? captured) || !ReferenceEquals(captured, prefix)) return false;
            return OriginalInstanceFieldOwner(nativeOwner, prefix, depth + 1, active);
        }
        finally { active.Remove(load); }
    }

    private bool StableDeclaredInterfaceReceiver(RetainedInterfaceSearchProof.Match search,
        out TypeSig declared, out HField? arrayField) =>
        StableDeclaredInterfaceReceiverWithSources(search, out declared, out arrayField, out _, out _);

    private bool StableDeclaredInterfaceReceiverWithSources(RetainedInterfaceSearchProof.Match search,
        out TypeSig declared, out HField? arrayField, out ExactFrameInterfaceReceiverWitness? frameSource,
        out ExactArrayElementInterfaceReceiverWitness? arrayElementSource)
    {
        declared = null!;
        arrayField = null;
        frameSource = null;
        arrayElementSource = null;
        Node receiver = search.Receiver;
        if (receiver.Op == Op.Phi && CaptureCopiedInterfaceFieldPhi(receiver, search,
            out TypeSig copiedType, out ExactFrameInterfaceReceiverWitness? copiedWitness))
        {
            declared = copiedType;
            frameSource = copiedWitness;
            return true;
        }
        // Inspect only an existing value. A deferred field/getter must not be evaluated
        // again after the search or its effectful miss helper.
        if (!DeclaredInterfaceDispatchProof.ImmutableSource(_fn, receiver) ||
            !_sem.TryGetValue(receiver, out Sem? meaning) ||
            meaning is not SVal { Expr: HArg or HLocal } value ||
            DispatchOperandType(value.Expr) is not { } type ||
            !(ClosedInterfaceDispatchContract.IsClosedInterface(_m, type) || type is SzArraySig) ||
            value.Expr.Type == null || !SameDispatchType(type, value.Expr.Type)) return false;

        if (value.Expr is HArg argument)
        {
            // This increment admits only arrays captured from a proved original field.
            if (type is SzArraySig || !IncomingInterfaceArgument(receiver, argument, type) ||
                !UnwrittenInterfaceArgument(argument)) return false;
            declared = type;
            return true;
        }

        HLocal local = (HLocal)value.Expr;
        if (local.Variable.AddressTaken || !_h.Locals.Contains(local.Variable) ||
            _phiVar.Values.Contains(local.Variable) || _lookedAt.ContainsKey(receiver) ||
            !SameDispatchType(local.Variable.Type, type)) return false;
        Node definition;
        if (receiver.Op == Op.Load && _materialize.Contains(receiver)) definition = receiver;
        else if (receiver is { Op: Op.Proj, Imm: CallResult.IntReturn, In.Length: 1 } &&
                 receiver.In[0] is { Op: Op.Call, Dead: false } producer) definition = producer;
        else return false;
        // This increment uses a retained effectful cast only in its original EH scope.
        // It does not extend the separate producer-across-TryEntry contract.
        if (_runtimeInterfaceCastSources.ContainsKey(receiver) && definition.Block?.Scope != search.Start.Scope)
            return false;
        if (!InterfaceSnapshotPrecedesSearch(definition, search) ||
            definition.Block is not { } sourceBlock || !_hblock.TryGetValue(sourceBlock, out HBlock? emitted))
            return false;

        // Build declares every phi before ProcessBlock. A local freshly created by
        // Materialize/FinishCall is therefore not a later phi destination. Its native
        // load/projection is an immutable SSA definition, never the address of this
        // managed local; future stores can change the source field, not the snapshot.
        // The emitted-prefix scan below is an additional consistency check, not the
        // proof that an unvisited successor contains no write.
        HAssign? assignment = null;
        bool escaped = false;
        foreach (HBlock block in _hblock.Values)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign { Target: HLocal target } write &&
                ReferenceEquals(target.Variable, local.Variable))
            {
                if (assignment != null || !ReferenceEquals(block, emitted) ||
                    write.Address != definition.Addr || target.Type == null || !SameDispatchType(target.Type, type)) return false;
                assignment = write;
            }
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf { Target: HLocal address } &&
                    ReferenceEquals(address.Variable, local.Variable)) escaped = true;
            });
        }
        if (escaped || assignment == null || assignment.Value.Type == null ||
            !SameDispatchType(assignment.Value.Type, type) ||
            !ExactInterfaceSnapshotSource(receiver, definition, local.Variable, assignment.Value, type,
                out frameSource, out arrayElementSource)) return false;
        if (type is SzArraySig)
        {
            if (assignment.Value is not HField field) return false;
            arrayField = field;
        }
        declared = type;
        return true;
    }

    private bool CaptureCopiedInterfaceFieldPhi(Node receiver, RetainedInterfaceSearchProof.Match search,
        out TypeSig declared, out ExactFrameInterfaceReceiverWitness? witness)
    {
        declared = null!;
        witness = null;
        if (_ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64 ||
            receiver is not { Op: Op.Phi, Dead: false, Type: VT.I64, Aux: null,
                In.Length: 2, Block: { } phiBlock } ||
            phiBlock.Preds.Count != 2 || !phiBlock.Phis.Contains(receiver) ||
            phiBlock.Nodes.Contains(receiver))
            return false;
        // Incoming order follows predecessor order, not the order of the copy and reload.
        return CaptureCopiedInterfaceFieldPhiPair(receiver, search, receiver.In[0], receiver.In[1],
                out declared, out witness) ||
            CaptureCopiedInterfaceFieldPhiPair(receiver, search, receiver.In[1], receiver.In[0],
                out declared, out witness);
    }

    private bool CaptureCopiedInterfaceFieldPhiPair(Node receiver, RetainedInterfaceSearchProof.Match search,
        Node first, Node second, out TypeSig declared, out ExactFrameInterfaceReceiverWitness? witness)
    {
        declared = null!;
        witness = null;
        Block phiBlock = receiver.Block!;
        // Later freshness checks can run after _node has advanced to another call.
        // Attribute them to this actual invocation and preserve the attempted copy direction.
        Node proofCall = _node ?? search.Lookup;
        bool Reject(string gate)
        {
            InterfaceSearchCollapseDiagnostic.Record(_fn, proofCall,
                "copied-frame-receiver", gate, search, witness: receiver);
            return false;
        }
        bool CurrentReject(string gate, HBlock? block = null, HStmt? statement = null, HExpr? expression = null)
        {
            InterfaceSearchCollapseDiagnostic.Record(_fn, proofCall,
                "copied-frame-receiver-current", gate, search, witness: receiver,
                copiedReceiver: new(first.Id, first.Addr, second.Id, second.Addr,
                    block?.Id, block?.Scope, statement?.Address, statement?.GetType().Name,
                    expression?.GetType().Name, (expression as HOpaque)?.Text));
            return false;
        }
        if (first is not { Op: Op.Load, Dead: false, Type: VT.I64, Aux: null, In.Length: 1, Block: { } firstBlock } ||
            second is not { Op: Op.Load, Dead: false, Type: VT.I64, Aux: null, In.Length: 1, Block: { } secondBlock } ||
            !_materialize.Contains(first) || !_materialize.Contains(second) ||
            _lookedAt.ContainsKey(first) || _lookedAt.ContainsKey(second) ||
            !_sem.TryGetValue(first, out Sem? firstSem) || firstSem is not SVal { Expr: HLocal firstValue } ||
            !_sem.TryGetValue(second, out Sem? secondSem) || secondSem is not SVal { Expr: HLocal secondValue })
            return Reject("materialized-source-and-reload");

        HVar source = firstValue.Variable, destination = secondValue.Variable;
        HField? sourceField = null, destinationField = null;
        TypeSig sourceType = null!, destinationType = null!;
        bool? sourceInflation = null, destinationInflation = null;
        bool TypeReject(string clause)
        {
            InterfaceSearchCollapseDiagnostic.Record(_fn, proofCall,
                "copied-frame-receiver", "exact-closed-field-type", search, witness: receiver,
                copiedFieldTypes: new(first.Id, first.Addr, second.Id, second.Addr, clause,
                    firstValue, secondValue, sourceField, destinationField,
                    sourceInflation, sourceType, destinationInflation, destinationType) { ModelFields = _m.Fields });
            return false;
        }
        // These are the original disjuncts, in their original short-circuit order.
        // Do not recompute a failed predicate or inflate a later, unreached field for diagnostics.
        if (ReferenceEquals(source, destination)) return TypeReject("same-local");
        if (!_h.Locals.Contains(source)) return TypeReject("source-local-not-owned");
        if (!_h.Locals.Contains(destination)) return TypeReject("reload-local-not-owned");
        if (source.AddressTaken) return TypeReject("source-local-address-taken");
        if (destination.AddressTaken) return TypeReject("reload-local-address-taken");
        if (_phiVar.Values.Contains(source)) return TypeReject("source-local-is-phi");
        if (_phiVar.Values.Contains(destination)) return TypeReject("reload-local-is-phi");
        if (!_fieldTemps.TryGetValue(source, out sourceField)) return TypeReject("source-field-not-recorded");
        if (!_fieldTemps.TryGetValue(destination, out destinationField)) return TypeReject("reload-field-not-recorded");
        if (!ReferenceEquals(sourceField.Field, destinationField.Field)) return TypeReject("different-field-definition");
        if (sourceField.Field.Index < 0) return TypeReject("field-index-negative");
        if (sourceField.Field.Index >= _m.Fields.Length) return TypeReject("field-index-outside-model");
        if (!ReferenceEquals(_m.Fields[sourceField.Field.Index], sourceField.Field)) return TypeReject("field-definition-not-owned");
        if (sourceField.Object == null) return TypeReject("source-field-object-missing");
        if (destinationField.Object == null) return TypeReject("reload-field-object-missing");
        if (sourceField.Type == null) return TypeReject("source-field-type-missing");
        if (destinationField.Type == null) return TypeReject("reload-field-type-missing");
        if (!SameDispatchType(sourceField.Type, destinationField.Type)) return TypeReject("different-field-expression-types");
        if (firstValue.Type == null) return TypeReject("source-value-type-missing");
        if (secondValue.Type == null) return TypeReject("reload-value-type-missing");
        if (!SameDispatchType(firstValue.Type, sourceField.Type)) return TypeReject("source-value-field-type");
        if (!SameDispatchType(secondValue.Type, destinationField.Type)) return TypeReject("reload-value-field-type");
        if (sourceField.DeclaringType == null) return TypeReject("source-declaring-type-missing");
        if (destinationField.DeclaringType == null) return TypeReject("reload-declaring-type-missing");
        if (sourceField.Object.Type == null) return TypeReject("source-object-type-missing");
        if (destinationField.Object.Type == null) return TypeReject("reload-object-type-missing");
        if (!SameDispatchType(sourceField.DeclaringType, sourceField.Object.Type)) return TypeReject("source-declaring-object-type");
        if (!SameDispatchType(destinationField.DeclaringType, destinationField.Object.Type)) return TypeReject("reload-declaring-object-type");
        if (sourceField.Object.Type.Definition is not { Namespace: "Cysharp.Threading.Tasks",
                Name: "UniTask" or "UniTask`1" }) return TypeReject("source-owner-kind");
        sourceInflation = ClosedInterfaceDispatchContract.InflateMember(_m, sourceField.Field.DeclaringType,
            sourceField.DeclaringType, sourceField.Field.Type, false, out sourceType);
        if (sourceInflation != true) return TypeReject("source-field-inflation");
        destinationInflation = ClosedInterfaceDispatchContract.InflateMember(_m, destinationField.Field.DeclaringType,
            destinationField.DeclaringType, destinationField.Field.Type, false, out destinationType);
        if (destinationInflation != true) return TypeReject("reload-field-inflation");
        if (!SameDispatchType(sourceField.Type, sourceType)) return TypeReject("source-field-inflated-type");
        if (!SameDispatchType(destinationField.Type, destinationType)) return TypeReject("reload-field-inflated-type");
        if (!SameDispatchType(sourceType, destinationType)) return TypeReject("different-inflated-types");
        if (!SameDispatchType(source.Type, sourceType)) return TypeReject("source-local-inflated-type");
        if (!SameDispatchType(destination.Type, destinationType)) return TypeReject("reload-local-inflated-type");
        if (!ClosedInterfaceDispatchContract.IsClosedInterface(_m, sourceType)) return TypeReject("inflated-type-not-closed-interface");

        // The original compiler copies between distinct Awaiter frame locals. Prove each
        // private layout and the actual native copy; equal field names/types alone do not suffice.
        InterfaceFramePath? sourcePath = InterfaceFrameArgumentPath(sourceField, 8);
        InterfaceFramePath? destinationPath = InterfaceFrameArgumentPath(destinationField, 8);
        if (sourcePath == null || destinationPath == null ||
            !TryInterfaceFrameAddress(first.In[0], out int sourceAddress, out HashSet<Node> sourceNodes) ||
            !TryInterfaceFrameAddress(second.In[0], out int destinationAddress, out HashSet<Node> destinationNodes) ||
            sourceAddress != (long)sourcePath.Start + sourcePath.Offset ||
            destinationAddress != (long)destinationPath.Start + destinationPath.Offset ||
            sourceAddress >= 0 || destinationAddress >= 0 ||
            (long)sourceAddress + 8 > 0 || (long)destinationAddress + 8 > 0 ||
            sourceAddress < (long)destinationAddress + 8 && destinationAddress < (long)sourceAddress + 8 ||
            _phiVar.Values.Contains(sourcePath.Variable) || _phiVar.Values.Contains(destinationPath.Variable) ||
            FrameConflicts.Any(offset => offset >= sourcePath.Start && offset < (long)sourcePath.Start + sourcePath.Size ||
                offset >= destinationPath.Start && offset < (long)destinationPath.Start + destinationPath.Size))
            return Reject("disjoint-frame-paths");

        static bool SameFieldPath(HExpr? left, HExpr? right) => (left, right) switch
        {
            (HLocal a, HLocal b) => ReferenceEquals(a.Variable, b.Variable),
            (HField a, HField b) => ReferenceEquals(a.Field, b.Field) && SameFieldPath(a.Object, b.Object),
            _ => false,
        };
        HAssign[] LocalWrites(HVar variable) => _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HLocal local && ReferenceEquals(local.Variable, variable)).ToArray();
        HAssign[] sourceWrites = LocalWrites(source), destinationWrites = LocalWrites(destination);
        CopiedInterfacePhiLoad? coalesced = null;
        if (destinationWrites.Length == 0 &&
            _copiedInterfacePhiLoads.TryGetValue((receiver, second), out var observed) &&
            ReferenceEquals(observed.Temporary, destination) &&
            CopiedInterfacePhiLoadCurrent(observed, destinationField))
        {
            coalesced = observed;
            destinationWrites = [observed.Retained];
        }
        if (sourceWrites.Length != 1 || destinationWrites.Length != 1 ||
            sourceWrites[0].Value is not HField sourceRead ||
            destinationWrites[0].Value is not HField destinationRead ||
            !ReferenceEquals(sourceRead, sourceField) || !ReferenceEquals(destinationRead, destinationField) ||
            sourceWrites[0].Address != first.Addr || destinationWrites[0].Address != second.Addr)
            return Reject("retained-load-assignments");

        HAssign[] copies = _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
            .Where(a => a.Target is HField field && ReferenceEquals(field.Field, destinationField.Field) &&
                SameFieldPath(field.Object, destinationField.Object) &&
                a.Value is HLocal value && ReferenceEquals(value.Variable, source)).ToArray();
        if (copies.Length != 1 || copies[0].Target is not HField copyTarget ||
            copyTarget.Type == null || copies[0].Value.Type == null ||
            !SameDispatchType(copyTarget.Type, destinationType) ||
            !SameDispatchType(copies[0].Value.Type!, sourceType))
            return Reject("retained-copy-assignment");
        HAssign copy = copies[0];
        Node[] nativeCopies = _fn.Blocks.SelectMany(b => b.Nodes).Where(n =>
            n is { Dead: false, Op: Op.Store, Aux: null, In.Length: 2 } &&
            n.Addr == copy.Address && ReferenceEquals(n.In[1], first) &&
            TryInterfaceFrameAddress(n.In[0], out int offset, out _) && offset == destinationAddress).ToArray();
        if (nativeCopies.Length != 1 || nativeCopies[0].Block is not { } copyBlock ||
            firstBlock.Scope != copyBlock.Scope || secondBlock.Scope != copyBlock.Scope ||
            phiBlock.Scope != copyBlock.Scope || search.Start.Scope != copyBlock.Scope)
            return Reject("native-copy-and-exception-scope");
        Node nativeCopy = nativeCopies[0];
        if (!TryInterfaceFrameAddress(nativeCopy.In[0], out _, out HashSet<Node> copyAddressNodes)) return Reject("native-copy-address");
        bool Precedes(Node a, Node b) => a.Block is { } ab && b.Block is { } bb &&
            (ReferenceEquals(ab, bb)
                ? ab.Nodes.IndexOf(a) >= 0 && ab.Nodes.IndexOf(a) < ab.Nodes.IndexOf(b)
                : _cfg.Dominates(ab, bb));
        int firstIndex = ReferenceEquals(receiver.In[0], first) ? 0 : 1;
        if (!Precedes(first, nativeCopy) || !Precedes(nativeCopy, second) ||
            !_cfg.Dominates(copyBlock, phiBlock) || !_cfg.Dominates(copyBlock, search.Start) ||
            !_cfg.Dominates(firstBlock, phiBlock.Preds[firstIndex]) ||
            !_cfg.Dominates(secondBlock, phiBlock.Preds[1 - firstIndex]))
            return Reject("predecessor-dominance-and-order");

        // Inspect all native paths that can reach the reload. Other known frame stores
        // may initialize adjacent fields, but a call, unknown store or overlapping write
        // can change the copied reference and must retain the original refusal.
        bool CopyReachesReload()
        {
            var reachesReload = new HashSet<Block>();
            var pending = new Stack<Block>(); pending.Push(secondBlock);
            while (pending.Count != 0)
            {
                Block block = pending.Pop();
                if (!reachesReload.Add(block)) continue;
                if (reachesReload.Count > 4096) return false;
                foreach (Block pred in block.Preds) pending.Push(pred);
            }
            if (!reachesReload.Contains(copyBlock)) return false;
            var visited = new HashSet<Block>(); pending.Push(copyBlock);
            while (pending.Count != 0)
            {
                Block block = pending.Pop();
                if (!reachesReload.Contains(block) || !visited.Add(block)) continue;
                if (visited.Count > 4096 || block.Scope != copyBlock.Scope) return false;
                int start = ReferenceEquals(block, copyBlock) ? block.Nodes.IndexOf(nativeCopy) + 1 : 0;
                int end = ReferenceEquals(block, secondBlock) ? block.Nodes.IndexOf(second) : block.Nodes.Count;
                if (start < 0 || end < start) return false;
                foreach (Node node in block.Nodes.Skip(start).Take(end - start))
                {
                    if (node.Dead) continue;
                    if (node.Op is Op.Call or Op.TailCall || node.Op == Op.Idiom &&
                        node.Imm == (long)IdiomKind.TryEntry) return false;
                    if (node.Op != Op.Store) continue;
                    if (node.Aux != null || node.In.Length != 2 ||
                        node.In[1].Type.Bytes() is not (1 or 2 or 4 or 8) ||
                        !TryInterfaceFrameAddress(node.In[0], out int offset, out _) ||
                        offset < (long)destinationAddress + 8 &&
                            destinationAddress < (long)offset + node.In[1].Type.Bytes()) return false;
                }
                if (!ReferenceEquals(block, secondBlock))
                    foreach (Block next in block.Succs) pending.Push(next);
            }
            return visited.Contains(secondBlock);
        }
        if (!CopyReachesReload()) return Reject("intervening-native-effect");

        HBlock? sourceHBlock = _hblock.Values.SingleOrDefault(b => b.Statements.Contains(sourceWrites[0]));
        HBlock? destinationHBlock = _hblock.Values.SingleOrDefault(b => b.Statements.Contains(destinationWrites[0]));
        HBlock? copyHBlock = _hblock.Values.SingleOrDefault(b => b.Statements.Contains(copy));
        Func<bool>? sourceLayout = CaptureInterfaceFrameLayoutMetadata(sourcePath.Type);
        Func<bool>? destinationLayout = CaptureInterfaceFrameLayoutMetadata(destinationPath.Type);
        if (sourceHBlock == null || destinationHBlock == null || copyHBlock == null ||
            sourceLayout == null || destinationLayout == null) return Reject("retained-blocks-and-layout");
        Func<bool>? hirRoute = CaptureCopiedInterfaceHirRoute(copyBlock, secondBlock);
        if (hirRoute == null) return Reject("retained-hir-control-route");
        InterfaceFrameReceiverNode[] snapshots = sourceNodes.Concat(destinationNodes).Concat(copyAddressNodes)
            .Concat([receiver, first, second, nativeCopy]).Distinct().Select(InterfaceFrameReceiverNode.Capture).ToArray();
        var graph = _fn.Blocks.Select(block =>
            (Block: block, block.Scope, Preds: block.Preds.ToArray(), Succs: block.Succs.ToArray())).ToArray();

        static bool SameFramePath(InterfaceFramePath? current, InterfaceFramePath original) =>
            current != null && ReferenceEquals(current.Root, original.Root) &&
            ReferenceEquals(current.Variable, original.Variable) &&
            ReferenceEquals(current.Type, original.Type) && current.Start == original.Start &&
            current.Offset == original.Offset && current.Size == original.Size &&
            current.Fields.SequenceEqual(original.Fields);
        bool Escaped(HVar variable) => _hblock.Values.SelectMany(b => b.Statements).Any(statement =>
        {
            bool found = false;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf { Target: HLocal local } &&
                    ReferenceEquals(local.Variable, variable)) found = true;
                if (expression is HCachedDelegate cache && (!cache.Cache.Field.IsStatic || cache.Cache.Object != null))
                    found = true;
            });
            return found;
        });
        bool HirCopyReachesReload()
        {
            var reverse = new HashSet<Block>();
            var pending = new Stack<Block>(); pending.Push(secondBlock);
            while (pending.Count != 0)
            {
                Block block = pending.Pop();
                if (!reverse.Add(block)) continue;
                if (reverse.Count > 4096) return CurrentReject("hir-reload-predecessor-limit");
                foreach (Block predecessor in block.Preds) pending.Push(predecessor);
            }
            var visited = new HashSet<Block>(); pending.Push(copyBlock);
            while (pending.Count != 0)
            {
                Block block = pending.Pop();
                if (!reverse.Contains(block) || !visited.Add(block)) continue;
                if (visited.Count > 4096 || !_hblock.TryGetValue(block, out HBlock? emitted))
                    return CurrentReject("hir-reload-block-map");
                int start = ReferenceEquals(block, copyBlock) ? emitted.Statements.IndexOf(copy) + 1 : 0;
                int end = ReferenceEquals(block, secondBlock)
                    ? emitted.Statements.IndexOf(destinationWrites[0]) : emitted.Statements.Count;
                if (start < 0 || end < start) return CurrentReject("hir-reload-statement-range", emitted);
                foreach (HStmt statement in emitted.Statements.Skip(start).Take(end - start))
                {
                    if (statement is HAssign write)
                    {
                        if (write.Target is HLocal local && ReferenceEquals(local.Variable, destinationPath.Variable))
                            return CurrentReject("hir-whole-frame-write", emitted, statement, write.Target);
                        if (write.Target is HField field)
                        {
                            InterfaceFramePath? path = InterfaceFrameArgumentPath(field, 1);
                            if (path == null || path.Fields.Length == 0)
                                return CurrentReject("hir-frame-write-layout", emitted, statement, field);
                            if ((long)path.Start + path.Offset < (long)destinationAddress + 8 &&
                                destinationAddress < (long)path.Start + path.Offset + path.Fields[0].Size)
                                return CurrentReject("hir-overlapping-frame-write", emitted, statement, field);
                        }
                    }
                    HExpr? effect = null;
                    FinallyFolding.Visit(statement, expression =>
                    {
                        if (expression is HCall or HNewObject or HCachedDelegate ||
                            expression is HOpaque opaque && !IsClassInitializationValue(block, statement, opaque)) effect ??= expression;
                    });
                    if (effect != null) return CurrentReject("hir-intervening-expression", emitted, statement, effect);
                }
                if (!ReferenceEquals(block, secondBlock))
                    foreach (Block next in block.Succs) pending.Push(next);
            }
            return visited.Contains(secondBlock) || CurrentReject("hir-reload-unreached");
        }
        bool Current()
        {
            // Same guards and evaluation order as the original conjunction. These
            // first-subgate events only explain an existing false result.
            if (!sourceLayout()) return CurrentReject("source-layout");
            if (!destinationLayout()) return CurrentReject("reload-layout");
            if (!snapshots.All(node => node.Unchanged(_fn))) return CurrentReject("native-source-copy-shape");
            if (!_fn.Blocks.SequenceEqual(graph.Select(item => item.Block))) return CurrentReject("native-block-set");
            if (graph.Any(item => item.Block.Scope != item.Scope ||
                !item.Block.Preds.SequenceEqual(item.Preds) || !item.Block.Succs.SequenceEqual(item.Succs)))
                return CurrentReject("native-cfg-scope");
            if (!_hblock.TryGetValue(firstBlock, out HBlock? currentSourceBlock) ||
                !ReferenceEquals(currentSourceBlock, sourceHBlock)) return CurrentReject("source-owner-block");
            if (!_hblock.TryGetValue(secondBlock, out HBlock? currentDestinationBlock) ||
                !ReferenceEquals(currentDestinationBlock, destinationHBlock)) return CurrentReject("reload-owner-block");
            if (!_hblock.TryGetValue(copyBlock, out HBlock? currentCopyBlock) ||
                !ReferenceEquals(currentCopyBlock, copyHBlock)) return CurrentReject("copy-owner-block");
            if (!sourceHBlock.Statements.Contains(sourceWrites[0]) ||
                !destinationHBlock.Statements.Contains(destinationWrites[0]) || !copyHBlock.Statements.Contains(copy))
                return CurrentReject("retained-hir-statements");
            if (!InterfaceHirStatementReachable(sourceHBlock, sourceWrites[0]) ||
                !InterfaceHirStatementReachable(copyHBlock, copy) ||
                !InterfaceHirStatementReachable(destinationHBlock, destinationWrites[0]))
                return CurrentReject("hir-dependency-after-terminator");
            if (ReferenceEquals(sourceHBlock, copyHBlock) &&
                sourceHBlock.Statements.IndexOf(sourceWrites[0]) >= copyHBlock.Statements.IndexOf(copy) ||
                ReferenceEquals(copyHBlock, destinationHBlock) &&
                copyHBlock.Statements.IndexOf(copy) >= destinationHBlock.Statements.IndexOf(destinationWrites[0]))
                return CurrentReject("hir-source-copy-reload-order");
            if (!hirRoute()) return CurrentReject("hir-control-route");
            if (!LocalWrites(source).SequenceEqual(sourceWrites)) return CurrentReject("source-local-writes");
            if (coalesced == null)
            {
                if (!LocalWrites(destination).SequenceEqual(destinationWrites)) return CurrentReject("reload-local-writes");
            }
            else if (LocalWrites(destination).Length != 0 || !CopiedInterfacePhiLoadCurrent(coalesced, destinationField))
                return CurrentReject("coalesced-reload-provenance");
            if (!_h.Locals.Contains(source) || coalesced == null && !_h.Locals.Contains(destination))
                return CurrentReject("retained-local-owners");
            if (!SameDispatchType(source.Type, sourceType) || !SameDispatchType(destination.Type, destinationType))
                return CurrentReject("source-reload-local-types");
            if (source.AddressTaken || destination.AddressTaken) return CurrentReject("source-reload-address-taken");
            if (_phiVar.Values.Contains(source) || _phiVar.Values.Contains(destination))
                return CurrentReject("source-reload-phi-identity");
            if (!ReferenceEquals(sourceWrites[0].Value, sourceField) || !ReferenceEquals(destinationWrites[0].Value, destinationField))
                return CurrentReject("source-reload-read-values");
            if (sourceWrites[0].Address != first.Addr || destinationWrites[0].Address != second.Addr)
                return CurrentReject("source-reload-read-pcs");
            if (sourceWrites[0].Target.Type == null || destinationWrites[0].Target.Type == null ||
                !SameDispatchType(sourceWrites[0].Target.Type!, sourceType) ||
                !SameDispatchType(destinationWrites[0].Target.Type!, destinationType))
                return CurrentReject("source-reload-target-types");
            if (!_fieldTemps.TryGetValue(source, out HField? currentSource) || !ReferenceEquals(currentSource, sourceField))
                return CurrentReject("source-field-temporary");
            if (!_fieldTemps.TryGetValue(destination, out HField? currentDestination) ||
                !ReferenceEquals(currentDestination, destinationField)) return CurrentReject("reload-field-temporary");
            if (!_sem.TryGetValue(first, out Sem? currentFirst) ||
                currentFirst is not SVal { Expr: HLocal currentFirstLocal } ||
                !ReferenceEquals(currentFirstLocal.Variable, source) ||
                currentFirstLocal.Type == null || !SameDispatchType(currentFirstLocal.Type, sourceType))
                return CurrentReject("source-semantic-local");
            if (!_sem.TryGetValue(second, out Sem? currentSecond) ||
                currentSecond is not SVal { Expr: HLocal currentSecondLocal } ||
                !ReferenceEquals(currentSecondLocal.Variable, destination) ||
                currentSecondLocal.Type == null || !SameDispatchType(currentSecondLocal.Type, destinationType))
                return CurrentReject("reload-semantic-local");
            if (!SameFramePath(InterfaceFrameArgumentPath(sourceField, 8), sourcePath))
                return CurrentReject("source-frame-path");
            if (!SameFramePath(InterfaceFrameArgumentPath(destinationField, 8), destinationPath))
                return CurrentReject("reload-frame-path");
            if (!ReferenceEquals(copy.Target, copyTarget) || !SameFieldPath(copyTarget.Object, destinationField.Object))
                return CurrentReject("copy-object-path");
            if (!ReferenceEquals(copyTarget.Field, destinationField.Field) || copy.Address != nativeCopy.Addr)
                return CurrentReject("copy-field-pc");
            if (copy.Value is not HLocal copyValue || !ReferenceEquals(copyValue.Variable, source))
                return CurrentReject("copy-source-value");
            if (copyTarget.Type == null || copy.Value.Type == null ||
                !SameDispatchType(copyTarget.Type, destinationType) || !SameDispatchType(copy.Value.Type!, sourceType))
                return CurrentReject("copy-assignment-types");
            if (FrameConflicts.Any(offset => offset >= sourcePath.Start && offset < (long)sourcePath.Start + sourcePath.Size ||
                offset >= destinationPath.Start && offset < (long)destinationPath.Start + destinationPath.Size))
                return CurrentReject("frame-conflict");
            if (Escaped(source)) return CurrentReject("source-address-escape");
            if (Escaped(destination)) return CurrentReject("reload-address-escape");
            if (!CopyReachesReload()) return CurrentReject("native-intervening-effect");
            if (!HirCopyReachesReload()) return false;
            if (!Precedes(first, nativeCopy) || !Precedes(nativeCopy, second))
                return CurrentReject("native-copy-reload-order");
            if (!_cfg.Dominates(copyBlock, phiBlock) || !_cfg.Dominates(copyBlock, search.Start))
                return CurrentReject("copy-dominance");
            return true;
        }

        var captured = new ExactFrameInterfaceReceiverWitness(sourceType, Current);
        if (!captured.Unchanged()) return Reject("fresh-copy-witness");
        declared = sourceType;
        witness = captured;
        return true;
    }

    private bool IncomingInterfaceArgument(Node receiver, HArg argument, TypeSig type)
    {
        if (receiver.Op != Op.Param || !_abi.Known || _abi.UsesFullySharedRuntime ||
            _abi.UsesFullySharedReturnBuffer) return false;
        AbiParam[] parameters = _abi.Params.Where(p => argument.Index < 0
            ? p.Role == ParamRole.This : p.Role == ParamRole.Argument && p.ArgumentIndex == argument.Index).ToArray();
        if (parameters.Length != 1 || parameters[0] is not
            { Pass: PassKind.Integer, Count: 1, Size: 8, Position: >= 0 and <= 7, Type: { } original } parameter ||
            !SameDispatchType(original, type)) return false;
        // An ABI register value cannot be the writable address of an argument slot.
        // Byref/stack/indirect parameters and annotations on unrelated SSA nodes fail.
        return _fn.Params.TryGetValue(parameter.Position, out Node? incoming) && ReferenceEquals(incoming, receiver);
    }

    private bool UnwrittenInterfaceArgument(HArg argument)
    {
        bool escaped = false;
        foreach (HBlock block in _hblock.Values)
        foreach (HStmt statement in block.Statements)
        {
            if (statement is HAssign { Target: HArg target } && target.Index == argument.Index) return false;
            FinallyFolding.Visit(statement, expression =>
            {
                if (expression is HAddressOf { Target: HArg address } && address.Index == argument.Index)
                    escaped = true;
            });
        }
        return !escaped;
    }

    private bool InterfaceSnapshotPrecedesSearch(Node definition, RetainedInterfaceSearchProof.Match search)
    {
        if (definition.Dead || definition.Block is not { } from ||
            !_cfg.IsReachable(from) || !_cfg.IsReachable(search.Start)) return false;
        if (from.Scope != search.Start.Scope) return InterfaceSnapshotAcrossTryEntry(definition, search);
        if (!ReferenceEquals(from, search.Start)) return _cfg.Dominates(from, search.Start);
        if (!_position.TryGetValue(definition, out int before)) return false;
        // Find the class load already bound by RetainedInterfaceSearchProof. This
        // merely checks that the captured managed receiver was produced before it.
        Node[] reads = search.Start.Nodes.Where(n => !n.Dead &&
            n is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
            ReferenceEquals(n.In[0], search.Receiver)).ToArray();
        return reads.Length > 0 && reads.All(n => _position.TryGetValue(n, out int at) && before < at);
    }

    private bool ExactInterfaceSnapshotSource(Node receiver, Node definition, HVar variable,
        HExpr expression, TypeSig type, out ExactFrameInterfaceReceiverWitness? frameSource,
        out ExactArrayElementInterfaceReceiverWitness? arrayElementSource)
    {
        frameSource = null;
        arrayElementSource = null;
        if (_runtimeInterfaceCastSources.TryGetValue(receiver, out var runtimeCast) &&
            runtimeCast.Matches(receiver, definition, variable, expression, type)) return true;
        if (expression is HField field)
        {
            if (receiver.Op != Op.Load || !_fieldTemps.TryGetValue(variable, out HField? captured) ||
                !ReferenceEquals(captured, field) || field.Field.Index < 0 ||
                field.Field.Index >= _m.Fields.Length || !ReferenceEquals(_m.Fields[field.Field.Index], field.Field))
                return false;
            if (ExactDispatchFieldType(field, 0) is { } original && SameDispatchType(original, type)) return true;
            frameSource = CaptureInterfaceFrameReceiver(receiver, variable, field, type);
            if (frameSource != null) return true;
            arrayElementSource = CaptureInterfaceArrayElementReceiver(receiver, variable, field, type);
            return arrayElementSource != null;
        }
        if (expression is HElement element)
        {
            TypeSig? array = DispatchOperandType(element.Array);
            TypeSig? original = array switch
            {
                SzArraySig a => a.ElementType,
                ArraySig a => a.ElementType,
                _ => null
            };
            return receiver.Op == Op.Load && original != null &&
                SameDispatchType(original, type) && element.Array.Type != null &&
                SameDispatchType(array!, element.Array.Type);
        }
        if (expression is not HCall call || receiver.Op != Op.Proj ||
            call.Constrained != null ||
            call.Alternatives.Count != 0 || call.ReceiverIndependentTarget != null ||
            !ChosenCalls.TryGetValue(definition, out var chosen) || chosen.Shift != 0 ||
            !ReferenceEquals(chosen.Method, call.Method) ||
            !ReferenceEquals(chosen.Abi, _p.Abi.For(call.Method,
                call.DeclaringType is GenericInstSig owner ? owner.Arguments : [], call.MethodArguments)) || !chosen.Abi.Known ||
            chosen.Abi.Return != ReturnKind.Integer || chosen.Abi.ReturnSize != 8 ||
            !SameDispatchType(chosen.Abi.ReturnType, type)) return false;
        if (call.MethodArguments.Length != 0 || call.Method.IsGenericDefinition ||
            _tryEntryInterfaceReceiverSources.Keys.Any(key => ReferenceEquals(key.Receiver, receiver)))
        {
            if (_closedInterfaceProducerReturns.TryGetValue(receiver, out var captured))
                return captured.Same(call, chosen.Abi, type) && captured.Current;
            ClosedInterfaceProducerReturn.Witness? proof = ClosedInterfaceProducerReturn.Capture(
                _fn, receiver, _m, call, chosen.Abi, type);
            if (proof == null) return false;
            _closedInterfaceProducerReturns.Add(receiver, proof);
            return true;
        }
        return ClosedInterfaceDispatchContract.InflateMember(_m, call.Method.DeclaringType, call.DeclaringType,
            call.Method.ReturnType, false, out TypeSig result) && SameDispatchType(result, type);
    }
}
