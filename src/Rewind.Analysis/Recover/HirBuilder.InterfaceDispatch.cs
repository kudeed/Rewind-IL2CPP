using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    /// <summary>
    /// Recover only the invocation after a complete retained exact-interface search. The search,
    /// its miss call, native observation and any remaining gaps stay at their original positions.
    /// No contract of the miss helper's variance/RCW/failure descendants is inferred here.
    /// </summary>
    private bool TryEmitRetainedInterfaceDispatch(Node call, bool tail)
    {
        ClosedIncomingInterfaceUse? previous = _closedIncomingInterfaceUse;
        _closedIncomingInterfaceUse = new();
        try { return TryEmitRetainedInterfaceDispatchCore(call, tail); }
        finally { _closedIncomingInterfaceUse = previous; }
    }

    private bool TryEmitRetainedInterfaceDispatchCore(Node call, bool tail)
    {
        if (tail != (call.Op == Op.TailCall) || _ptr != 8 || _m.Image.Arch != Rewind.Binary.CpuArch.Arm64)
            return InterfaceDispatchRefused(call, "profile");
        if (RetainedInterfaceSearchProof.FindObserved(call, _p.Klass, _p.Helpers.KindAt, _fn,
                out RetainedInterfaceSearchObservation searchObservation) is not { } search)
            return InterfaceDispatchRefused(call, "search", searchObservation: searchObservation);
        if (!_cfg.Dominates(search.Start, call.Block!)) return InterfaceDispatchRefused(call, "dominance", search);
        if (Peek(search.Interface) is not SKlass { Type: { } interfaceType } ||
            !ClosedInterfaceDispatchContract.IsClosedInterface(_m, interfaceType) ||
            interfaceType.Definition is not { } iface) return InterfaceDispatchRefused(call, "interface", search);

        // A declared interface proves a dynamic interface contract; it does not identify
        // a concrete receiver or permit weakening the original sealed-class proof.
        bool declaredReceiver = TryBindDeclaredInterfaceInvocation(call, search, interfaceType,
            out MethodDef method, out MethodAbi abi, out ClosedInterfaceDispatchContract? binding);
        if (!declaredReceiver)
        {
            if (interfaceType is not TypeDefSig || iface.IsGenericDefinition ||
                _m.FindType("System.Object") is not { } objectRoot ||
                ExactInterfaceReceiver(search.Receiver) is not TypeDefSig receiverType ||
                !ManagedClassIsInstProof.ClosedClass(receiverType, objectRoot)) return InterfaceDispatchRefused(call, "receiver", search);
            TypeDef concrete = receiverType.Definition;
            if (concrete.IsAbstract) return InterfaceDispatchRefused(call, "abstract-receiver", search);
            MethodDef[] slots = iface.Methods.Where(m => m.HasSlot && m.Slot == search.Slot).ToArray();
            var offsets = concrete.InterfaceOffsets.Where(o => SameDispatchType(o.Interface, interfaceType)).ToArray();
            if (slots.Length != 1 || offsets.Length != 1 || offsets[0].Offset < 0 ||
                (long)offsets[0].Offset + search.Slot >= concrete.VTable.Length) return InterfaceDispatchRefused(call, "concrete-slot", search);
            method = slots[0];
            var (implementation, instantiation) = _m.DecodeVTableEntry(concrete.VTable[offsets[0].Offset + search.Slot]);
            if (method.IsStatic || !method.IsVirtual || method.IsGenericDefinition || method.IsConstructor ||
                implementation == null || instantiation != null || implementation.IsStatic || !implementation.IsVirtual || implementation.IsAbstract ||
                implementation.IsGenericDefinition || implementation.DeclaringType.IsGenericDefinition ||
                implementation.DeclaringType.IsValueType || implementation.AdjustorThunk != 0 ||
                !SameDispatchSignature(method, implementation)) return InterfaceDispatchRefused(call, "implementation", search);
            abi = _p.Abi.For(method, [], []);
            MethodAbi implemented = _p.Abi.For(implementation, [], []);
            if (!SameDispatchAbi(abi, implemented)) return InterfaceDispatchRefused(call, "implementation-abi", search, abi);
        }
        if (!abi.Known || abi.UsesFullySharedRuntime || abi.UsesFullySharedReturnBuffer || abi.ReturnBuffer != null ||
            abi.Return is not (ReturnKind.Void or ReturnKind.Integer or ReturnKind.StructInRegisterPair or ReturnKind.FloatAggregate or ReturnKind.Float or ReturnKind.Double) ||
            abi.This is not { Position: 0, Pass: PassKind.Integer, Count: 1 } ||
            abi.Params.Count(p => p.Role == ParamRole.MethodInfo) != 1) return InterfaceDispatchRefused(call, "abi", search, abi);
        AbiParam descriptor = abi.Params.Single(p => p.Role == ParamRole.MethodInfo);
        if (descriptor.Pass != PassKind.Integer || descriptor.Count != 1 || descriptor.Position is < 1 or > 7 ||
            RetainedInterfaceSearchProof.Argument(call, descriptor.Position) is not { } info ||
            !RetainedInterfaceSearchProof.MethodInfo(info, search.Entry) ||
            !ReferenceEquals(info.Block, call.Block) || !_position.TryGetValue(info, out int infoAt) ||
            !_position.TryGetValue(call, out int callAt) || infoAt >= callAt)
            return InterfaceDispatchRefused(call, "descriptor", search, abi);
        if (tail ? !DispatchExactTailReturn(call, abi) : !DispatchReturnLanes(call, abi))
        {
            if (!tail && declaredReceiver && binding != null)
                RememberDeclaredInterfacePrimary(call, search, interfaceType, method, abi, binding, info);
            return InterfaceDispatchRefused(call, "return-lanes", search, abi);
        }
        if (!tail && !DispatchReturnLayout(call, abi)) return InterfaceDispatchRefused(call, "return-layout", search, abi);
        if (!ExactRetainedInterfaceContext(binding, info)) return InterfaceDispatchRefused(call, "context", search, abi);
        if (call.Block!.Nodes.Take(callAt).Any(n => !n.Dead && n.Op == Op.Load &&
                !ReferenceEquals(n, search.FunctionPointer) && !ReferenceEquals(n, info) &&
                !UntakenSpeculativeStackInput(call, n, abi))) return InterfaceDispatchRefused(call, "join-loads", search, abi);

        // A scalar FP argument uses its own register bank. Bind the exact closed
        // declaration before touching either bank; integer-only paths keep their
        // existing receiver/argument proofs and aggregate-return support.
        if (abi.Params.Any(p => p.Pass == PassKind.Float))
        {
            binding ??= ClosedInterfaceDispatchContract.Select(_m, interfaceType, interfaceType, search.Slot);
            if (binding == null || !InterfaceRegisterParameters.Proves(method, abi, binding))
                return InterfaceDispatchRefused(call, "parameter-banks", search, abi);
        }
        var consumed = new HashSet<Node> { call.In[0], search.Receiver, info };
        foreach (AbiParam parameter in abi.Params)
        {
            if (parameter.Role != ParamRole.Argument) continue;
            if (parameter.Pass == PassKind.Float)
            {
                if (binding == null || !DispatchFloatingArgument(call, parameter, binding, consumed))
                    return InterfaceDispatchRefused(call, "floating-argument", search, abi);
                continue;
            }
            if (parameter.Pass != PassKind.Integer || parameter.Count != 1 || parameter.Position is < 1 or > 7 ||
                parameter.Type == null ||
                RetainedInterfaceSearchProof.Argument(call, parameter.Position) is not { } argument ||
                !(parameter.Type is ByRefSig
                    ? binding != null && (DispatchForwardedByRefArgument(call, argument, parameter, binding) ||
                        DispatchOutReferenceArgument(call, argument, parameter, binding))
                    : TypedEnumDispatchArgument(call, argument, parameter, binding) ||
                        DispatchArgument(argument, parameter.Type))) return InterfaceDispatchRefused(call, "argument", search, abi);
            consumed.Add(argument);
        }
        // Unknown CallInfo retains a physical register snapshot. Extra integer/FP registers are
        // not additional ABI arguments. Accept them only when dropping their value use cannot
        // drop a deferred producer; an already materialized producer remains in the original IR.
        foreach (Node snapshot in call.In)
            if (!consumed.Contains(snapshot) && !RetainedSnapshot(snapshot, []) &&
                !UntakenSpeculativeStackInput(call, snapshot, abi)) return InterfaceDispatchRefused(call, "snapshot", search, abi);
        if (!BindClosedIncomingInterfaceArguments(binding))
            return InterfaceDispatchRefused(call, "closed-incoming-argument", search, abi);

        // Binding the invocation must not erase the original pointer/descriptor reads. Both
        // remain in native order; the proved join prefix contains no other native effect or read.
        // Already materialized values are merely read again as locals, never reevaluated.
        foreach (Node read in new[] { search.FunctionPointer, info }.OrderBy(n => _position[n]))
            Emit(new HEval(Value(read)), read.Addr);

        int problemsBeforeInvocation = _h.Problems.Count;
        BuildCall(call, method, binding?.ClassArguments ?? [], [], isVirtual: true, tail: tail, alternatives: null,
            skipFirst: false, receiverOverride: search.Receiver);
        if (_h.Problems.Count == problemsBeforeInvocation)
            RecordTypedInterfaceSearchCollapse(call, search, interfaceType, method, abi, binding);
        // Tail transfers have no consumer projection and no continuation. The
        // existing snapshot-trim/rebuild protocol is for ordinary calls only.
        if (!tail && _h.Problems.Count == problemsBeforeInvocation)
        {
            RecordTypedInterfaceFloatingSnapshot(call, method, abi, binding);
            RecordTypedInterfaceStackSnapshot(call, method, abi, binding);
        }
        _h.Notes.Add($"typed interface invocation at 0x{call.Addr:X}: {interfaceType.DisplayName} slot {search.Slot}; " +
            (declaredReceiver ? "declared interface receiver; " : "") + "exact search and miss effect retained");
        return true;
    }

    private TypeSig? ExactInterfaceReceiver(Node receiver)
    {
        if (Peek(receiver) is SNewObject { Constructed: true, Type: TypeDefSig fresh } &&
            !fresh.Definition.IsGenericDefinition) return fresh;
        if (Peek(receiver) is not SVal { Expr: { } expression }) return null;
        TypeSig? declared = DispatchOperandType(expression);
        return declared is TypeDefSig { Definition: { IsSealed: true, IsGenericDefinition: false } } &&
            expression.Type != null && SameDispatchType(declared, expression.Type) ? declared : null;
    }

    private bool ExactRetainedInterfaceContext(ClosedInterfaceDispatchContract? binding, Node info)
    {
        if (binding == null) return true;
        if (!binding.Unchanged()) return false;
        // BuildCall normally recovers type arguments again from a MethodInfo or constrained
        // record. Such a record cannot replace this independently bound closed contract.
        Sem descriptor = Peek(info);
        if (descriptor is SConstrained) return false;
        return descriptor is not SMethod { Inst: { } inst } method ||
            !ReferenceEquals(method.Method, binding.Method) ||
            inst.MethodArguments.Length == 0 && inst.ClassArguments.SequenceEqual(binding.ClassArguments);
    }

    private TypeSig? DispatchOperandType(HExpr expression, int depth = 0)
    {
        if (depth >= 16) return null;
        return expression switch
        {
            HLocal local => local.Variable.Type,
            HArg arg => DispatchIncomingArgumentType(arg),
            HField field => ExactDispatchFieldType(field, depth),
            HCall c when c.MethodArguments.Length == 0 && !c.Method.IsGenericDefinition &&
                ClosedInterfaceDispatchContract.InflateMember(_m, c.Method.DeclaringType, c.DeclaringType,
                    c.Method.ReturnType, true, out TypeSig result) => result,
            HConst => expression.Type,
            _ => null,
        };
    }

    private TypeSig? ExactDispatchFieldType(HField field, int depth, HashSet<HVar>? active = null)
    {
        active ??= [];
        if (depth >= 16 || field.Field.Index < 0 || field.Field.Index >= _m.Fields.Length ||
            !ReferenceEquals(_m.Fields[field.Field.Index], field.Field)) return null;
        if (!ClosedInterfaceDispatchContract.InflateMember(_m, field.Field.DeclaringType, field.DeclaringType,
                field.Field.Type, false, out TypeSig type)) return null;
        _closedIncomingInterfaceUse?.Fields.Add(field);
        if (field.DeclaringType is GenericInstSig owner && field.Field.Type.ContainsGenericParameter)
        {
            // A raw !0 is owned by this exact field's declaring type. In addition to the
            // original typed-load witness, bind the captured object's constructed context;
            // a foreign same-position !0, wrong owner, or annotation alone is insufficient.
            if (field.Object == null || DispatchOwnerSourceType(field.Object, depth + 1, active) is not { } actual ||
                field.Object.Type == null || !SameDispatchType(actual, owner) ||
                !SameDispatchType(actual, field.Object.Type)) return null;
        }
        return type;
    }

    private TypeSig? DispatchOwnerSourceType(HExpr expression, int depth, HashSet<HVar> active)
    {
        if (depth >= 16) return null;
        TypeSig? type;
        if (expression is HArg argument)
            type = DispatchIncomingArgumentType(argument);
        else if (expression is HField field)
            type = ExactDispatchFieldType(field, depth + 1, active);
        else if (expression is HLocal local)
        {
            HVar variable = local.Variable;
            if (variable.Type == null || variable.AddressTaken || _phiVar.Values.Contains(variable) || !active.Add(variable)) return null;
            try
            {
                HAssign[] writes = _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Where(a => a.Target is HLocal target && ReferenceEquals(target.Variable, variable)).ToArray();
                if (writes.Length != 1 || writes[0].Target.Type is not { } targetType ||
                    !SameDispatchType(targetType, variable.Type)) return null;
                HAssign write = writes[0];
                bool escaped = false;
                foreach (HStmt statement in _hblock.Values.SelectMany(b => b.Statements))
                    FinallyFolding.Visit(statement, value =>
                    {
                        if (value is HAddressOf { Target: HLocal address } && ReferenceEquals(address.Variable, variable))
                            escaped = true;
                    });
                if (escaped) return null;
                // _fieldTemps is recorded only by Materialize for this original typed native
                // load. An arbitrary HLocal/HVar.Type annotation is not an owner witness.
                if (write.Value is HField original)
                {
                    if (!_fieldTemps.TryGetValue(variable, out HField? captured) ||
                        !ReferenceEquals(captured, original) ||
                        !_sem.Any(pair => pair.Key.Op == Op.Load && pair.Key.Addr == write.Address &&
                            DeclaredInterfaceDispatchProof.ImmutableSource(_fn, pair.Key) &&
                            pair.Value is SVal { Expr: HLocal value } && ReferenceEquals(value.Variable, variable))) return null;
                    type = ExactDispatchFieldType(original, depth + 1, active);
                }
                else if (write.Value is HCall producer && producer.MethodArguments.Length == 0 &&
                    !producer.Method.IsGenericDefinition && producer.Constrained == null &&
                    producer.Alternatives.Count == 0 && producer.ReceiverIndependentTarget == null &&
                    ClosedInterfaceDispatchContract.InflateMember(_m, producer.Method.DeclaringType, producer.DeclaringType,
                        producer.Method.ReturnType, false, out TypeSig result))
                {
                    MethodAbi expected = _p.Abi.For(producer.Method,
                        producer.DeclaringType is GenericInstSig owner ? owner.Arguments : [], []);
                    if (!expected.Known || expected.UsesFullySharedRuntime || expected.UsesFullySharedReturnBuffer ||
                        expected.ReturnBuffer != null || expected.Return is not (ReturnKind.Integer or ReturnKind.StructInRegisterPair) ||
                        !_sem.Any(pair => pair.Key is { Op: Op.Proj, In.Length: 1 } projection &&
                            (projection.Imm == CallResult.IntReturn || expected.Return == ReturnKind.StructInRegisterPair &&
                                projection.Imm == CallResult.IntReturn2) &&
                            projection.In[0] is { Op: Op.Call } call && call.Addr == write.Address &&
                            DeclaredInterfaceDispatchProof.ImmutableSource(_fn, projection) &&
                            pair.Value is SVal { Expr: HLocal value } && ReferenceEquals(value.Variable, variable) &&
                            ChosenCalls.TryGetValue(call, out var chosen) && chosen.Shift == 0 &&
                            ReferenceEquals(chosen.Method, producer.Method) && ReferenceEquals(chosen.Abi, expected))) return null;
                    type = result;
                }
                else return null;
                if (type == null || !SameDispatchType(variable.Type, type)) return null;
            }
            finally { active.Remove(variable); }
        }
        else return null;
        return type != null && expression.Type != null && SameDispatchType(type, expression.Type) ? type : null;
    }

    private bool DispatchArgument(Node argument, TypeSig expected)
    {
        if (expected is not PrimitiveSig && !ManagedClassIsInstProof.ClosedReference(expected)) return false;
        if (expected is PrimitiveSig p && p.Element is not (Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
            Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
            Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
            Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.Object or Il2CppTypeEnum.String)) return false;
        if (ConstantIntegerDispatchArgument(argument, expected) || BooleanChoiceDispatchArgument(argument, expected) ||
            NarrowIntegerDispatchArgument(argument, expected)) return true;
        if (Peek(argument) is not SVal { Expr: HArg or HLocal or HConst } value ||
            DispatchOperandType(value.Expr) is not { } actual || value.Expr.Type == null ||
            !SameDispatchType(actual, value.Expr.Type)) return false;
        if (IsReference(expected))
            return value.Expr is HConst { Value: null } ||
                ManagedClassIsInstProof.ClosedReference(actual) && IsAssignable(actual, expected);
        return SameDispatchType(actual, expected);
    }

    // A native BR after the retained exact-interface search returns directly
    // to the caller's caller. Admit only the identical scalar/void managed
    // return contract, with no surviving projection, buffer, EH or successor.
    // All existing receiver, interface identity, descriptor, argument and
    // original effect checks remain mandatory. FinishCall emits the return.
    private bool DispatchExactTailReturn(Node call, MethodAbi abi)
    {
        if (call is not { Dead: false, Op: Op.TailCall, Block: { } block } ||
            !ReferenceEquals(block.Terminator, call) || block.Scope != -1 || block.Succs.Count != 0 ||
            !abi.Known || !_abi.Known || abi.UsesFullySharedRuntime || _abi.UsesFullySharedRuntime ||
            abi.UsesFullySharedReturnBuffer || _abi.UsesFullySharedReturnBuffer ||
            abi.ReturnBuffer != null || _abi.ReturnBuffer != null ||
            abi.Return is not (ReturnKind.Void or ReturnKind.Integer or ReturnKind.Float or ReturnKind.Double) ||
            abi.Return != _abi.Return || abi.ReturnSize != _abi.ReturnSize ||
            abi.ReturnCount != _abi.ReturnCount || abi.ReturnIsDouble != _abi.ReturnIsDouble ||
            abi.ReturnType.ContainsGenericParameter || _abi.ReturnType.ContainsGenericParameter ||
            !SameDispatchType(abi.ReturnType, _abi.ReturnType)) return false;

        // No return-lane reinterpretation (including one-word value types).
        // The original managed return type itself must carry the same value.
        if (abi.Return != ReturnKind.Void &&
            (abi.ReturnType is ByRefSig or PointerSig || IsStructType(abi.ReturnType))) return false;
        return !_uses.TryGetValue(call, out List<Node>? users) || users.All(n => n.Dead);
    }

    private bool DispatchReturnLanes(Node call, ReturnKind kind)
    {
        // Narrow caller-specific helper contracts only prove void or one integer
        // return lane. Floating-point and aggregate callers must supply their full
        // MethodAbi to the overload below, which validates their physical layout.
        if (kind is not (ReturnKind.Void or ReturnKind.Integer)) return false;
        Node[] used = _uses.TryGetValue(call, out List<Node>? users)
            ? users.Where(n => n.Op == Op.Proj && IsUsed(n)).Distinct().ToArray() : [];
        if (used.Select(n => n.Imm).Distinct().Count() != used.Length) return false;
        Dictionary<int, Node> captured = Projections(call);
        foreach (Node projection in used)
            if (kind == ReturnKind.Void || projection.Imm != CallResult.IntReturn ||
                projection.Type != VT.I64 ||
                !captured.TryGetValue((int)projection.Imm, out Node? bound) ||
                !ReferenceEquals(bound, projection)) return false;
        return true;
    }

    private bool DispatchReturnLanes(Node call, MethodAbi abi)
    {
        Node[] used = _uses.TryGetValue(call, out List<Node>? users)
            ? users.Where(n => n.Op == Op.Proj && IsUsed(n)).Distinct().ToArray() : [];
        if (used.Select(n => n.Imm).Distinct().Count() != used.Length) return false;
        // FinishCall/FinishRegisterStruct bind only the contiguous projection window.
        // A used lane elsewhere in valid SSA must not be accepted and then become SJunk.
        Dictionary<int, Node> captured = Projections(call);
        if (abi.Return is ReturnKind.Float or ReturnKind.Double)
            return ScalarFloatingInterfaceReturn.Proves(_fn, call, abi, used, captured);
        if (abi.Return == ReturnKind.FloatAggregate)
            return FloatAggregateInterfaceReturn.Proves(_fn, call, abi, used, captured);
        ReturnKind kind = abi.Return;
        foreach (Node projection in used)
        {
            long lane = projection.Imm;
            if (kind == ReturnKind.Void ||
                kind == ReturnKind.Integer && lane != CallResult.IntReturn ||
                kind == ReturnKind.StructInRegisterPair && lane is not (CallResult.IntReturn or CallResult.IntReturn2)) return false;
            if (projection.Type != VT.I64 ||
                !captured.TryGetValue((int)lane, out Node? bound) || !ReferenceEquals(bound, projection)) return false;
        }
        return true;
    }

    private bool DispatchReturnLayout(Node call, MethodAbi abi)
    {
        if (abi.Return == ReturnKind.FloatAggregate)
            return FloatAggregateInterfaceReturn.ProvesLayout(abi, _p.Layouts.Of(abi.ReturnType));
        if (abi.Return != ReturnKind.StructInRegisterPair) return true;
        if (abi.ReturnSize != 16 || abi.ReturnType is not TypeDefSig { Definition.IsGenericDefinition: false } ||
            _p.Layouts.SizeOf(abi.ReturnType) is not { Size: 16, Known: true }) return false;
        var probe = new HLocal(new HVar { Type = abi.ReturnType }) { Type = abi.ReturnType };
        int dataSize = 0;
        bool padded = false;
        for (int word = 0; word < 2; word++)
        {
            List<Part>? leaves = StructLeaves(probe, abi.ReturnType, word * 8, 8);
            if (leaves == null) return false;
            int end = 0;
            foreach (Part part in leaves.OrderBy(p => p.Offset))
            {
                if (part.Offset != end || part.Size <= 0 || part.Offset + part.Size > 8) return false;
                end += part.Size;
            }
            // Only a tail of the second word may be padding. Interior holes, overlapping
            // fields and fields crossing a word remain outside this proof.
            if (end != 8 && word == 0) return false;
            padded |= end != 8;
            dataSize += end;
        }
        if (!padded) return true;

        // Missing bytes are padding only when all recorded instance fields are known.
        // Keep this extension flat: no omitted/open nested layout can masquerade as padding.
        TypeLayout layout = _p.Layouts.Of(abi.ReturnType);
        if (abi.ReturnType.Definition is not { IsValueType: true, IsEnum: false } ||
            !layout.Known || layout.Size != 16 || layout.Align != 8 || layout.DataSize != dataSize ||
            dataSize is <= 8 or >= 16 || layout.Fields.Any(f => f.Size <= 0 || IsStructType(f.Type) ||
                _p.Layouts.SizeOf(f.Type) is not { Known: true } known || known.Size != f.Size))
            return false;

        // A raw physical word may observe padding; a managed return of the identical
        // aggregate observes its fields. Prove every use before permitting FinishRegisterStruct
        // to represent the result as fields. No arithmetic/store/call use may see synthesized
        // padding, even when another use also returns the correct aggregate.
        return DispatchPaddedReturnUses(call, abi);
    }

    private bool DispatchPaddedReturnUses(Node call, MethodAbi abi)
    {
        if (!_abi.Known || _abi.UsesFullySharedRuntime || _abi.UsesFullySharedReturnBuffer ||
            _abi.Return != ReturnKind.StructInRegisterPair || _abi.ReturnSize != abi.ReturnSize ||
            !SameDispatchType(_abi.ReturnType, abi.ReturnType)) return false;
        Dictionary<int, Node> projections = Projections(call);
        for (int word = 0; word < 2; word++)
        {
            int lane = word == 0 ? CallResult.IntReturn : CallResult.IntReturn2;
            if (!projections.TryGetValue(lane, out Node? projection) ||
                !OnlyTypedReturn(projection, word, [], [])) return false;
        }
        return true;

        bool OnlyTypedReturn(Node value, int word, HashSet<Node> active, HashSet<Node> proved)
        {
            if (proved.Contains(value)) return true;
            if (value.Dead || value.Type != VT.I64 || active.Count >= 64 || !active.Add(value)) return false;
            try
            {
                if (!_uses.TryGetValue(value, out List<Node>? users) || users.Count == 0) return false;
                foreach (Node user in users.Distinct())
                {
                    if (user.Dead) continue;
                    if (user.Op == Op.Return)
                    {
                        if (user.In.Length != 2 || !ReferenceEquals(user.In[word], value) ||
                            ReferenceEquals(user.In[1 - word], value)) return false;
                        continue;
                    }
                    if (user is not { Op: Op.Phi, Type: VT.I64, Block: { } block } ||
                        !block.Phis.Contains(user) || user.In.Length != block.Preds.Count ||
                        block.Preds.Count == 0 || block.Preds.Distinct().Count() != block.Preds.Count ||
                        !OnlyTypedReturn(user, word, active, proved)) return false;
                }
                proved.Add(value);
                return true;
            }
            finally { active.Remove(value); }
        }
    }

    private bool RetainedSnapshot(Node node, HashSet<Node> active)
    {
        if (!active.Add(node)) return false;
        try
        {
            if (_sem.TryGetValue(node, out Sem? meaning) &&
                meaning is SVal { Expr: HLocal or HArg or HConst } or SJunk or SKlass or SMethod or SType or SFrame)
                return true;
            if (node.Op is Op.Const or Op.Param or Op.Undef or Op.SlotValue) return true;
            // A projection with no emitted local may still hold an inline HCall. Reject it rather
            // than invent an evaluation at this later dispatch position or silently lose it.
            return (node.Op is (Op.Add or Op.Sub or Op.Mul or Op.Shl or Op.And or Op.Or or Op.Xor or
                Op.ZExt or Op.SExt or Op.Trunc) || RetainedInterfaceSearchProof.PackedSnapshotValue(node)) &&
                node.In.All(n => RetainedSnapshot(n, active));
        }
        finally { active.Remove(node); }
    }

    private static bool SameDispatchSignature(MethodDef a, MethodDef b) =>
        SameDispatchType(a.ReturnType, b.ReturnType) && a.Parameters.Length == b.Parameters.Length &&
        a.Parameters.Zip(b.Parameters).All(p => SameDispatchType(p.First.Type, p.Second.Type));

    private static bool SameDispatchType(TypeSig a, TypeSig b) =>
        ReferenceEquals(a, b) || a.Key.Length != 0 && a.Key == b.Key;

    private static bool SameDispatchAbi(MethodAbi a, MethodAbi b) =>
        a.Known && b.Known && !a.UsesFullySharedRuntime && !b.UsesFullySharedRuntime &&
        !a.UsesFullySharedReturnBuffer && !b.UsesFullySharedReturnBuffer &&
        a.Return == b.Return && a.ReturnSize == b.ReturnSize && a.ReturnCount == b.ReturnCount &&
        a.ReturnIsDouble == b.ReturnIsDouble && a.Params.Count == b.Params.Count &&
        a.Params.Zip(b.Params).All(p => p.First.Role == p.Second.Role &&
            p.First.ArgumentIndex == p.Second.ArgumentIndex && p.First.Pass == p.Second.Pass &&
            p.First.Position == p.Second.Position && p.First.Count == p.Second.Count &&
            p.First.Size == p.Second.Size && p.First.IsDouble == p.Second.IsDouble);
}
