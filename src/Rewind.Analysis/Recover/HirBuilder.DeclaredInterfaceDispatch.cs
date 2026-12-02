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
    private const uint Import = 0x1000, WindowsRuntime = 0x4000;

    internal static MethodDef? Select(Il2CppModel model, TypeDefSig searched,
        TypeDefSig declared, int slot)
    {
        if (slot is < 0 or >= ushort.MaxValue ||
            !InterfaceTree(model, searched, searched.Definition) ||
            !InterfaceTree(model, declared, searched.Definition)) return null;
        TypeDef owner = searched.Definition;
        MethodDef[] candidates = owner.Methods.Where(m => m.HasSlot && m.Slot == slot).ToArray();
        if (candidates.Length != 1) return null;
        MethodDef method = candidates[0];
        // The slot is declared on the searched interface. Inherited contracts are searched
        // through their own TypeInfo, never found by a name/slot scan across unrelated owners.
        if (!ReferenceEquals(method.DeclaringType, owner) ||
            method.Index < 0 || method.Index >= model.Methods.Length ||
            !ReferenceEquals(model.Methods[method.Index], method) ||
            method.IsStatic || !method.IsVirtual || !method.IsAbstract || method.IsConstructor ||
            method.IsGenericDefinition || method.GenericParameters.Length != 0 ||
            (method.Flags & 7) != 6 || method.AdjustorThunk != 0 ||
            !ClosedSignature(method.ReturnType, allowVoid: true) ||
            method.Parameters.Any(p => !ClosedSignature(p.Type, allowVoid: false))) return null;
        return method;
    }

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

    private static bool InterfaceTree(Il2CppModel model, TypeDefSig root, TypeDef required)
    {
        var active = new HashSet<TypeDef>();
        var complete = new HashSet<TypeDef>();
        bool found = false;
        bool Visit(TypeDefSig signature, int depth)
        {
            TypeDef type = signature.Definition;
            if (depth >= 64 || complete.Count >= 128 ||
                type.Index < 0 || type.Index >= model.Types.Length ||
                !ReferenceEquals(model.Types[type.Index], type) ||
                !type.IsInterface || type.IsValueType || type.IsGenericDefinition ||
                type.GenericParameters.Length != 0 || type.BaseType != null ||
                (type.Flags & (Import | WindowsRuntime)) != 0) return false;
            if (ReferenceEquals(type, required)) found = true;
            if (complete.Contains(type)) return true;
            if (!active.Add(type)) return false;
            foreach (TypeSig parent in type.Interfaces)
                if (parent is not TypeDefSig named || !Visit(named, depth + 1)) return false;
            active.Remove(type);
            complete.Add(type);
            return true;
        }
        return Visit(root, 0) && found;
    }

    private static bool ClosedSignature(TypeSig type, bool allowVoid) =>
        !type.ContainsGenericParameter && (type switch
        {
            PrimitiveSig p => allowVoid && p.IsVoid ||
                p.Element is Rewind.Runtime.Il2CppTypeEnum.Boolean or Rewind.Runtime.Il2CppTypeEnum.Char or
                    Rewind.Runtime.Il2CppTypeEnum.I1 or Rewind.Runtime.Il2CppTypeEnum.U1 or
                    Rewind.Runtime.Il2CppTypeEnum.I2 or Rewind.Runtime.Il2CppTypeEnum.U2 or
                    Rewind.Runtime.Il2CppTypeEnum.I4 or Rewind.Runtime.Il2CppTypeEnum.U4 or
                    Rewind.Runtime.Il2CppTypeEnum.I8 or Rewind.Runtime.Il2CppTypeEnum.U8 or
                    Rewind.Runtime.Il2CppTypeEnum.I or Rewind.Runtime.Il2CppTypeEnum.U or
                    Rewind.Runtime.Il2CppTypeEnum.R4 or Rewind.Runtime.Il2CppTypeEnum.R8 or
                    Rewind.Runtime.Il2CppTypeEnum.Object or Rewind.Runtime.Il2CppTypeEnum.String,
            TypeDefSig d => !d.Definition.IsGenericDefinition && !d.Definition.IsByRefLike,
            GenericInstSig g => !g.Definition.IsByRefLike &&
                g.Arguments.Length == g.Definition.GenericParameters.Length &&
                g.Arguments.All(a => ClosedSignature(a, allowVoid: false)),
            SzArraySig a => ClosedSignature(a.ElementType, allowVoid: false),
            ArraySig a => ClosedSignature(a.ElementType, allowVoid: false),
            _ => false
        });
}

public sealed partial class HirBuilder
{
    private bool TryBindDeclaredInterfaceInvocation(Node call, RetainedInterfaceSearchProof.Match search,
        TypeDefSig searched, out MethodDef method, out MethodAbi abi)
    {
        method = null!;
        abi = null!;
        if (!_building || _peeking != 0 || !ReferenceEquals(_node, call) ||
            !StableDeclaredInterfaceReceiver(search, out TypeDefSig declared) ||
            DeclaredInterfaceDispatchProof.Select(_m, searched, declared, search.Slot) is not { } selected)
            return false;
        MethodAbi contract = _p.Abi.For(selected, [], []);
        // The interface declaration supplies the call ABI. The original pointer/MethodInfo
        // pair and retained complete search supply the runtime implementation selection.
        // No concrete implementation, unboxing thunk, or default result is fabricated.
        if (!contract.Known || contract.UsesFullySharedRuntime || contract.UsesFullySharedReturnBuffer ||
            contract.ReturnBuffer != null || contract.This is not
                { Position: 0, Pass: PassKind.Integer, Count: 1, Size: 8 } ||
            contract.Return is not (ReturnKind.Void or ReturnKind.Integer or ReturnKind.StructInRegisterPair))
            return false;
        method = selected;
        abi = contract;
        return true;
    }

    private bool StableDeclaredInterfaceReceiver(RetainedInterfaceSearchProof.Match search,
        out TypeDefSig declared)
    {
        declared = null!;
        Node receiver = search.Receiver;
        // Inspect only an existing value. A deferred field/getter must not be evaluated
        // again after the search or its effectful miss helper.
        if (!DeclaredInterfaceDispatchProof.ImmutableSource(_fn, receiver) ||
            !_sem.TryGetValue(receiver, out Sem? meaning) ||
            meaning is not SVal { Expr: HArg or HLocal } value ||
            DispatchOperandType(value.Expr) is not TypeDefSig
                { Definition: { IsInterface: true, IsGenericDefinition: false } } type ||
            value.Expr.Type == null || !SameDispatchType(type, value.Expr.Type)) return false;

        if (value.Expr is HArg argument)
        {
            if (!IncomingInterfaceArgument(receiver, argument, type) || !UnwrittenInterfaceArgument(argument)) return false;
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
            !ExactInterfaceSnapshotSource(receiver, definition, local.Variable, assignment.Value, type)) return false;
        declared = type;
        return true;
    }

    private bool IncomingInterfaceArgument(Node receiver, HArg argument, TypeDefSig type)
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
            !_cfg.IsReachable(from) || !_cfg.IsReachable(search.Start) ||
            from.Scope != search.Start.Scope) return false;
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
        HExpr expression, TypeDefSig type)
    {
        if (expression is HField field)
        {
            if (receiver.Op != Op.Load || !_fieldTemps.TryGetValue(variable, out HField? captured) ||
                !ReferenceEquals(captured, field) || field.Field.Index < 0 ||
                field.Field.Index >= _m.Fields.Length || !ReferenceEquals(_m.Fields[field.Field.Index], field.Field) ||
                field.Field.Type is not TypeDefSig original || !SameDispatchType(original, type)) return false;
            // The interface field itself is not a substituted !0. For a constructed
            // owner its exact closed arguments must still belong to that field owner.
            return field.DeclaringType switch
            {
                null => !field.Field.DeclaringType.IsGenericDefinition,
                TypeDefSig owner => ReferenceEquals(owner.Definition, field.Field.DeclaringType) &&
                    !owner.Definition.IsGenericDefinition,
                GenericInstSig owner => ReferenceEquals(owner.Definition, field.Field.DeclaringType) &&
                    !owner.ContainsGenericParameter &&
                    owner.Arguments.Length == owner.Definition.GenericParameters.Length,
                _ => false
            };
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
            return receiver.Op == Op.Load && original is TypeDefSig &&
                SameDispatchType(original, type) && element.Array.Type != null &&
                SameDispatchType(array!, element.Array.Type);
        }
        if (expression is not HCall call || receiver.Op != Op.Proj ||
            call.MethodArguments.Length != 0 || call.Method.IsGenericDefinition ||
            call.Method.DeclaringType.IsGenericDefinition || call.Constrained != null ||
            call.Alternatives.Count != 0 || call.ReceiverIndependentTarget != null ||
            call.Method.ReturnType is not TypeDefSig result || !SameDispatchType(result, type) ||
            !ChosenCalls.TryGetValue(definition, out var chosen) || chosen.Shift != 0 ||
            !ReferenceEquals(chosen.Method, call.Method) || !chosen.Abi.Known ||
            chosen.Abi.Return != ReturnKind.Integer || chosen.Abi.ReturnSize != 8 ||
            !SameDispatchType(chosen.Abi.ReturnType, type)) return false;
        return true;
    }
}
