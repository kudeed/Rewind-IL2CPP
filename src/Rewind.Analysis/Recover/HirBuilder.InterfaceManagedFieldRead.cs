using Rewind.Analysis.Abi;
using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

public sealed partial class HirBuilder
{
    private sealed record InterfaceFieldRead(Node Load, Node Owner, Node[] AddressNodes,
        HField Field, HStmt Statement, HBlock Emitted, Node CompletedAt);

    private IEnumerable<TypedInterfaceManagedFieldRead> CaptureTypedInterfaceManagedFieldReads(
        RetainedInterfaceSearchProof.Match search)
    {
        int first = search.Start.Nodes.IndexOf(search.Klass);
        if (!_building || _peeking != 0 || first < 0 || _ptr != 8) yield break;
        foreach (Node load in search.Start.Nodes.Skip(first + 1))
            if (load.Op == Op.Load && CaptureTypedInterfaceManagedFieldRead(load, search) is { } proof)
                yield return proof;
    }

    private TypedInterfaceManagedFieldRead? CaptureTypedInterfaceManagedFieldRead(Node load,
        RetainedInterfaceSearchProof.Match search)
    {
        var checks = new List<Func<bool>> {
            ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(_method),
        };
        var nativeSeen = new HashSet<Node>();
        var fieldSeen = new HashSet<HField>();
        var statementSeen = new HashSet<HStmt>();
        var activeOwners = new HashSet<Node>();
        var owners = new Dictionary<Node, HExpr>();
        var readCache = new Dictionary<Node, InterfaceFieldRead>();
        var fields = _m.Fields; var types = _m.Types;
        AbiParam[] incoming = [.. _abi.Params];
        checks.Add(() => ReferenceEquals(_m.Fields, fields) && ReferenceEquals(_m.Types, types) &&
            _abi.Known && !_abi.UsesFullySharedRuntime && !_abi.UsesFullySharedReturnBuffer &&
            _abi.Params.SequenceEqual(incoming));

        bool Native(Node node)
        {
            if (nativeSeen.Contains(node)) return true;
            if (node.Dead) return false;
            Op op = node.Op; VT type = node.Type; long immediate = node.Imm;
            object? auxiliary = node.Aux; Node[] inputs = [.. node.In];
            Block? block = node.Block; ulong pc = node.Addr;
            bool Present() => block == null
                ? node.Op == Op.Const || node.Op == Op.Param &&
                    _fn.Params.Values.Count(n => ReferenceEquals(n, node)) +
                    _fn.StackParams.Values.Count(n => ReferenceEquals(n, node)) == 1
                : _fn.Blocks.Contains(block) && block.Nodes.Count(n => ReferenceEquals(n, node)) == 1 &&
                    !_fn.Blocks.Any(b => b.Phis.Contains(node) || !ReferenceEquals(b, block) && b.Nodes.Contains(node));
            if (!Present()) return false;
            nativeSeen.Add(node);
            checks.Add(() => !node.Dead && node.Op == op && node.Type == type && node.Imm == immediate &&
                ReferenceEquals(node.Aux, auxiliary) && node.In.SequenceEqual(inputs) &&
                ReferenceEquals(node.Block, block) && node.Addr == pc && Present());
            if (auxiliary is CallInfo info)
            {
                ulong target = info.Target; bool indirect = info.Indirect, noReturn = info.NoReturn;
                string? intrinsic = info.Intrinsic; ArgSlot[] slots = [.. info.Slots];
                checks.Add(() => info.Target == target && info.Indirect == indirect && info.NoReturn == noReturn &&
                    info.Intrinsic == intrinsic && info.Slots.SequenceEqual(slots));
            }
            return true;
        }

        bool Earlier(Node first, Node last, bool equal = false)
        {
            if (ReferenceEquals(first, last)) return equal;
            if (first.Block is not { } a || last.Block is not { } b ||
                !_cfg.IsReachable(a) || !_cfg.IsReachable(b)) return false;
            return ReferenceEquals(a, b)
                ? a.Nodes.IndexOf(first) >= 0 && a.Nodes.IndexOf(first) < a.Nodes.IndexOf(last)
                : _cfg.Dominates(a, b);
        }

        bool Statement(HStmt statement, HBlock emitted, Block native)
        {
            if (statementSeen.Contains(statement)) return true;
            if (!_hblock.TryGetValue(native, out HBlock? actual) || !ReferenceEquals(actual, emitted) ||
                !_h.Blocks.Contains(emitted) || emitted.Scope != native.Scope ||
                emitted.Statements.Count(s => ReferenceEquals(s, statement)) != 1) return false;
            int scope = emitted.Scope; ulong pc = statement.Address;
            HStmt[] order = [.. emitted.Statements];
            checks.Add(() => _hblock.TryGetValue(native, out HBlock? now) && ReferenceEquals(now, emitted) &&
                _h.Blocks.Contains(emitted) && emitted.Scope == scope && native.Scope == scope &&
                statement.Address == pc && emitted.Statements.Count(s => ReferenceEquals(s, statement)) == 1 &&
                _hblock.Values.Sum(b => b.Statements.Count(s => ReferenceEquals(s, statement))) == 1 &&
                emitted.Statements.All(s => order.Contains(s)) &&
                emitted.Statements.SequenceEqual(order.Where(s => emitted.Statements.Contains(s))));
            if (statement is HAssign assignment)
            {
                HExpr target = assignment.Target, value = assignment.Value;
                checks.Add(() => ReferenceEquals(assignment.Target, target) && ReferenceEquals(assignment.Value, value));
            }
            else if (statement is HEval eval)
            {
                HExpr expression = eval.Expression;
                checks.Add(() => ReferenceEquals(eval.Expression, expression));
            }
            else return false;
            statementSeen.Add(statement);
            return true;
        }

        bool Incoming(Node native, HArg argument, TypeSig type)
        {
            if (!Native(native) || native is not { Op: Op.Param, Type: VT.I64, Aux: null, In.Length: 0 } ||
                !ReferenceEquals(argument.Type, type) || !IncomingInterfaceArgument(native, argument, type) ||
                !UnwrittenInterfaceArgument(argument)) return false;
            int index = argument.Index;
            checks.Add(() => argument.Index == index && ReferenceEquals(argument.Type, type) &&
                IncomingInterfaceArgument(native, argument, type) && UnwrittenInterfaceArgument(argument));
            return true;
        }

        // Reference-owner identity remains the original I64 contract. A retained
        // scalar I32 field load needs the same unique-definition/no-merge proof,
        // without pretending that its result is an object reference.
        bool ImmutableFieldValue(Node native)
        {
            if (native.Type == VT.I64) return DeclaredInterfaceDispatchProof.ImmutableSource(_fn, native);
            if (native is not { Op: Op.Load, Type: VT.I32, Dead: false, Aux: null, In.Length: 1 })
                return false;
            int definitions = _fn.Params.Values.Count(n => ReferenceEquals(n, native)) +
                _fn.StackParams.Values.Count(n => ReferenceEquals(n, native));
            foreach (Block block in _fn.Blocks)
            {
                definitions += block.Nodes.Concat(block.Phis).Count(n => ReferenceEquals(n, native));
                foreach (Node phi in block.Phis)
                    if (!phi.Dead && (ReferenceEquals(phi, native) || phi.In.Any(n => Identity(n, 0)))) return false;
            }
            return definitions == 1;

            bool Identity(Node node, int depth)
            {
                if (ReferenceEquals(node, native)) return true;
                if (depth >= 64 || node.Dead || node.Type != VT.I32 || node.In.Length != 2) return false;
                if (node.Op == Op.Add)
                    return node.In[0].IsConstValue(0) && Identity(node.In[1], depth + 1) ||
                        node.In[1].IsConstValue(0) && Identity(node.In[0], depth + 1);
                return node.Op == Op.Sub && node.In[1].IsConstValue(0) && Identity(node.In[0], depth + 1);
            }
        }

        bool Local(Node native, HLocal local, out HAssign assignment, out HBlock emitted)
        {
            assignment = null!; emitted = null!;
            HVar variable = local.Variable; TypeSig? type = local.Type;
            if (type == null || variable.AddressTaken || !_h.Locals.Contains(variable) ||
                !ReferenceEquals(variable.Type, type) || _phiVar.Values.Contains(variable) ||
                (native.Op == Op.Load && !_materialize.Contains(native)) || _lookedAt.ContainsKey(native) ||
                !ImmutableFieldValue(native) ||
                !_sem.TryGetValue(native, out Sem? semantic) || semantic is not SVal value ||
                !ReferenceEquals(value.Expr, local)) return false;
            HAssign[] writes = _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
                .Where(a => a.Target is HLocal target && ReferenceEquals(target.Variable, variable)).ToArray();
            if (writes.Length != 1 || writes[0].Target.Type != type || writes[0].Value.Type != type) return false;
            assignment = writes[0];
            Node completed = native is { Op: Op.Proj, In.Length: 1 } ? native.In[0] : native;
            if (completed.Block is not { } block || assignment.Address != completed.Addr ||
                !_hblock.TryGetValue(block, out HBlock? found) || !Statement(assignment, found, block)) return false;
            emitted = found;
            bool Stable()
            {
                if (!ImmutableFieldValue(native) || !_h.Locals.Contains(variable) || variable.AddressTaken || local.Variable != variable ||
                    !ReferenceEquals(local.Type, type) || !ReferenceEquals(variable.Type, type) ||
                    _phiVar.Values.Contains(variable) || (native.Op == Op.Load && !_materialize.Contains(native)) || _lookedAt.ContainsKey(native) ||
                    !_sem.TryGetValue(native, out Sem? now) || !ReferenceEquals(now, semantic) ||
                    !ReferenceEquals(value.Expr, local)) return false;
                HAssign[] current = _hblock.Values.SelectMany(b => b.Statements).OfType<HAssign>()
                    .Where(a => a.Target is HLocal target && ReferenceEquals(target.Variable, variable)).ToArray();
                if (current.Length != 1 || !ReferenceEquals(current[0], writes[0])) return false;
                bool escaped = false;
                foreach (HStmt s in _hblock.Values.SelectMany(b => b.Statements))
                    FinallyFolding.Visit(s, e => { if (e is HAddressOf { Target: HLocal address } &&
                        ReferenceEquals(address.Variable, variable)) escaped = true; });
                return !escaped;
            }
            checks.Add(Stable); return Stable() && Native(native) && Native(completed);
        }

        bool Invocation(Node native, HCall call)
        {
            if (native is not { Op: Op.Call, Dead: false, Aux: CallInfo { NoReturn: false, Intrinsic: null } } ||
                !Native(native) || !ChosenCalls.TryGetValue(native, out var chosen) || chosen.Shift != 0 ||
                !ReferenceEquals(chosen.Method, call.Method) || !chosen.Abi.Known ||
                chosen.Abi.UsesFullySharedRuntime || chosen.Abi.UsesFullySharedReturnBuffer ||
                call.MethodArguments.Length != 0 || call.Method.IsGenericDefinition ||
                call.Constrained != null || call.ReceiverIndependentTarget != null || call.Alternatives.Count != 0 ||
                call.Arguments.Length != call.Method.Parameters.Length ||
                call.Method.IsStatic != (call.This == null)) return false;
            MethodDef method = call.Method; MethodAbi abi = chosen.Abi;
            TypeSig? declaring = call.DeclaringType, result = call.Type;
            HExpr? receiver = call.This; HExpr[] arguments = [.. call.Arguments];
            TypeSig?[] argumentTypes = arguments.Select(a => a.Type).ToArray(); bool virt = call.Virtual;
            TypeSig[] classes = declaring is GenericInstSig generic ? [.. generic.Arguments] : [];
            if (!ClosedInterfaceDispatchContract.InflateMember(_m, method.DeclaringType, declaring,
                    method.ReturnType, false, out TypeSig original) || !ReferenceEquals(original, result)) return false;
            Func<bool> methodUnchanged = ManagedSingleRegisterAggregateStoreBarrierProof.MethodUnchanged(method);
            int methodIndex = method.Index;
            if (methodIndex < 0 || methodIndex >= _m.Methods.Length || !ReferenceEquals(_m.Methods[methodIndex], method) ||
                !WholeAggregateCallArgumentProof.SameAbi(abi, new Aapcs64Abi(_m, _p.Layouts).For(method, classes, []))) return false;
            var parameters = abi.Params.ToArray(); var kind = abi.Return; int size = abi.ReturnSize, count = abi.ReturnCount;
            bool floating = abi.ReturnIsDouble; TypeSig abiType = abi.ReturnType;
            checks.Add(() => methodUnchanged() && method.Index == methodIndex &&
                methodIndex < _m.Methods.Length && ReferenceEquals(_m.Methods[methodIndex], method) &&
                WholeAggregateCallArgumentProof.SameAbi(abi, new Aapcs64Abi(_m, _p.Layouts).For(method, classes, [])) &&
                ChosenCalls.TryGetValue(native, out var current) &&
                current.Shift == 0 && ReferenceEquals(current.Method, method) && ReferenceEquals(current.Abi, abi) &&
                abi.Known && !abi.UsesFullySharedRuntime && !abi.UsesFullySharedReturnBuffer &&
                abi.Params.SequenceEqual(parameters) && abi.Return == kind && abi.ReturnSize == size &&
                abi.ReturnCount == count && abi.ReturnIsDouble == floating && ReferenceEquals(abi.ReturnType, abiType) &&
                ReferenceEquals(call.Method, method) && ReferenceEquals(call.This, receiver) && call.Virtual == virt &&
                ReferenceEquals(call.DeclaringType, declaring) && ReferenceEquals(call.Type, result) &&
                call.MethodArguments.Length == 0 && call.Constrained == null && call.ReceiverIndependentTarget == null &&
                call.Alternatives.Count == 0 && call.Arguments.SequenceEqual(arguments) &&
                arguments.Select(a => a.Type).SequenceEqual(argumentTypes) &&
                (declaring is GenericInstSig now ? now.Arguments : []).SequenceEqual(classes));
            return true;
        }

        bool Owner(Node native, HExpr expression, int depth)
        {
            if (depth >= 16 || expression.Type is not { } type || !OrdinaryOwner(type) ||
                !Native(native) || !DeclaredInterfaceDispatchProof.ImmutableSource(_fn, native)) return false;
            if (owners.TryGetValue(native, out HExpr? bound)) return ReferenceEquals(bound, expression);
            if (!activeOwners.Add(native)) return false;
            try
            {
                if (!_sem.TryGetValue(native, out Sem? semantic) || semantic is not SVal value ||
                    !ReferenceEquals(value.Expr, expression)) return false;
                checks.Add(() => _sem.TryGetValue(native, out Sem? now) && ReferenceEquals(now, semantic) &&
                    ReferenceEquals(value.Expr, expression) && ReferenceEquals(expression.Type, type) && OrdinaryOwner(type));
                if (expression is HArg argument)
                {
                    if (!Incoming(native, argument, type)) return false;
                }
                else if (expression is HLocal local && Local(native, local, out HAssign assignment, out _))
                {
                    if (assignment.Value is HField)
                    {
                        if (Read(native, snapshot: true, depth + 1) == null) return false;
                    }
                    else if (assignment.Value is HDeref { Pointer: HArg pointer } deref &&
                        native is { Op: Op.Load, Type: VT.I64, Aux: null, In.Length: 1 } &&
                        pointer.Type is ByRefSig byref && ReferenceEquals(byref.ElementType, type) &&
                        _sem.TryGetValue(native.In[0], out Sem? address) && address is SRef reference &&
                        ReferenceEquals(reference.Location, deref) && ReferenceEquals(reference.Type, type))
                    {
                        if (!Incoming(native.In[0], pointer, byref)) return false;
                        checks.Add(() => ReferenceEquals(deref.Pointer, pointer) && ReferenceEquals(deref.Type, type) &&
                            _sem.TryGetValue(native.In[0], out Sem? now) && ReferenceEquals(now, address) &&
                            ReferenceEquals(reference.Location, deref) && ReferenceEquals(reference.Type, type));
                    }
                    else if (assignment.Value is HCall call &&
                        native is { Op: Op.Proj, Type: VT.I64, In.Length: 1, Imm: CallResult.IntReturn } &&
                        Invocation(native.In[0], call) && ChosenCalls[native.In[0]].Abi is
                            { Return: ReturnKind.Integer, ReturnSize: 8, ReturnBuffer: null, ReturnType: { } returned } &&
                        ReferenceEquals(returned, type) &&
                        ClosedInterfaceDispatchContract.InflateMember(_m, call.Method.DeclaringType, call.DeclaringType,
                            call.Method.ReturnType, false, out TypeSig actual) && ReferenceEquals(actual, type)) { }
                    else return false;
                }
                else return false;
                owners.Add(native, expression); return true;
            }
            finally { activeOwners.Remove(native); }
        }

        bool OrdinaryOwner(TypeSig type) => type.Definition is { IsValueType: false, IsInterface: false,
                IsEnum: false, IsByRefLike: false } definition && !type.ContainsGenericParameter &&
            definition.Index >= 0 && definition.Index < _m.Types.Length &&
            ReferenceEquals(_m.Types[definition.Index], definition) &&
            ReferenceEquals(definition.Sig, _m.Sigs.TypeDef(definition)) &&
            (type is TypeDefSig && definition.GenericParameters.Length == 0 && ReferenceEquals(type, definition.Sig) ||
                type is GenericInstSig generic && generic.Arguments.Length == definition.GenericParameters.Length &&
                    ReferenceEquals(_m.Sigs.GenericInst(definition, generic.Arguments), generic));

        bool Field(Node native, HField field, Node owner, Node[] address, long offset, int depth)
        {
            if (field.Object is not { Type: { } ownerType } receiver || field.Type is not { } type ||
                field.Field is not { IsStatic: false, IsLiteral: false, Offset: >= 16 } metadata ||
                !OrdinaryOwner(ownerType) || !ReferenceEquals(metadata.DeclaringType, ownerType.Definition) ||
                metadata.Index < 0 || metadata.Index >= _m.Fields.Length ||
                !ReferenceEquals(_m.Fields[metadata.Index], metadata) ||
                metadata.DeclaringType.Fields.Count(f => ReferenceEquals(f, metadata)) != 1 ||
                field.DeclaringType != null && !ReferenceEquals(field.DeclaringType, ownerType) ||
                ownerType is GenericInstSig && !ReferenceEquals(field.DeclaringType, ownerType) ||
                ExactDispatchFieldType(field, 0) is not { } original || !ReferenceEquals(original, type) ||
                !Owner(owner, receiver, depth + 1) ||
                (metadata.DeclaringType.Flags & TypeDef.LayoutMask) == TypeDef.ExplicitLayout) return false;
            TypeLayout layout = _p.Layouts.Of(ownerType);
            TypeLayout fresh = new LayoutCalculator(_m) { ReuseBaseTailPadding = _p.Layouts.ReuseBaseTailPadding }.Of(ownerType);
            if (layout.Known != fresh.Known || layout.Size != fresh.Size || layout.Align != fresh.Align ||
                layout.DataSize != fresh.DataSize || layout.Fields.Length != fresh.Fields.Length ||
                !layout.Fields.Zip(fresh.Fields).All(p => ReferenceEquals(p.First.Field, p.Second.Field) &&
                    ReferenceEquals(p.First.Type, p.Second.Type) && p.First.Offset == p.Second.Offset && p.First.Size == p.Second.Size))
                return false;
            FieldSlot[] slots = layout.Fields.Where(s => ReferenceEquals(s.Field, metadata)).ToArray();
            var extent = _p.Layouts.SizeOf(type);
            if (!layout.Known || layout.Size <= 0 || slots.Length != 1 ||
                !extent.Known || extent.Size != native.Type.Bytes() || slots[0].Size != extent.Size ||
                slots[0].Offset != offset || offset != metadata.Offset || offset < 16 ||
                offset > layout.Size - extent.Size || !ReferenceEquals(slots[0].Type, type) ||
                layout.Fields.Any(s => !ReferenceEquals(s.Field, metadata) &&
                    (s.Size <= 0 || s.Offset < offset + extent.Size && offset < s.Offset + s.Size))) return false;
            bool reference = ParametricReferenceFieldLayout.Reference(type);
            bool scalar = type is PrimitiveSig primitive && primitive.Element is Il2CppTypeEnum.Boolean or Il2CppTypeEnum.Char or
                Il2CppTypeEnum.I1 or Il2CppTypeEnum.U1 or Il2CppTypeEnum.I2 or Il2CppTypeEnum.U2 or
                Il2CppTypeEnum.I4 or Il2CppTypeEnum.U4 or Il2CppTypeEnum.I8 or Il2CppTypeEnum.U8 or
                Il2CppTypeEnum.I or Il2CppTypeEnum.U;
            if (!(reference && native.Type == VT.I64 || scalar && native.Type.IsInt() ||
                type.Definition is { IsEnum: true } && native.Type.IsInt())) return false;
            if (!Earlier(owner, native) && owner.Op != Op.Param) return false;
            if (fieldSeen.Contains(field)) return true;
            var attrs = metadata.Attrs; int index = metadata.Index, fieldOffset = metadata.Offset;
            TypeSig raw = metadata.Type; TypeDef declaring = metadata.DeclaringType;
            TypeSig? inflated = field.DeclaringType; FieldDef[] members = [.. declaring.Fields];
            var membersShape = members.Select(f => (Field: f, f.Type, f.DeclaringType, f.Offset, f.Attrs)).ToArray();
            if (ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(_p.Layouts, ownerType, type) is not { } metadataStable ||
                ManagedFrameSingleReferenceCopyBarrierProof.CaptureExtents(_m, _p.Layouts, [ownerType, type]) is not { } layoutStable)
                return false;
            fieldSeen.Add(field);
            checks.Add(() => ReferenceEquals(field.Field, metadata) && ReferenceEquals(field.Object, receiver) &&
                ReferenceEquals(field.Type, type) && ReferenceEquals(field.DeclaringType, inflated) &&
                metadata.Index == index && ReferenceEquals(_m.Fields[index], metadata) && metadata.Attrs == attrs &&
                metadata.Offset == fieldOffset && ReferenceEquals(metadata.Type, raw) &&
                ReferenceEquals(metadata.DeclaringType, declaring) && declaring.Fields.SequenceEqual(members) &&
                membersShape.All(f => ReferenceEquals(f.Field.Type, f.Type) &&
                    ReferenceEquals(f.Field.DeclaringType, f.DeclaringType) && f.Field.Offset == f.Offset && f.Field.Attrs == f.Attrs) &&
                ReferenceEquals(ExactDispatchFieldType(field, 0), type) && metadataStable() && layoutStable());
            return address.All(Native);
        }

        InterfaceFieldRead? Read(Node native, bool snapshot, int depth = 0)
        {
            if (readCache.TryGetValue(native, out InterfaceFieldRead? cached)) return cached;
            if (depth >= 16 || native is not { Op: Op.Load, Dead: false, Aux: null, In.Length: 1,
                    Block: { } block, Addr: > 0 } || !native.Type.IsInt() ||
                native.Type.Bytes() is not (1 or 2 or 4 or 8) || native.In[0].Type != VT.I64 ||
                native.Addr < _fn.Address || native.Addr >= _fn.End || !Native(native) ||
                !_sem.TryGetValue(native, out Sem? semantic) || semantic is not SVal value) return null;
            HField field; HStmt statement; HBlock emitted; Node completed;
            if (value.Expr is HLocal local && Local(native, local, out HAssign assignment, out HBlock materialized) &&
                assignment.Value is HField original && _fieldTemps.TryGetValue(local.Variable, out HField? captured) &&
                ReferenceEquals(captured, original))
            {
                field = original; statement = assignment; emitted = materialized; completed = native;
                checks.Add(() => _fieldTemps.TryGetValue(local.Variable, out HField? now) && ReferenceEquals(now, original));
            }
            else if (!snapshot && value.Expr is HField deferred && _hblock.TryGetValue(block, out HBlock? containing))
            {
                field = deferred;
                var candidates = new List<(HStmt Statement, Node Completed)>();
                foreach (HStmt s in containing.Statements)
                {
                    HCall? call = s switch { HEval { Expression: HCall c } => c, HAssign { Value: HCall c } => c, _ => null };
                    if (call == null || !(ReferenceEquals(call.This, field) || call.Arguments.Any(a => ReferenceEquals(a, field)))) continue;
                    Node[] calls = block.Nodes.Where(n => n.Op == Op.Call && n.Addr == s.Address).ToArray();
                    if (calls.Length != 1 || !Earlier(native, calls[0]) || !Invocation(calls[0], call)) continue;
                    candidates.Add((s, calls[0]));
                }
                if (candidates.Count != 1) return null;
                statement = candidates[0].Statement; completed = candidates[0].Completed; emitted = containing;
            }
            else return null;
            if (!Statement(statement, emitted, block) || !Earlier(native, completed, equal: true)) return null;
            bool OccursOnce()
            {
                int count = 0;
                foreach (HStmt s in _hblock.Values.SelectMany(b => b.Statements))
                    FinallyFolding.Visit(s, e => { if (ReferenceEquals(e, field)) count++; });
                return count == 1;
            }
            if (!OccursOnce()) return null;
            checks.Add(() => _sem.TryGetValue(native, out Sem? now) && ReferenceEquals(now, semantic) && OccursOnce());
            if (!ManagedRetainedReferenceStoreBarrierProof.TryAddress(native.In[0], out Node owner, out long offset)) return null;
            var addressNodes = new HashSet<Node>();
            bool Address(Node n)
            {
                if (ReferenceEquals(n, owner)) return true;
                if (addressNodes.Count >= 32 || !addressNodes.Add(n)) return false;
                if (!Native(n) || n.Type != VT.I64 || n.Aux != null ||
                    n.Op is not (Op.Const or Op.Add or Op.Sub)) return false;
                if (n.Op == Op.Const) return n.In.Length == 0;
                return n.In.Length == 2 && n.In.All(Address) && n.In.All(input => input.Op == Op.Const ||
                    ReferenceEquals(input, owner) || Earlier(input, n)) && Earlier(n, native);
            }
            if (!Address(native.In[0]) || !Field(native, field, owner, addressNodes.ToArray(), offset, depth)) return null;
            var result = new InterfaceFieldRead(native, owner, addressNodes.ToArray(), field, statement, emitted, completed);
            readCache.Add(native, result); return result;
        }

        InterfaceFieldRead? target = Read(load, snapshot: true);
        if (target == null) return null;
        // A rejected earlier read must leave no partial cache or deferred check in
        // the next candidate. Only the target's complete binding is shared.
        int targetChecks = checks.Count;
        Node[] targetNative = [.. nativeSeen]; HField[] targetFields = [.. fieldSeen];
        HStmt[] targetStatements = [.. statementSeen];
        var targetOwners = owners.ToArray(); var targetReads = readCache.ToArray();
        void RestoreTarget()
        {
            checks.RemoveRange(targetChecks, checks.Count - targetChecks);
            nativeSeen.Clear(); nativeSeen.UnionWith(targetNative);
            fieldSeen.Clear(); fieldSeen.UnionWith(targetFields);
            statementSeen.Clear(); statementSeen.UnionWith(targetStatements);
            owners.Clear(); foreach (var pair in targetOwners) owners.Add(pair.Key, pair.Value);
            readCache.Clear(); foreach (var pair in targetReads) readCache.Add(pair.Key, pair.Value);
        }
        foreach (Node prior in _fn.Blocks.SelectMany(b => b.Nodes))
        {
            if (prior.Op != Op.Load || ReferenceEquals(prior, load) || !Earlier(prior, search.Klass) ||
                prior.In.Length != 1 || !ManagedRetainedReferenceStoreBarrierProof.TryAddress(prior.In[0], out Node owner, out _) ||
                !ReferenceEquals(owner, target.Owner)) continue;
            RestoreTarget();
            InterfaceFieldRead? observed = Read(prior, snapshot: false);
            if (observed == null || !ReferenceEquals(observed.Owner, target.Owner) ||
                !ReferenceEquals(observed.Field.Object, target.Field.Object) || !Earlier(observed.CompletedAt, search.Klass)) continue;
            bool Current() => checks.All(check => check());
            if (Current()) return new(_fn, load, owner, target.AddressNodes, prior, observed.CompletedAt, Current);
        }
        return null;
    }
}
