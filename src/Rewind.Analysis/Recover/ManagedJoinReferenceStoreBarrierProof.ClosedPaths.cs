using Rewind.Analysis.Hir;
using Rewind.Analysis.Ir;
using Rewind.Model;
using Rewind.Runtime;

namespace Rewind.Analysis.Recover;

internal static partial class ManagedJoinReferenceStoreBarrierProof
{
    internal static bool CanElideClosedPaths(Node call, Node? address, HBlock current, Function function,
        IReadOnlyDictionary<Block, HBlock> hirBlocks, IReadOnlyDictionary<Node, StoreWitness> stores,
        IReadOnlyDictionary<Node, PathTopology> paths, IReadOnlyDictionary<Node, Sem> meanings,
        bool managedVoid, Func<Node, bool> used, int depthOffset, int hierarchyOffset, Action<string>? diagnostic = null)
        => CanElideClosedPathsWithMarkerPhiCopies(call, address, current, function, hirBlocks, stores,
            paths, meanings, managedVoid, used, depthOffset, hierarchyOffset, null, diagnostic);

    internal static bool CanElideClosedPathsWithMarkerPhiCopies(Node call, Node? address, HBlock current, Function function,
        IReadOnlyDictionary<Block, HBlock> hirBlocks, IReadOnlyDictionary<Node, StoreWitness> stores,
        IReadOnlyDictionary<Node, PathTopology> paths, IReadOnlyDictionary<Node, Sem> meanings,
        bool managedVoid, Func<Node, bool> used, int depthOffset, int hierarchyOffset,
        IReadOnlyDictionary<(Node Phi, Block From), PhiCopyObservation>? markerCopies, Action<string>? diagnostic = null)
    {
        bool Reject(string gate) { diagnostic?.Invoke(gate); return false; }
        PathTopology[] candidates = paths.Values.Where(p => ReferenceEquals(p.Marker, call)).ToArray();
        if (candidates.Length == 0) return Reject("no-candidate");
        PathTopology topology = candidates[0];
        if (!ReferenceEquals(topology.Function, function) || candidates.Any(p => !p.Current()) ||
            !topology.Current()) return Reject("current");
        Block join = topology.Join;
        if (call is not { Dead: false, Type: VT.None, Addr: > 0,
                Aux: CallInfo { Indirect: false, Intrinsic: null, NoReturn: false } info } ||
            call.Op is not (Op.Call or Op.TailCall) || call.Op == Op.TailCall && !managedVoid ||
            !ReferenceEquals(call.Block, join) || address == null || call.In.Length != 1 ||
            !ReferenceEquals(call.In[0], address) || info.Slots.Count != 1 ||
            info.Slots[0] != new ArgSlot(ArgSlotKind.IntReg, 0) ||
            !hirBlocks.TryGetValue(join, out HBlock? held) || !ReferenceEquals(held, current) ||
            current.Statements.Count != 0 || current.Scope != join.Scope ||
            !ReferenceEquals(join.Nodes.FirstOrDefault(n => !n.Dead && n.IsEffect), call))
            return Reject("marker-contract");
        // A live marker Phi is preserved only with its actual complete normal
        // edge copies. The legacy entry still refuses it; no Phi or user is
        // deleted, marked dead, or inferred unused from the final HIR.
        MarkerPhiWitness? markerPhi = null;
        if (join.Phis.Any(n => !n.Dead))
        {
            if (markerCopies == null) return Reject("live-marker-phi");
            markerPhi = CaptureRetainedMarkerPhiWithUseDiagnostics(topology, function, hirBlocks, markerCopies, out string reason, diagnostic);
            if (markerPhi == null) return Reject(reason);
            diagnostic?.Invoke("marker-phi-captured");
        }
        foreach (Node node in function.Blocks.SelectMany(b => b.Phis.Concat(b.Nodes)))
            if (!node.Dead && node.Op == Op.Proj && node.In.Length == 1 &&
                ReferenceEquals(node.In[0], call) && used(node)) return Reject("used-marker-result");
        if (!stores.TryGetValue(topology.NullStore, out StoreWitness? nil) ||
            !stores.TryGetValue(topology.SourceStore, out StoreWitness? source) ||
            !paths.TryGetValue(topology.NullStore, out PathTopology? nullPath) ||
            !paths.TryGetValue(topology.SourceStore, out PathTopology? sourcePath) ||
            !ReferenceEquals(nullPath.Marker, call) || !ReferenceEquals(sourcePath.Marker, call) ||
            !nullPath.Current() || !sourcePath.Current()) return Reject("missing-store-witness");
        if (!Valid(nil) || !Valid(source)) return Reject("store-current");
        if (!PermittedSourcePhi(nil) || !PermittedSourcePhi(source) || source.PhiSource is not { } phiSource)
            return Reject("source-phi");
        if (source.FieldType.Definition is not { IsInterface: false, IsValueType: false } ||
            nil.Source is not HConst { Value: null } || !ReferenceEquals(nil.Function, function) ||
            !ReferenceEquals(source.Function, function) || !ReferenceEquals(nil.Native, topology.Null) ||
            !ReferenceEquals(source.Native, topology.Source) ||
            !ReferenceEquals(nil.Caller, source.Caller) || !ReferenceEquals(nil.Receiver, source.Receiver) ||
            !ReferenceEquals(nil.OwnerType, source.OwnerType) || !SameOwner(nil.Owner, source.Owner) ||
            !ReferenceEquals(nil.Field, source.Field) || !ReferenceEquals(nil.FieldType, source.FieldType) ||
            nil.Offset != source.Offset || !At(address, source.Receiver, out long marked) || marked != source.Offset)
            return Reject("store-owner-address");
        PhiCopyObservation[] selected = phiSource.Copies.Where(c => c.Input.Op == Op.Select).ToArray();
        if (selected.Length != 1 || selected[0].Copy.Value is not
                HTypeExpr { Op: HTypeOp.IsInst, Operand: { } originalObject } cast ||
            !ReferenceEquals(cast.Target, source.FieldType) ||
            selected[0].Input is not { In.Length: 3 } select || select.In[0].In.Length != 2)
            return Reject("source-instance-test");
        Node? obj = select.In[0].Op switch
        {
            Op.CmpEq when select.In[2].IsConstValue(0) => select.In[1],
            Op.CmpNe when select.In[1].IsConstValue(0) => select.In[2],
            _ => null,
        };
        if (obj == null || !meanings.TryGetValue(obj, out Sem? objectMeaning) ||
            objectMeaning is not SVal objectValue || !SourceMatches(originalObject, objectValue.Expr))
            return Reject("source-object-binding");
        Func<bool>? nonNull = CapturePathObjectNonNull(function, topology.Source, obj);
        if (nonNull == null) return Reject("object-not-proven-nonnull");
        var checks = new List<Func<bool>> { nonNull };
        if (!CaptureExpression(originalObject, source.Caller, checks, 0) ||
            !CaptureExpression(objectValue.Expr, source.Caller, checks, 0) ||
            depthOffset <= 0 || hierarchyOffset <= 0 || hierarchyOffset % 8 != 0)
            return Reject("type-read-basis");
        Node? testedDepth = null;
        Block? deepArm = null;
        HExpr originalBinding = objectValue.Expr;
        checks.Add(() => meanings.TryGetValue(obj, out Sem? now) && ReferenceEquals(now, objectMeaning) &&
            ReferenceEquals(objectValue.Expr, originalBinding));
        if (!StoreTail(nil, branch: false) || !StoreTail(source, branch: true))
            return Reject("retained-store-tail");
        foreach (Block arm in new[] { topology.FirstArm, topology.SecondArm })
        {
            PhiCopyObservation? retainedCopy = MarkerCopyFrom(markerPhi, arm);
            if (arm.Phis.Any(n => !n.Dead) || !hirBlocks.TryGetValue(arm, out HBlock? hir) ||
                hir.Scope != join.Scope || hir.Statements.Count != (retainedCopy == null ? 1 : 2) ||
                retainedCopy != null && !ReferenceEquals(hir.Statements[0], retainedCopy.Copy) ||
                hir.Statements[^1] is not HJump jump || !ReferenceEquals(jump.Target, current) ||
                arm.Terminator is not { Op: Op.Jump, Addr: > 0 } term || jump.Address != term.Addr)
                return Reject("retained-arm");
            HStmt[] statements = hir.Statements.ToArray();
            checks.Add(() => hirBlocks.TryGetValue(arm, out HBlock? now) && ReferenceEquals(now, hir) &&
                hir.Scope == join.Scope && hir.Statements.SequenceEqual(statements) &&
                ReferenceEquals(jump.Target, current) && jump.Address == term.Addr);
            if (!TailEffects(arm, null)) return Reject("arm-effects");
        }
        if (!TailEffects(topology.Null, nil.Store) || !TailEffects(topology.Source, source.Store))
            return Reject("store-effects");
        if (markerPhi != null && !MarkerPhiMatches()) return Reject("marker-phi-binding");
        Func<bool>? native = NativeEpoch(function, call, obj);
        Func<bool>? metadata = ManagedRegisterAggregateCopyBarrierProof.CaptureMetadata(
            source.Layouts, source.OwnerType, source.FieldType, ExpressionType(originalObject)!);
        if (native == null || metadata == null) return Reject("path-epoch");
        if (!topology.Current() || !nullPath.Current() || !sourcePath.Current() ||
            !Valid(nil) || !Valid(source) || !PermittedSourcePhi(source) ||
            !native() || !metadata() || !checks.All(check => check()) ||
            markerPhi != null && !markerPhi.Current())
            return Reject("current");
        if (markerPhi != null) diagnostic?.Invoke("marker-phi-preserved");
        return true;

        bool StoreTail(StoreWitness witness, bool branch)
        {
            PhiCopyObservation? retainedCopy = branch ? null : MarkerCopyFrom(markerPhi, witness.Native);
            if (!hirBlocks.TryGetValue(witness.Native, out HBlock? hir) || !ReferenceEquals(hir, witness.Hir) ||
                hir.Scope != join.Scope || hir.Statements.Count != witness.StatementIndex + 2 + (retainedCopy == null ? 0 : 1) ||
                retainedCopy != null && !ReferenceEquals(hir.Statements[witness.StatementIndex + 1], retainedCopy.Copy) ||
                !ReferenceEquals(hir.Statements[witness.StatementIndex], witness.Assignment) ||
                witness.Native.Terminator is not { Dead: false, Aux: null, Type: VT.None, Addr: > 0 } term)
                return false;
            HStmt last = hir.Statements[^1];
            if (branch)
            {
                if (term is not { Op: Op.Branch, In.Length: 1 } || witness.Store.Addr >= term.Addr ||
                    last is not HBranch edge || edge.Address != term.Addr ||
                    !hirBlocks.TryGetValue(witness.Native.Succs[0], out HBlock? yes) ||
                    !hirBlocks.TryGetValue(witness.Native.Succs[1], out HBlock? no) ||
                    !ReferenceEquals(edge.WhenTrue, yes) || !ReferenceEquals(edge.WhenFalse, no) ||
                    !BranchCondition(term.In[0], edge.Condition))
                    return false;
                HExpr condition = edge.Condition;
                checks.Add(() => ReferenceEquals(edge.Condition, condition) && ReferenceEquals(edge.WhenTrue, yes) &&
                    ReferenceEquals(edge.WhenFalse, no) && edge.Address == term.Addr);
            }
            else if (term is not { Op: Op.Jump, In.Length: 0 } ||
                !(witness.Store.Addr < term.Addr || witness.Store.Addr == term.Addr && witness.Fallthrough?.Invoke() == true) ||
                last is not HJump jump || !ReferenceEquals(jump.Target, current) || jump.Address != term.Addr)
                return false;
            else checks.Add(() => ReferenceEquals(jump.Target, current) && jump.Address == term.Addr);
            HStmt[] statements = hir.Statements.ToArray();
            checks.Add(() => hirBlocks.TryGetValue(witness.Native, out HBlock? now) && ReferenceEquals(now, hir) &&
                hir.Scope == join.Scope && hir.Statements.SequenceEqual(statements));
            return true;
        }

        bool MarkerPhiMatches()
        {
            if (markerPhi == null || deepArm == null || testedDepth == null ||
                MarkerCopyFrom(markerPhi, topology.Null) is not { } nullCopy ||
                MarkerCopyFrom(markerPhi, deepArm) is not { } selectedCopy)
                return false;
            Node depthWord = testedDepth;
            Block successArm = deepArm;
            Block shallow = ReferenceEquals(successArm, topology.FirstArm) ? topology.SecondArm : topology.FirstArm;
            if (MarkerCopyFrom(markerPhi, shallow) is not { } zeroCopy ||
                !nullCopy.Input.IsConstValue(0) || nullCopy.Copy.Value is not HConst { Value: null } ||
                !zeroCopy.Input.IsConstValue(0) || zeroCopy.Copy.Value is not HConst { Value: null } ||
                selectedCopy.Input is not { Op: Op.Select, Type: VT.I64, Dead: false, Aux: null, In.Length: 3, Addr: > 0 } selected ||
                !ReferenceEquals(selected.Block, successArm) ||
                selectedCopy.Copy.Value is not HTypeExpr { Op: HTypeOp.IsInst, Operand: { } operand } test ||
                !ReferenceEquals(test.Target, source.FieldType) || !ReferenceEquals(test.Type, source.FieldType) ||
                !SameOperand(operand, originalObject) || !NonThrowingMarkerOperand(operand) ||
                selected.In[0] is not { Type: VT.I1, Dead: false, Aux: null, In.Length: 2 } compare ||
                !ReferenceEquals(compare.Block, successArm) || !successArm.Nodes.Contains(compare))
                return false;
            if (!(compare.Op == Op.CmpEq && ReferenceEquals(selected.In[1], obj) && Zero(selected.In[2]) ||
                  compare.Op == Op.CmpNe && Zero(selected.In[1]) && ReferenceEquals(selected.In[2], obj)))
                return false;
            return EntryAndTarget(compare.In[0], compare.In[1]) || EntryAndTarget(compare.In[1], compare.In[0]);

            bool EntryAndTarget(Node entry, Node target)
            {
                if (entry is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
                    !ReferenceEquals(entry.Block, successArm) || !HierarchyAddress(entry.In[0]) || !TypeRead(entry) ||
                    depthWord.In.Length != 1 ||
                    !ManagedRetainedReferenceStoreBarrierProof.TryAddress(depthWord.In[0], out Node klass, out long at) ||
                    at != depthOffset || !ReferenceEquals(klass, target) ||
                    !meanings.TryGetValue(target, out Sem? meaning) ||
                    meaning is not SKlass known || !ReferenceEquals(known.Type, source.FieldType))
                    return false;
                return KeepMeaning(target, meaning);
            }
            static bool Zero(Node node) => node is
                { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, UImm: 0 };
            static bool SameOperand(HExpr first, HExpr second) => ReferenceEquals(first, second) || ((first, second) switch
            {
                (HLocal a, HLocal b) => ReferenceEquals(a.Variable, b.Variable) &&
                    ReferenceEquals(ExpressionType(a), ExpressionType(b)),
                (HArg a, HArg b) => a.Index == b.Index && ReferenceEquals(a.Type, b.Type),
                _ => false,
            });
        }

        bool TailEffects(Block block, Node? after)
        {
            int start = after == null ? 0 : block.Nodes.IndexOf(after) + 1;
            if (start < 0 || after != null && start == 0 || block.Terminator is not { } term) return false;
            Node[] suffix = block.Nodes.Skip(start).Where(n => !n.Dead).ToArray();
            if (suffix.Any(n => !n.IsEffect && n.Op is not
                    (Op.Const or Op.Add or Op.Sub or Op.Shl or Op.Mul or Op.ZExt or
                     Op.CmpEq or Op.CmpNe or Op.CmpLtU or Op.CmpLeU or Op.Select)))
                return false;
            Node[] effects = suffix.Where(n => n.IsEffect).ToArray();
            if (effects.Length == 0 || !ReferenceEquals(effects[^1], term)) return false;
            foreach (Node read in effects[..^1])
                if (read is not { Op: Op.Load, Dead: false, Aux: null, In.Length: 1, Addr: > 0 } ||
                    read.Addr >= term.Addr || after != null && read.Addr <= after.Addr ||
                    !TypeRead(read)) return false;
            return true;
        }

        bool BranchCondition(Node condition, HExpr expression)
        {
            if (condition is not { Type: VT.I1, Dead: false, Aux: null, In.Length: 2 } ||
                !meanings.TryGetValue(condition, out Sem? semantic) || semantic is not SVal value ||
                !ReferenceEquals(value.Expr, expression) || expression is not HCompare compare ||
                compare.Left is not HTypeExpr { Op: HTypeOp.IsInst, Operand: { } operand } test ||
                !ReferenceEquals(test.Target, source.FieldType) || !ReferenceEquals(test.Type, source.FieldType) ||
                compare.Right is not HConst { Value: null } zero || !ReferenceEquals(zero.Type, source.FieldType) ||
                compare.Type is not PrimitiveSig { Element: Il2CppTypeEnum.Boolean } ||
                !SourceMatches(operand, originalObject) ||
                !meanings.TryGetValue(condition.In[0], out Sem? left) ||
                !meanings.TryGetValue(condition.In[1], out Sem? right)) return false;
            HCompareOp wanted;
            if (condition.Op == Op.CmpLtU && left is SDepth { Object: { } lo, Type: null } &&
                ReferenceEquals(lo, obj) && right is SDepth { Object: null, Type: { } rt } &&
                ReferenceEquals(rt, source.FieldType))
            { wanted = HCompareOp.Eq; testedDepth = StripUnsigned(condition.In[1]); deepArm = topology.Source.Succs[1]; }
            else if (condition.Op == Op.CmpLeU && left is SDepth { Object: null, Type: { } lt } &&
                ReferenceEquals(lt, source.FieldType) && right is SDepth { Object: { } ro, Type: null } &&
                ReferenceEquals(ro, obj))
            { wanted = HCompareOp.Ne; testedDepth = StripUnsigned(condition.In[0]); deepArm = topology.Source.Succs[0]; }
            else return false;
            Node objectDepth = StripUnsigned(condition.In[condition.Op == Op.CmpLtU ? 0 : 1]);
            if (testedDepth == null || !TargetDepth(testedDepth) ||
                objectDepth is not { Op: Op.Load, Type: VT.I8, In.Length: 1 } ||
                !ObjectClassAddress(objectDepth.In[0], depthOffset) ||
                compare.Op != wanted || !CaptureExpression(test, source.Caller, checks, 0) ||
                !CaptureExpression(zero, source.Caller, checks, 0) ||
                !KeepMeaning(condition.In[0], left) || !KeepMeaning(condition.In[1], right)) return false;
            TypeSig? boolean = compare.Type;
            checks.Add(() => meanings.TryGetValue(condition, out Sem? now) && ReferenceEquals(now, semantic) &&
                ReferenceEquals(value.Expr, compare) && compare.Op == wanted && ReferenceEquals(compare.Left, test) &&
                ReferenceEquals(compare.Right, zero) && ReferenceEquals(compare.Type, boolean));
            return true;
        }

        bool TypeRead(Node read)
        {
            if (read.Type == VT.I64 && ReferenceEquals(read.In[0], obj))
                return OptionalMeaning(read, sem => sem is SObjKlass k && ReferenceEquals(k.Object, obj));
            if (read.Type == VT.I8 && ObjectClassAddress(read.In[0], depthOffset))
                return OptionalMeaning(read, sem => sem is SDepth { Type: null } d && ReferenceEquals(d.Object, obj));
            if (read.Type == VT.I64 && ObjectClassAddress(read.In[0], hierarchyOffset))
                return OptionalMeaning(read, sem => sem is SHierarchy h && ReferenceEquals(h.Object, obj));
            return read.Type == VT.I64 && ReferenceEquals(read.Block, deepArm) &&
                HierarchyAddress(read.In[0]) && OptionalMeaning(read, sem => sem is SHierarchyEntry e &&
                    ReferenceEquals(e.Object, obj) && ReferenceEquals(e.Type, source.FieldType));
        }

        // Unused original metadata reads need not have been evaluated by the
        // builder. Prove their exact native address without calling Eval or
        // adding a semantic binding. Existing contradictory meanings refuse.
        bool OptionalMeaning(Node node, Func<Sem, bool> matches)
        {
            if (meanings.TryGetValue(node, out Sem? semantic))
                return matches(semantic) && KeepMeaning(node, semantic);
            Func<bool>? epoch = NativeEpoch(function, node);
            if (epoch == null) return false;
            checks.Add(() => epoch() && !meanings.ContainsKey(node));
            return true;
        }

        bool ObjectClassAddress(Node addressNode, int offset)
        {
            if (!ManagedRetainedReferenceStoreBarrierProof.TryAddress(addressNode, out Node root, out long at) ||
                at != offset || root is not { Op: Op.Load, Type: VT.I64, Dead: false, Aux: null, In.Length: 1 } ||
                !ReferenceEquals(root.In[0], obj)) return false;
            return OptionalMeaning(root, sem => sem is SObjKlass klass && ReferenceEquals(klass.Object, obj));
        }

        bool TargetDepth(Node node)
        {
            if (!ReferenceEquals(node, testedDepth) ||
                node is not { Op: Op.Load, Type: VT.I8, Dead: false, Aux: null, In.Length: 1 } ||
                !ManagedRetainedReferenceStoreBarrierProof.TryAddress(node.In[0], out Node klass, out long at) ||
                at != depthOffset || !meanings.TryGetValue(klass, out Sem? semantic) ||
                semantic is not SKlass known || !ReferenceEquals(known.Type, source.FieldType))
                return false;
            return KeepMeaning(klass, semantic) && OptionalMeaning(node, sem =>
                sem is SDepth { Object: null } depth && ReferenceEquals(depth.Type, source.FieldType));
        }

        static Node StripUnsigned(Node node)
        {
            for (int depth = 0; depth < 4 && node is { Op: Op.ZExt, In.Length: 1 } &&
                 node.Type.Bits() > node.In[0].Type.Bits(); depth++) node = node.In[0];
            return node;
        }

        bool HierarchyAddress(Node addressNode)
        {
            long constant = 0, hierarchy = 0, depth = 0;
            Node? hierarchyNode = null, depthNode = null;
            var active = new HashSet<Node>();
            bool Affine(Node n, long scale, int level)
            {
                if (level > 12 || n.Dead || n.Aux != null || !active.Add(n)) return false;
                bool result = false;
                try
                {
                    if (n is { Op: Op.Const, Type: VT.I64, In.Length: 0 })
                    { constant = checked(constant + scale * n.Imm); result = true; }
                    else if (n is { Op: Op.Load, Type: VT.I64, In.Length: 1 } &&
                        ObjectClassAddress(n.In[0], hierarchyOffset))
                    {
                        if (hierarchyNode == null || ReferenceEquals(hierarchyNode, n))
                        { hierarchyNode = n; hierarchy = checked(hierarchy + scale);
                            result = OptionalMeaning(n, sem => sem is SHierarchy h && ReferenceEquals(h.Object, obj)); }
                    }
                    else if (TargetDepth(n))
                    {
                        if (depthNode == null || ReferenceEquals(depthNode, n))
                        { depthNode = n; depth = checked(depth + scale); result = true; }
                    }
                    else if (n is { Op: Op.ZExt, In.Length: 1 } && n.Type.Bits() > n.In[0].Type.Bits())
                        result = Affine(n.In[0], scale, level + 1);
                    else if (n.Type == VT.I64 && n.In.Length == 2 && n.Op is Op.Add or Op.Sub)
                        result = Affine(n.In[0], scale, level + 1) &&
                            Affine(n.In[1], n.Op == Op.Sub ? checked(-scale) : scale, level + 1);
                    else if (n is { Op: Op.Shl, Type: VT.I64, In.Length: 2 } && n.In[1] is { Op: Op.Const, In.Length: 0, Imm: 3 })
                        result = Affine(n.In[0], checked(scale * 8), level + 1);
                    else if (n is { Op: Op.Mul, Type: VT.I64, In.Length: 2 } && n.In[1] is { Op: Op.Const, In.Length: 0, Imm: 8 })
                        result = Affine(n.In[0], checked(scale * 8), level + 1);
                }
                catch (OverflowException) { result = false; }
                active.Remove(n); return result;
            }
            return Affine(addressNode, 1, 0) && hierarchyNode != null && depthNode != null &&
                hierarchy == 1 && depth == 8 && constant == -8;
        }

        bool KeepMeaning(Node node, Sem semantic)
        {
            Func<bool> fields;
            switch (semantic)
            {
                case SObjKlass k: { Node saved = k.Object; fields = () => ReferenceEquals(k.Object, saved); break; }
                case SDepth d: { Node? savedObject = d.Object; TypeSig? savedType = d.Type;
                    fields = () => ReferenceEquals(d.Object, savedObject) && ReferenceEquals(d.Type, savedType); break; }
                case SHierarchy h: { Node saved = h.Object; fields = () => ReferenceEquals(h.Object, saved); break; }
                case SHierarchyEntry e: { Node saved = e.Object; TypeSig type = e.Type;
                    fields = () => ReferenceEquals(e.Object, saved) && ReferenceEquals(e.Type, type); break; }
                case SKlass k: { TypeSig type = k.Type; fields = () => ReferenceEquals(k.Type, type); break; }
                default: return false;
            }
            Func<bool>? epoch = NativeEpoch(function, node);
            if (epoch == null) return false;
            checks.Add(() => epoch() && meanings.TryGetValue(node, out Sem? now) &&
                ReferenceEquals(now, semantic) && fields());
            return true;
        }
    }
    // Metadata reads may only use the same SSA object whose non-null edge
    // dominates every entry into the source store. Do not turn a possible
    // native null dereference into a silently omitted type-description read.
    private static Func<bool>? CapturePathObjectNonNull(Function function, Block target, Node obj)
    {
        var visited = new HashSet<Block>();
        var active = new HashSet<Block>();
        var proven = new HashSet<Block>();
        bool Visit(Block block)
        {
            // Ordinary entry is an additional runtime seed even when backedges populate Preds.
            if (ReferenceEquals(block, function.Entry)) return false;
            if (proven.Contains(block)) return true;
            if (visited.Count >= 24 || !active.Add(block) || !function.Blocks.Contains(block) ||
                block.Scope != target.Scope || !ExactPathEdges(function, block) || block.Preds.Count == 0)
                return false;
            visited.Add(block);
            foreach (Block from in block.Preds)
            {
                visited.Add(from);
                bool nonNull = false;
                if (from.Terminator is { Op: Op.Branch, Dead: false, Aux: null, In.Length: 1 } branch &&
                    from.Succs.Count == 2 && from.Succs.Distinct().Count() == 2 &&
                    branch.In[0] is { Op: Op.CmpEq or Op.CmpNe, Type: VT.I1, Dead: false, Aux: null, In.Length: 2 } condition &&
                    condition.In[1] is { Op: Op.Const, Type: VT.I64, Dead: false, Aux: null, In.Length: 0, UImm: 0 } &&
                    ReferenceEquals(condition.In[0], obj))
                    nonNull = ReferenceEquals(from.Succs[condition.Op == Op.CmpEq ? 1 : 0], block);
                if (!nonNull && !Visit(from)) { active.Remove(block); return false; }
            }
            active.Remove(block); proven.Add(block); return true;
        }
        if (!Visit(target) || visited.Count > 24) return null;
        return CapturePhiScope(function, visited.ToArray());
    }

}
