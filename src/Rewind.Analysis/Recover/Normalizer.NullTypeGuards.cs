using Rewind.Analysis.Ir;
using Rewind.Model;

namespace Rewind.Analysis.Recover;

public sealed partial class Normalizer
{
    /// <summary>
    /// An inlined "as T", immediately dereferenced, can share its null failure with the class hierarchy
    /// checks. Those checks are not implicit null checks of the original object: a non-null object of a
    /// sibling class must still throw. Keep that control edge, expressed as one exact instance predicate.
    /// </summary>
    private bool NormalizeNullTypeGuards()
    {
        if (program.Model.Image.PointerSize != 8) return false;
        bool changed = false;
        foreach (Block guard in _fn.Blocks)
        {
            if (guard.Terminator is not { Op: Op.Branch, In.Length: 1 } branch || guard.Succs.Count != 2) continue;
            for (int failureSide = 0; failureSide < 2; failureSide++)
            {
                Block failure = guard.Succs[failureSide], next = guard.Succs[1 - failureSide];
                if (ReferenceEquals(failure, next) || failure.Scope != guard.Scope || next.Scope != guard.Scope ||
                    ClassifyThrowBlock(failure, out _, out _) != ThrowKind.NullReference ||
                    failure.Phis.Count != 0 || failure.Nodes.Any(n => !n.Dead && n.Op == Op.Store)) continue;
                Node condition = Resolve(branch.In[0]);
                if (ExactNullTypeTest(condition, failureSide, out Node obj, out TypeSig type))
                {
                    ReplaceNullTypeGuard(guard, branch, obj, type, next, failure);
                    changed = true;
                    break;
                }
                if (!HierarchyDepthTest(condition, failureSide, out obj, out Node objectClass, out Node targetClass,
                        out Node targetDepth, out type, out ClassChoice? choice, out HashSet<Node> reads) ||
                    next.Preds.Count != 1 || !ReferenceEquals(next.Preds[0], guard) || next.Phis.Count != 0 ||
                    next.Terminator is not { Op: Op.Branch, In.Length: 1 } membership || next.Succs.Count != 2)
                    continue;
                Node memberCondition = Resolve(membership.In[0]);
                if (memberCondition.Op is not (Op.CmpEq or Op.CmpNe) || memberCondition.In.Length != 2) continue;
                int matchSide = memberCondition.Op == Op.CmpEq ? 0 : 1;
                Block success = next.Succs[matchSide];
                if (!ReferenceEquals(next.Succs[1 - matchSide], failure) || ReferenceEquals(success, failure) ||
                    ReferenceEquals(success, guard) || ReferenceEquals(success, next) || success.Scope != guard.Scope)
                    continue;
                bool Entry(Node entry, Node wanted)
                {
                    if (!SameTypeClass(wanted, targetClass) || !HierarchyEntry(entry, objectClass, targetDepth, reads)) return false;
                    reads.Add(Resolve(wanted));
                    return true;
                }
                if (!(Entry(memberCondition.In[0], memberCondition.In[1]) || Entry(memberCondition.In[1], memberCondition.In[0])) ||
                    next.Nodes.Any(n => !n.Dead && !ReferenceEquals(n, membership) &&
                        (n.IsEffect ? n.Op != Op.Load || !reads.Contains(n) :
                            n.Op is Op.DivS or Op.DivU or Op.RemS or Op.RemU or Op.Idiom))) continue;

                // The intervening block only reads the proven metadata chain. A sibling class takes
                // the same original failure, with no user work or handler save moved across it.
                ReplaceNullTypeGuard(guard, branch, obj, type, next, failure, choice);
                RemoveEdge(next, failure);
                MakeJump(next, success);
                changed = true;
                break;
            }
        }
        return changed;
    }

    private void ReplaceNullTypeGuard(Block guard, Node branch, Node obj, TypeSig type, Block success, Block failure, ClassChoice? choice = null)
    {
        Node predicate = _fn.NewNode(Op.Idiom, VT.I1, guard, obj);
        predicate.Imm = (long)IdiomKind.IsInstance;
        predicate.Aux = type;
        predicate.Addr = branch.Addr;
        // NewNode does not append itself to the block's ordered instruction list.
        guard.Nodes.Insert(guard.Nodes.Count - 1, predicate);
        branch.In = [choice == null ? predicate : ChosenInstancePredicate(guard, obj, predicate, choice)];
        guard.Succs[0] = success;
        guard.Succs[1] = failure;
    }

    private bool ExactNullTypeTest(Node condition, int failureSide, out Node obj, out TypeSig type)
    {
        obj = null!;
        type = null!;
        if (condition.Op is not (Op.CmpEq or Op.CmpNe) || condition.In.Length != 2 ||
            failureSide == (condition.Op == Op.CmpEq ? 0 : 1)) return false;
        for (int side = 0; side < 2; side++)
        {
            Node klass = Resolve(condition.In[side]), wanted = Resolve(condition.In[1 - side]);
            if (!ObjectClassLoad(klass, out Node subject) || MetadataClassType(wanted, 0, []) is not { } known ||
                known.Definition is not { IsValueType: false, IsInterface: false, IsSealed: true } ||
                !LoadedMetadataType(known, 0)) continue;
            obj = subject;
            type = known;
            return true;
        }
        return false;
    }

    private bool HierarchyDepthTest(Node condition, int failureSide, out Node obj, out Node objectClass,
        out Node targetClass, out Node targetDepth, out TypeSig type, out ClassChoice? choice, out HashSet<Node> reads)
    {
        obj = objectClass = targetClass = targetDepth = null!;
        type = null!;
        choice = null;
        reads = [];
        if (condition.In.Length != 2) return false;
        Node have, need;
        if (condition.Op == Op.CmpLtU && failureSide == 0) (have, need) = (condition.In[0], condition.In[1]);
        else if (condition.Op == Op.CmpLeU && failureSide == 1) (have, need) = (condition.In[1], condition.In[0]);
        else return false;
        have = UnsignedDepth(have);
        need = UnsignedDepth(need);
        if (!ByteField(have, program.Klass.TypeHierarchyDepth, out objectClass) ||
            !ObjectClassLoad(objectClass, out obj) ||
            !ByteField(need, program.Klass.TypeHierarchyDepth, out targetClass)) return false;
        TypeSig? known = MetadataClassType(targetClass, 0, []);
        if (known == null)
        {
            choice = MetadataClassChoice(targetClass, condition.Block);
            known = choice?.Types[0];
        }
        if (known?.Definition is not { IsValueType: false, IsInterface: false } || !LoadedMetadataType(known, 0)) return false;
        targetDepth = need;
        type = known;
        reads.UnionWith([have, need, objectClass, targetClass]);
        return true;
    }

    private bool HierarchyEntry(Node value, Node objectClass, Node targetDepth, HashSet<Node> reads)
    {
        value = Resolve(value);
        if (value is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
            !TypeCheckOffset(value.In[0], -8, out Node indexed) ||
            Resolve(indexed) is not { Op: Op.Add, In.Length: 2 } sum) return false;
        for (int side = 0; side < 2; side++)
        {
            Node table = Resolve(sum.In[side]), index = Resolve(sum.In[1 - side]);
            if (table is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null } ||
                !TypeCheckOffset(table.In[0], program.Klass.TypeHierarchy, out Node klass) ||
                !ReferenceEquals(Resolve(klass), objectClass) ||
                index is not { Op: Op.Shl, In.Length: 2 } || !Resolve(index.In[1]).IsConstValue(3) ||
                !ReferenceEquals(UnsignedDepth(index.In[0]), targetDepth)) continue;
            reads.Add(table);
            reads.Add(value);
            return true;
        }
        return false;
    }

    private bool SameTypeClass(Node first, Node second) => ReferenceEquals(Resolve(first), Resolve(second)) ||
        MetadataClassType(first, 0, []) is { } a && MetadataClassType(second, 0, []) is { } b && a.Key == b.Key;

    private bool ObjectClassLoad(Node value, out Node obj)
    {
        value = Resolve(value);
        obj = null!;
        if (value is not { Op: Op.Load, Type: VT.I64, In.Length: 1, Aux: null }) return false;
        obj = Resolve(value.In[0]);
        return obj.Type == VT.I64 && !obj.IsConst;
    }

    private bool ByteField(Node value, long offset, out Node owner)
    {
        owner = null!;
        return value is { Op: Op.Load, Type: VT.I8, In.Length: 1, Aux: null } &&
            TypeCheckOffset(value.In[0], offset, out owner);
    }

    private Node UnsignedDepth(Node value)
    {
        value = Resolve(value);
        for (int depth = 0; depth < 8 && value is { Op: Op.ZExt, In.Length: 1 } &&
            value.Type.Bits() > value.In[0].Type.Bits(); depth++) value = Resolve(value.In[0]);
        return value;
    }

    private bool TypeCheckOffset(Node address, long offset, out Node owner)
    {
        address = Resolve(address);
        owner = null!;
        if (address is not { Op: Op.Add, In.Length: 2 }) return false;
        for (int side = 0; side < 2; side++)
            if (Resolve(address.In[side]) is { IsConst: true } constant && IrBuilder.SImm(constant) == offset)
            {
                owner = Resolve(address.In[1 - side]);
                return true;
            }
        return false;
    }

    private bool HasInstancePredicate(Node condition)
    {
        var pending = new Stack<Node>();
        var seen = new HashSet<Node>();
        pending.Push(condition);
        while (pending.Count != 0 && seen.Count < 64)
        {
            Node value = Resolve(pending.Pop());
            if (!seen.Add(value)) continue;
            if (value.Op == Op.Idiom && value.Imm == (long)IdiomKind.IsInstance) return true;
            if (value.Op is Op.And or Op.Or or Op.Xor or Op.Not or Op.CmpEq or Op.CmpNe or Op.Select or Op.ZExt or Op.Trunc)
                foreach (Node input in value.In) pending.Push(input);
        }
        return false;
    }
}
